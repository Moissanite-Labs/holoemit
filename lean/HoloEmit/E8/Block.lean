import HoloEmit.E8.Schedule

/-!
A superblock is a rectangle of four 64-byte activation tiles by eight groups.
Each group supplies two four-byte dot products. PTX loops over tiles and
groups with one accumulator. AVX-512 retains sixteen independent accumulators
across tiles and performs the horizontal sum at the end.
-/
namespace HoloEmit.E8

structure Group where
  n : Octet
  x : Octet
  c : Int
  scale : Int

abbrev Tiles := Nat → Nat → Group

def Group.weighted (N : Int) (g : Group) : Int :=
  g.scale * dot8 (decode N g.c g.n) g.x

def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k+1 => total f k + f k

def reference (N : Int) (data : Tiles) (tiles groups : Nat) : Int :=
  total (fun t => total (fun j => (data t j).weighted N) groups) tiles

theorem total_zero (k : Nat) : total (fun _ => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact (int_add_zero _).trans ih

theorem total_congr {f g : Nat → Int} (eq : ∀ i, f i = g i) (k : Nat) :
    total f k = total g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change total f k + f k = total g k + g k
    rw [ih, eq]

theorem total_add (f g : Nat → Int) (k : Nat) :
    total (fun i => f i + g i) k = total f k + total g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change total (fun i => f i + g i) k + (f k + g k) =
      (total f k + f k) + (total g k + g k)
    rw [ih, interchange]

/-- Transposing the folds preserves the integer sum, including empty tiles. -/
theorem total_transpose (f : Nat → Nat → Int) (tiles groups : Nat) :
    total (fun j => total (fun t => f t j) tiles) groups =
      total (fun t => total (f t) groups) tiles := by
  induction tiles with
  | zero => exact total_zero groups
  | succ t ih =>
    change total (fun j => total (fun i => f i j) t + f t j) groups =
      total (fun i => total (f i) groups) t + total (f t) groups
    rw [total_add, ih]

def ptxTile (N : Int) (row : Nat → Group) (acc : Int) : Nat → Int
  | 0 => acc
  | j+1 =>
    let g := row j
    execute .ptx (high g.n) (high g.x) (g.c-N) g.scale
      (execute .ptx (low g.n) (low g.x) (g.c-N) g.scale (ptxTile N row acc j))

def ptxBlock (N : Int) (data : Tiles) : Nat → Nat → Int
  | 0, _ => 0
  | t+1, groups => ptxTile N (data t) (ptxBlock N data t groups) groups

theorem ptx_tile_exact (N : Int) (row : Nat → Group) (acc : Int) (groups : Nat) :
    ptxTile N row acc groups = acc + total (fun j => (row j).weighted N) groups := by
  induction groups with
  | zero => exact (int_add_zero _).symm
  | succ j ih =>
    rw [ptxTile, execute_group, ih, int_add_assoc]
    rfl

theorem ptx_block_exact (N : Int) (data : Tiles) (tiles groups : Nat) :
    ptxBlock N data tiles groups = reference N data tiles groups := by
  induction tiles with
  | zero => rfl
  | succ t ih =>
    rw [ptxBlock, ptx_tile_exact, ih]
    rfl

/-- For group j, lanes 2*j and 2*j+1 use the low and high halves respectively. -/
def avxLane (N : Int) (data : Tiles) (j : Nat) (part : Octet → Quad) : Nat → Int
  | 0 => 0
  | t+1 =>
    let g := data t j
    execute .avx (part g.n) (part g.x) (g.c-N) g.scale
      (avxLane N data j part t)

def avxBlock (N : Int) (data : Tiles) (tiles groups : Nat) : Int :=
  total (fun j => avxLane N data j low tiles + avxLane N data j high tiles) groups

theorem avx_lane_pair_exact (N : Int) (data : Tiles) (j tiles : Nat) :
    avxLane N data j low tiles + avxLane N data j high tiles =
      total (fun t => (data t j).weighted N) tiles := by
  induction tiles with
  | zero => rfl
  | succ t ih =>
    rw [avxLane, avxLane, execute_lowered, execute_lowered,
        interchange, ih, ← int_mul_add, ← quad_identity, ← quad_identity]
    rfl

theorem avx_block_exact (N : Int) (data : Tiles) (tiles groups : Nat) :
    avxBlock N data tiles groups = reference N data tiles groups :=
  (total_congr (fun j => avx_lane_pair_exact N data j tiles) groups).trans
    (total_transpose (fun t j => (data t j).weighted N) tiles groups)

/-- All 32 groups and both lowering orders, before applying any outer scale. -/
theorem superblock_exact (N : Int) (data : Tiles) :
    ptxBlock N data 4 8 = reference N data 4 8 ∧
    avxBlock N data 4 8 = reference N data 4 8 :=
  ⟨ptx_block_exact N data 4 8, avx_block_exact N data 4 8⟩

end HoloEmit.E8
