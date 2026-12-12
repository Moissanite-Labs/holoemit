import Init

/-!
One byte selects a signed direction of the 600-cell (or an extra hole) and
a radial gain. The table stores the direction once, in signed Q14. All
gain products are numerators with common denominator 16384 * 10000.
-/
namespace HoloEmit.E8.Cell

inductive Magnitude where
  | zero | unit | half | golden | reciprocal | pole | shoulder

/-- A squared coordinate denotes (a + b √5) / 16. The extra directions
    normalize (7 + 3 √5, ±(1 + √5), ±(1 + √5), ±(1 + √5)). -/
def square : Magnitude → Int × Int
  | .zero       => (0, 0)
  | .unit       => (16, 0)
  | .half       => (4, 0)
  | .golden     => (6, 2)
  | .reciprocal => (6, -2)
  | .pole       => (7, 3)
  | .shoulder   => (3, -1)

def q14 : Magnitude → Int
  | .zero       => 0
  | .unit       => 16384
  | .half       => 8192
  | .golden     => 13255
  | .reciprocal => 5063
  | .pole       => 15165
  | .shoulder   => 3580

/-- Strict positivity of a + b √5 by comparing squares only for unlike signs. -/
def positive (a b : Int) : Bool :=
  if a < 0 then decide (0 < b ∧ a*a < 5*b*b)
  else if b < 0 then decide (5*b*b < a*a) else decide (0 < a + b)

/-- Integer witnesses for (q - 1/2)² < 16384² * square < (q + 1/2)²,
    with zero represented exactly. -/
def nearest (m : Magnitude) : Bool :=
  let (a, b) := square m
  let q := q14 m
  let k := (2 * 16384 : Int) * (2 * 16384)
  if q = 0 then decide (a = 0 ∧ b = 0)
  else decide (0 < q) &&
       positive (k*a - 16*(2*q-1)*(2*q-1)) (k*b) &&
       positive (16*(2*q+1)*(2*q+1) - k*a) (-(k*b))

theorem nearest_q14 (m : Magnitude) : nearest m = true := by
  cases m <;> decide

/-- Target positions for φ/2, 1/2, 1/(2φ). The remaining position holds
    zero. Enumerate even permutations in lexicographic order. -/
def places : List (Nat × Nat × Nat) :=
  [(0,1,2), (0,2,3), (0,3,1), (1,0,3), (1,2,0), (1,3,2),
   (2,0,1), (2,1,3), (2,3,0), (3,0,2), (3,1,0), (3,2,1)]

def bit (n weight : Nat) : Bool := Nat.beq ((n / weight) % 2) 1

/-- The Bool is the positive sign. Each of the four added lines is stored
    in both orientations. -/
def coordinate (d : Fin 128) (j : Fin 4) : Magnitude × Bool :=
  let i := d.val
  let k := j.val
  if i < 8 then
    (if k = i / 2 then .unit else .zero, bit i 1)
  else if i < 24 then
    (.half, bit (i - 8) (2 ^ (3 - k)))
  else if i < 120 then
    let (a, b, c) := places.get ⟨((i - 24) / 8) % 12, Nat.mod_lt _ (by decide)⟩
    if k = a then (.golden, bit i 4)
    else if k = b then (.half, bit i 2)
    else if k = c then (.reciprocal, bit i 1)
    else (.zero, true)
  else
    let flip := if k = 0 then false else if k = 1 then bit i 4
                else if k = 2 then bit i 2 else Bool.xor (bit i 4) (bit i 2)
    (if k = 0 then .pole else .shoulder, flip == bit i 1)

def normSq (d : Fin 128) : Int × Int :=
  let s := fun j => square (coordinate d j).1
  ((s ⟨0, by decide⟩).1 + (s ⟨1, by decide⟩).1 + (s ⟨2, by decide⟩).1 + (s ⟨3, by decide⟩).1,
   (s ⟨0, by decide⟩).2 + (s ⟨1, by decide⟩).2 + (s ⟨2, by decide⟩).2 + (s ⟨3, by decide⟩).2)

set_option maxRecDepth 4096 in
theorem exact_unit_sphere : ∀ d : Fin 128, normSq d = (16, 0) := by
  decide

def signed (m : Magnitude) (pos : Bool) : Int :=
  if pos then q14 m else -(q14 m)

def direction (d : Fin 128) (j : Fin 4) : Int :=
  let (m, pos) := coordinate d j
  signed m pos

def gain (high : Bool) : Int := if high then 24300 else 13561

def index (code : Fin 256) : Fin 128 :=
  ⟨code.val % 128, Nat.mod_lt _ (by decide)⟩

def decode (code : Fin 256) (j : Fin 4) : Int :=
  direction (index code) j * gain (bit code.val 128)

set_option maxRecDepth 4096 in
theorem split_byte : ∀ code : Fin 256,
    (index code).val + (if bit code.val 128 then 128 else 0) = code.val := by
  decide

theorem table_and_gain_bounds (m : Magnitude) (pos high : Bool) :
    -16384 ≤ signed m pos ∧ signed m pos ≤ 16384 ∧
    -398131200 ≤ signed m pos * gain high ∧ signed m pos * gain high ≤ 398131200 := by
  cases m <;> cases pos <;> cases high <;> decide

theorem decode_fits (code : Fin 256) (j : Fin 4) :
    -398131200 ≤ decode code j ∧ decode code j ≤ 398131200 :=
  (table_and_gain_bounds (coordinate (index code) j).1 (coordinate (index code) j).2
    (bit code.val 128)).2.2

def table : List (List Int) :=
  (List.finRange 128).map fun d => (List.finRange 4).map (direction d)

set_option maxRecDepth 4096 in
theorem table_bytes : (table.map List.length).sum * 2 = 1024 := by
  decide

set_option maxRecDepth 4096 in
theorem lookup_exact : ∀ d : Fin 128, ∀ j : Fin 4,
    ((table.drop d.val).head?.bind (fun row => (row.drop j.val).head?)) = some (direction d j) := by
  decide

def emitC : String :=
  let rows := table.map fun row => "    {" ++ String.intercalate ", " (row.map toString) ++ "}"
  "#include <stdint.h>\n\nstatic const int16_t cell_dirs[128][4] = {\n" ++
  String.intercalate ",\n" rows ++
  "\n};\n_Static_assert(sizeof cell_dirs == 1024, \"direction table size\");\n\n" ++
  "void cell_decode(uint8_t code, int32_t out[4]) {\n" ++
  s!"    const int32_t g = (code >> 7) ? {gain true} : {gain false};\n" ++
  "    for (int j = 0; j < 4; ++j) out[j] = cell_dirs[code & 127][j] * g;\n}\n"

end HoloEmit.E8.Cell
