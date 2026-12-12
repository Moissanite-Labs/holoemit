import HoloEmit.E8.Block

/-!
Integer interval certificates for the two packed dot products. A window's first
argument is the magnitude of its lower endpoint. In particular the input
interval includes -128 and excludes +128. No independence of the lanes,
cosets or scales is required.
-/

namespace HoloEmit.E8

def Window (lo hi : Nat) (x : Int) : Prop :=
  -Int.ofNat lo ≤ x ∧ x ≤ Int.ofNat hi

abbrev I8 := Window 128 127
abbrev I16 := Window 32768 32767
abbrev I32 := Window 2147483648 2147483647

theorem neg_mono {a b : Int} (h : a ≤ b) : -b ≤ -a := by
  have h' := int_add_le_add_right (int_add_le_add_left h (-a)) (-b)
  rw [int_neg_add_self, int_zero_add, int_add_assoc, int_add_neg_self, int_add_zero] at h'
  exact h'

theorem Window.widen {x : Int} {l h l' h' : Nat} (hx : Window l h x)
    (hl : l ≤ l') (hh : h ≤ h') : Window l' h' x :=
  ⟨int_le_trans (neg_mono (int_ofNat_le_ofNat hl)) hx.1,
   int_le_trans hx.2 (int_ofNat_le_ofNat hh)⟩

theorem Window.neg {x : Int} {l h : Nat} (hx : Window l h x) : Window h l (-x) := by
  have hu := neg_mono hx.1
  rw [int_neg_neg] at hu
  exact ⟨neg_mono hx.2, hu⟩

theorem Window.add {x y : Int} {l h m k : Nat} (hx : Window l h x) (hy : Window m k y) :
    Window (l+m) (h+k) (x+y) := by
  refine ⟨?_, int_add_le_add_both hx.2 hy.2⟩
  change -(Int.ofNat l + Int.ofNat m) ≤ x + y
  rw [int_neg_add]
  exact int_add_le_add_both hx.1 hy.1

/-- Unsigned by signed multiplication, with the full asymmetric signed interval. -/
theorem Window.mul {x y : Int} {n l h : Nat} (hx : Window 0 n x) (hy : Window l h y) :
    Window (n*l) (n*h) (x*y) := by
  have hlo := int_mul_le_mul_of_nonneg_left hx.1 hy.1
  rw [int_mul_neg] at hlo
  exact ⟨int_le_trans (neg_mono (int_mul_le_mul_of_nonneg_right (Int.natCast_nonneg l) hx.2)) hlo,
    int_le_trans (int_mul_le_mul_of_nonneg_left hx.1 hy.2)
      (int_mul_le_mul_of_nonneg_right (Int.natCast_nonneg h) hx.2)⟩

/-- d is the greatest digit. The bias is N = d+1, including the shared coset bit. -/
theorem Window.bias {c : Int} (hc : Window 0 1 c) (d : Nat) :
    Window (d+1) 0 (c - Int.ofNat (d+1)) := by
  have h := int_add_le_add_right hc.1 (-Int.ofNat (d+1))
  change 0 + _ ≤ _ at h
  rw [int_zero_add] at h
  have u := int_add_le_add_right
    (int_le_trans hc.2 (int_ofNat_le_ofNat (Nat.succ_le_succ (Nat.zero_le d)))) (-Int.ofNat (d+1))
  rw [int_add_neg_self] at u
  exact ⟨h, u⟩

theorem Window.correction {c x : Int} {l h : Nat} (hc : Window 0 1 c) (d : Nat)
    (hx : Window l h x) :
    Window ((d+1)*h) ((d+1)*l) ((c - Int.ofNat (d+1))*x) := by
  have q := (hc.bias d).neg.mul hx.neg
  rw [int_neg_mul, int_mul_neg, int_neg_neg] at q
  exact q

theorem Window.decoded {n c : Int} {d : Nat} (hn : Window 0 d n) (hc : Window 0 1 c) :
    Window (d+1) d (2*n + (c - Int.ofNat (d+1))) := by
  rw [twice_int]
  have lo := ((hn.add hn).add (hc.bias d)).1
  rw [Nat.zero_add] at lo
  refine ⟨lo, ?_⟩
  have h := int_add_le_add_right (hn.add (hn.add hc)).2 (-Int.ofNat (d+1))
  change (n+(n+c)) + _ ≤ Int.ofNat d + Int.ofNat (d+1) + _ at h
  rw [int_add_assoc _ (Int.ofNat (d+1)), int_add_neg_self, int_add_zero,
      ← int_add_assoc n n c, int_add_assoc] at h
  exact h

/-- The two extremal decoded products use n = c = 0. A positive decoded
coefficient is at most d, so even x = -128 cannot go below -(d+1)*127. -/
theorem Window.decoded_mul {z x : Int} {d : Nat} (hz : Window (d+1) d z)
    (hx : I8 x) (hd : d ≤ 15) : Window ((d+1)*127) ((d+1)*128) (z*x) := by
  cases int_lt_or_ge z 0 with
  | inl h =>
    have hn : Window 0 (d+1) (-z) := ⟨neg_mono (int_le_of_lt h), hz.neg.2⟩
    have p := hn.mul hx.neg
    rw [int_neg_mul, int_mul_neg, int_neg_neg] at p
    exact p
  | inr h =>
    have hp : Window 0 d z := ⟨h, hz.2⟩
    apply (hp.mul hx).widen
    · change d * (127+1) ≤ (d+1)*127
      rw [Nat.mul_succ, Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.le_trans hd (by decide)) _
    · exact Nat.le_trans (nat_mul_le_mul_right 127 (Nat.le_succ d))
        (nat_mul_le_mul_left (d+1) (by decide))

/-- Both byte products and the sum fit before the saturating pack. This
also covers the activation sum path, where the unsigned digits are ones. -/
theorem maddubs_safe {n m x y : Int} (hn : Window 0 15 n) (hm : Window 0 15 m)
    (hx : I8 x) (hy : I8 y) :
    I16 (n*x) ∧ I16 (m*y) ∧ Window 3840 3810 (n*x + m*y) ∧ I16 (n*x + m*y) := by
  have p := hn.mul hx
  have q := hm.mul hy
  exact ⟨p.widen (by decide) (by decide), q.widen (by decide) (by decide),
    p.add q, (p.add q).widen (by decide) (by decide)⟩

/-- The word multiplier is exactly one in both paths, including both
operands of each pair. Even arbitrary signed word inputs are safe. -/
theorem maddwd_safe {x y : Int} (hx : I16 x) (hy : I16 y) :
    I32 (x*1) ∧ I32 (y*1) ∧ Window 65536 65534 (x*1 + y*1) ∧ I32 (x*1 + y*1) := by
  rw [int_mul_one, int_mul_one]
  exact ⟨hx.widen (by decide) (by decide), hy.widen (by decide) (by decide),
    hx.add hy, (hx.add hy).widen (by decide) (by decide)⟩

/-- Applies to a four-lane instruction result or a full eight-lane dot.
All endpoints are checked before cancellation, including separately
scaling the doubled raw dot and the rank-one correction. -/
def SafeStages (N c scale raw sx : Int) : Prop :=
  I16 raw ∧ I16 sx ∧ I16 (c-N) ∧ I32 (raw+raw) ∧ I32 (2*raw) ∧
  I32 ((c-N)*sx) ∧ I32 (2*raw + (c-N)*sx) ∧
  I32 (scale*(2*raw)) ∧ I32 (scale*((c-N)*sx)) ∧
  I32 (scale*(2*raw + (c-N)*sx))

theorem stages_safe {d : Nat} {c scale raw sx : Int} (hd : d ≤ 15)
    (hc : Window 0 1 c) (hsc : Window 0 255 scale) (hr : Window 15360 15240 raw)
    (hs : Window 1024 1016 sx) : SafeStages (Int.ofNat (d+1)) c scale raw sx := by
  have hb := (hc.bias d).widen (Nat.succ_le_succ hd) (Nat.le_refl 0)
  have corr := (hc.correction d hs).widen
    (nat_mul_le_mul_right 1016 (Nat.succ_le_succ hd))
    (nat_mul_le_mul_right 1024 (Nat.succ_le_succ hd))
  have doubled := (show Window 0 2 2 from ⟨by decide, by decide⟩).mul hr
  have total := doubled.add corr
  exact ⟨hr.widen (by decide) (by decide), hs.widen (by decide) (by decide),
    hb.widen (by decide) (by decide), (hr.add hr).widen (by decide) (by decide),
    doubled.widen (by decide) (by decide), corr.widen (by decide) (by decide),
    total.widen (by decide) (by decide), (hsc.mul doubled).widen (by decide) (by decide),
    (hsc.mul corr).widen (by decide) (by decide), (hsc.mul total).widen (by decide) (by decide)⟩

/-- Balanced tree of four terms, with a common unsigned factor bound. -/
theorem Window.quad {a b c e : Int} {k l h : Nat}
    (ha : Window (k*l) (k*h) a) (hb : Window (k*l) (k*h) b)
    (hc : Window (k*l) (k*h) c) (he : Window (k*l) (k*h) e) :
    Window (k*((l+l)+(l+l))) (k*((h+h)+(h+h))) ((a+b)+(c+e)) := by
  rw [Nat.mul_add, Nat.mul_add k (h+h), Nat.mul_add k l, Nat.mul_add k h]
  exact (ha.add hb).add (hc.add he)

theorem quad_stages {d s : Nat} (hd : d ≤ 15) (hs : s ≤ 255)
    {n0 n1 n2 n3 x0 x1 x2 x3 c scale : Int}
    (hn0 : Window 0 d n0) (hn1 : Window 0 d n1) (hn2 : Window 0 d n2) (hn3 : Window 0 d n3)
    (hx0 : I8 x0) (hx1 : I8 x1) (hx2 : I8 x2) (hx3 : I8 x3)
    (hc : Window 0 1 c) (hsc : Window 0 s scale) :
    SafeStages (Int.ofNat (d+1)) c scale ((n0*x0+n1*x1)+(n2*x2+n3*x3))
      ((x0+x1)+(x2+x3)) := by
  have hr := Window.quad (hn0.mul hx0) (hn1.mul hx1) (hn2.mul hx2) (hn3.mul hx3)
  have hx := (hx0.add hx1).add (hx2.add hx3)
  exact stages_safe hd hc (hsc.widen (Nat.le_refl 0) hs)
    (hr.widen (Nat.le_trans (nat_mul_le_mul_right 512 hd) (by decide))
      (Nat.le_trans (nat_mul_le_mul_right 508 hd) (by decide)))
    (hx.widen (by decide) (by decide))

theorem lowered_product_safe {d : Nat} {c n x : Int} (hd : d ≤ 15) (hc : Window 0 1 c)
    (hn : Window 0 d n) (hx : I8 x) :
    Window ((d+1)*127) ((d+1)*128) (2*(n*x) + (c-Int.ofNat (d+1))*x) := by
  rw [← lane_identity]
  exact (hn.decoded hc).decoded_mul hx hd

/-- The final, tighter endpoints use the correlation between the raw dot
and correction. They apply after every group of four lanes. -/
theorem quad_safe {d s : Nat} (hd : d ≤ 15) (hs : s ≤ 255)
    {n0 n1 n2 n3 x0 x1 x2 x3 c scale : Int}
    (hn0 : Window 0 d n0) (hn1 : Window 0 d n1) (hn2 : Window 0 d n2) (hn3 : Window 0 d n3)
    (hx0 : I8 x0) (hx1 : I8 x1) (hx2 : I8 x2) (hx3 : I8 x3)
    (hc : Window 0 1 c) (hsc : Window 0 s scale) :
    let raw := (n0*x0+n1*x1)+(n2*x2+n3*x3)
    let sx := (x0+x1)+(x2+x3)
    let out := scale * (2*raw + (c-Int.ofNat (d+1))*sx)
    Window (s*((d+1)*508)) (s*((d+1)*512)) out ∧ I32 out := by
  have tight := Window.quad (lowered_product_safe hd hc hn0 hx0)
    (lowered_product_safe hd hc hn1 hx1) (lowered_product_safe hd hc hn2 hx2)
    (lowered_product_safe hd hc hn3 hx3)
  rw [combine, combine, combine] at tight
  have h := hsc.mul tight
  refine ⟨h, h.widen ?_ ?_⟩
  · exact Nat.le_trans (nat_mul_le_mul_right _ hs)
      (Nat.le_trans (nat_mul_le_mul_left 255 (nat_mul_le_mul_right 508 (Nat.succ_le_succ hd)))
        (by decide))
  · exact Nat.le_trans (nat_mul_le_mul_right _ hs)
      (Nat.le_trans (nat_mul_le_mul_left 255 (nat_mul_le_mul_right 512 (Nat.succ_le_succ hd)))
        (by decide))

def Quad.Within (q : Quad) (l h : Nat) : Prop :=
  Window l h q.a ∧ Window l h q.b ∧ Window l h q.c ∧ Window l h q.d

theorem Quad.Within.widen {q : Quad} {l h l' h' : Nat} (hq : q.Within l h)
    (hl : l ≤ l') (hh : h ≤ h') : q.Within l' h' :=
  ⟨hq.1.widen hl hh, hq.2.1.widen hl hh, hq.2.2.1.widen hl hh, hq.2.2.2.widen hl hh⟩

/-- A packet need not satisfy lattice parity for the overflow proof. -/
structure Packet (d s : Nat) where
  n : Quad
  x : Quad
  c : Int
  scale : Int
  hn : n.Within 0 d
  hx : x.Within 128 127
  hc : Window 0 1 c
  hs : Window 0 s scale

def Packet.run {d s : Nat} (p : Packet d s) (t : Target) (acc : Int) : Int :=
  execute t p.n p.x (p.c - Int.ofNat (d+1)) p.scale acc

/-- Instruction bounds at each byte product, each saturated pair, and the
subsequent word products and addition. Also bounds both packed dot paths. -/
def SafeDot (n x : Quad) : Prop :=
  let a := n.a*x.a + n.b*x.b
  let b := n.c*x.c + n.d*x.d
  n.Within 0 255 ∧ I16 (n.a*x.a) ∧ I16 (n.b*x.b) ∧ I16 (n.c*x.c) ∧ I16 (n.d*x.d) ∧
    I16 a ∧ I16 b ∧ I32 (a*1) ∧ I32 (b*1) ∧ I32 (a*1+b*1) ∧ I32 (n.dot x)

theorem dot_stages {n x : Quad} (hn : n.Within 0 15) (hx : x.Within 128 127) :
    SafeDot n x := by
  have a := maddubs_safe hn.1 hn.2.1 hx.1 hx.2.1
  have b := maddubs_safe hn.2.2.1 hn.2.2.2 hx.2.2.1 hx.2.2.2
  have w := maddwd_safe a.2.2.2 b.2.2.2
  exact ⟨hn.widen (Nat.le_refl _) (by decide), a.1, a.2.1, b.1, b.2.1, a.2.2.2, b.2.2.2,
    w.1, w.2.1, w.2.2.2, (a.2.2.1.add b.2.2.1).widen (by decide) (by decide)⟩

def Packet.safe {d s : Nat} (p : Packet d s) : Prop :=
  Window 0 255 p.scale ∧ SafeDot p.n p.x ∧ SafeDot ⟨1,1,1,1⟩ p.x ∧
    SafeStages (Int.ofNat (d+1)) p.c p.scale (p.n.dot p.x) p.x.sum

theorem packet_stages {d s : Nat} (p : Packet d s) (hd : d ≤ 15) (hs : s ≤ 255) :
    p.safe := by
  have one : Window 0 15 1 := ⟨by decide, by decide⟩
  exact ⟨p.hs.widen (Nat.le_refl _) hs, dot_stages (p.hn.widen (Nat.le_refl _) hd) p.hx,
    dot_stages ⟨one, one, one, one⟩ p.hx,
    quad_stages hd hs p.hn.1 p.hn.2.1 p.hn.2.2.1 p.hn.2.2.2
      p.hx.1 p.hx.2.1 p.hx.2.2.1 p.hx.2.2.2 p.hc p.hs⟩

/-- Invariant for a tree node or running accumulator covering k packets. -/
def Partial (d s k : Nat) := Window (k*(s*((d+1)*508))) (k*(s*((d+1)*512)))

theorem partial_zero (d s : Nat) : Partial d s 0 0 := by
  unfold Partial
  rw [Nat.zero_mul, Nat.zero_mul]
  exact ⟨by decide, by decide⟩

theorem Partial.add {d s i j : Nat} {x y : Int} (hx : Partial d s i x) (hy : Partial d s j y) :
    Partial d s (i+j) (x+y) := by
  unfold Partial
  rw [nat_add_mul, nat_add_mul i j]
  exact Window.add hx hy

theorem Partial.full {d s k : Nat} {x : Int} (h : Partial d s k x) (hk : k ≤ 64) :
    Partial d s 64 x :=
  Window.widen h (nat_mul_le_mul_right _ hk) (nat_mul_le_mul_right _ hk)

theorem Partial.i32 {d s k : Nat} {x : Int} (h : Partial d s k x) (hk : k ≤ 64)
    (hd : d ≤ 15) (hs : s ≤ 255) : I32 x := by
  have bound (m : Nat) : s*((d+1)*m) ≤ 255*(16*m) :=
    Nat.le_trans (nat_mul_le_mul_right _ hs)
      (nat_mul_le_mul_left _ (nat_mul_le_mul_right m (Nat.succ_le_succ hd)))
  exact Window.widen (h.full hk)
    (Nat.le_trans (nat_mul_le_mul_left 64 (bound 508)) (by decide))
    (Nat.le_trans (nat_mul_le_mul_left 64 (bound 512)) (by decide))

/-- Covers successive updates of the same physical accumulator, including
the last update. The additive invariant avoids assuming that an arbitrary
incoming signed word can absorb the product. -/
theorem execute_step_safe {d s k : Nat} {acc : Int} (t : Target) (p : Packet d s)
    (hd : d ≤ 15) (hs : s ≤ 255) (hk : k < 64) (ha : Partial d s k acc) :
    p.safe ∧ Partial d s (k+1) (p.run t acc) ∧ I32 (p.run t acc) := by
  have h := quad_safe hd hs p.hn.1 p.hn.2.1 p.hn.2.2.1 p.hn.2.2.2
    p.hx.1 p.hx.2.1 p.hx.2.2.1 p.hx.2.2.2 p.hc p.hs
  have leaf : Partial d s 1 (p.scale * lowered p.n p.x (p.c - Int.ofNat (d+1))) := by
    unfold Partial
    rw [Nat.one_mul, Nat.one_mul]
    exact h.1
  unfold Packet.run
  rw [execute_lowered]
  exact ⟨packet_stages p hd hs, ha.add leaf, (ha.add leaf).i32 hk hd hs⟩

/-- Arbitrary reduction shape. This covers the four successive updates
per vector lane and the final horizontal tree, including any reassociation. -/
inductive Reduction (d s : Nat) where
  | empty
  | leaf (p : Packet d s)
  | add (left right : Reduction d s)

def Reduction.count {d s : Nat} : Reduction d s → Nat
  | .empty => 0
  | .leaf _ => 1
  | .add a b => a.count + b.count

def Reduction.eval {d s : Nat} (tree : Reduction d s) (t : Target) : Int :=
  match tree with
  | .empty => 0
  | .leaf p => p.run t 0
  | .add a b => a.eval t + b.eval t

def Reduction.safe {d s : Nat} (tree : Reduction d s) (t : Target) : Prop :=
  match tree with
  | .empty => I32 0
  | .leaf p => p.safe ∧ I32 (p.run t 0)
  | .add a b => a.safe t ∧ b.safe t ∧ I32 (a.eval t + b.eval t)

/-- Every node, including every internal addition, is in range. -/
theorem reduction_safe {d s : Nat} (tree : Reduction d s) (t : Target) (hd : d ≤ 15)
    (hs : s ≤ 255) (h : tree.count ≤ 64) :
    tree.safe t ∧ Partial d s tree.count (tree.eval t) := by
  induction tree with
  | empty => exact ⟨⟨by decide, by decide⟩, partial_zero d s⟩
  | leaf p =>
    have a := execute_step_safe t p hd hs (by decide) (partial_zero d s)
    exact ⟨⟨a.1, a.2.2⟩, a.2.1⟩
  | add a b ia ib =>
    have ha := ia (Nat.le_trans (Nat.le_add_right a.count b.count) h)
    have hb := ib (Nat.le_trans (Nat.le_add_left b.count a.count) h)
    have sum := ha.2.add hb.2
    exact ⟨⟨ha.1, hb.1, sum.i32 h hd hs⟩, sum⟩

/-- Exact envelope for up to 256 weights, 32 cosets and unsigned byte scales. -/
theorem sq4_superblock_safe (tree : Reduction 15 255) (t : Target) (h : tree.count ≤ 64) :
    tree.safe t ∧ Window 132648960 133693440 (tree.eval t) ∧ I32 (tree.eval t) := by
  have r := reduction_safe tree t (by decide) (by decide) h
  exact ⟨r.1, r.2.full h, r.2.i32 h (by decide) (by decide)⟩

/-- Exact envelope with two-bit digits and six-bit scales. -/
theorem sq2_superblock_safe (tree : Reduction 3 63) (t : Target) (h : tree.count ≤ 64) :
    tree.safe t ∧ Window 8193024 8257536 (tree.eval t) ∧ I32 (tree.eval t) := by
  have r := reduction_safe tree t (by decide) (by decide) h
  exact ⟨r.1, r.2.full h, r.2.i32 h (by decide) (by decide)⟩

/-- Numeric precondition only. No dependence on the parity check. -/
def Group.Valid (g : Group) (d s : Nat) : Prop :=
  (∀ i, Window 0 d (g.n i)) ∧ (∀ i, I8 (g.x i)) ∧
    Window 0 1 g.c ∧ Window 0 s g.scale

/-- The complete octet also fits if its two partial corrections are fused. -/
theorem octet_stages {g : Group} {d s : Nat} (hg : g.Valid d s) (hd : d ≤ 15)
    (hs : s ≤ 255) : SafeStages (Int.ofNat (d+1)) g.c g.scale (dot8 g.n g.x) (sum8 g.x) := by
  have p (i : Fin 8) := ((hg.1 i).widen (Nat.le_refl _) hd).mul (hg.2.1 i)
  have x := hg.2.1
  exact stages_safe hd hg.2.2.1 (hg.2.2.2.widen (Nat.le_refl _) hs)
    ((((p i0).add (p i1)).add ((p i2).add (p i3))).add
     (((p i4).add (p i5)).add ((p i6).add (p i7))))
    ((((x i0).add (x i1)).add ((x i2).add (x i3))).add
     (((x i4).add (x i5)).add ((x i6).add (x i7))))

theorem group_bound {g : Group} {d s : Nat} (hg : g.Valid d s) (hd : d ≤ 15) (hs : s ≤ 255) :
    Partial d s 2 (g.weighted (Int.ofNat (d+1))) := by
  let n := hg.1
  let x := hg.2.1
  let l : Packet d s := ⟨low g.n, low g.x, g.c, g.scale,
    ⟨n i0,n i1,n i2,n i3⟩, ⟨x i0,x i1,x i2,x i3⟩, hg.2.2.1, hg.2.2.2⟩
  let r : Packet d s := ⟨high g.n, high g.x, g.c, g.scale,
    ⟨n i4,n i5,n i6,n i7⟩, ⟨x i4,x i5,x i6,x i7⟩, hg.2.2.1, hg.2.2.2⟩
  have a := (execute_step_safe .ptx l hd hs (by decide) (partial_zero d s)).2.1
  have b := (execute_step_safe .ptx r hd hs (by decide) a).2.1
  unfold Group.weighted
  rw [← int_zero_add (g.scale * _), ← execute_group .ptx]
  exact b

theorem total_bound {d s k size : Nat} {f : Nat → Int}
    (h : ∀ i, i < k → Partial d s size (f i)) : Partial d s (k*size) (total f k) := by
  induction k with
  | zero =>
    rw [Nat.zero_mul]
    exact partial_zero d s
  | succ k ih =>
    rw [Nat.succ_mul]
    exact (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))).add (h k (Nat.lt_succ_self k))

/-- Bounds on the actual 4-by-8 traversals. The sized induction above
and the reduction theorem also cover all intermediate partial sums. -/
theorem block_safe {d s : Nat} (data : Tiles) (hd : d ≤ 15) (hs : s ≤ 255)
    (valid : ∀ i, i < 4 → ∀ j, j < 8 → (data i j).Valid d s) :
    let N := Int.ofNat (d+1)
    Partial d s 64 (ptxBlock N data 4 8) ∧ I32 (ptxBlock N data 4 8) ∧
    Partial d s 64 (avxBlock N data 4 8) ∧ I32 (avxBlock N data 4 8) := by
  intro N
  have row (i : Nat) (hi : i < 4) :
      Partial d s (8*2) (total (fun j => (data i j).weighted N) 8) :=
    total_bound (fun j hj => group_bound (valid i hi j hj) hd hs)
  have h : Partial d s 64 (reference N data 4 8) := total_bound (k := 4)
    (f := fun i => total (fun j => (data i j).weighted N) 8) row
  have fits := h.i32 (Nat.le_refl _) hd hs
  rw [ptx_block_exact, avx_block_exact]
  exact ⟨h, fits, h, fits⟩

end HoloEmit.E8
