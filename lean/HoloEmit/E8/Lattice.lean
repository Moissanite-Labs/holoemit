import HoloEmit.E8.Arithmetic

/-! The parity-check description of twice the Gosset lattice.
All coordinates and sums live in ℤ. Extensional statements use pointwise equality. -/

namespace HoloEmit.E8

abbrev Octet := Fin 8 → Int

-- Explicit index witnesses avoid modular conversion of natural literals.
def i0 : Fin 8 := ⟨0, by decide⟩
def i1 : Fin 8 := ⟨1, by decide⟩
def i2 : Fin 8 := ⟨2, by decide⟩
def i3 : Fin 8 := ⟨3, by decide⟩
def i4 : Fin 8 := ⟨4, by decide⟩
def i5 : Fin 8 := ⟨5, by decide⟩
def i6 : Fin 8 := ⟨6, by decide⟩
def i7 : Fin 8 := ⟨7, by decide⟩

def sum8 (x : Octet) : Int :=
  ((x i0 + x i1) + (x i2 + x i3)) + ((x i4 + x i5) + (x i6 + x i7))

def decode (N c : Int) (n : Octet) : Octet := fun i => 2 * n i + (c - N)

def IsBit (c : Int) : Prop := c = 0 ∨ c = 1

/-- Independent membership test. All coordinates have one parity, and the
coordinate sum is a multiple of four. Neither the payload nor its width appears. -/
def DoubleE8 (z : Octet) : Prop :=
  (∃ c, IsBit c ∧ ∀ i, 2 ∣ z i - c) ∧ 4 ∣ sum8 z

def InBox (N : Int) (z : Octet) : Prop := ∀ i, -N ≤ z i ∧ z i < N

def Payload (N c : Int) (n : Octet) : Prop :=
  IsBit c ∧ (∀ i, 0 ≤ n i ∧ n i < N) ∧ 2 ∣ sum8 n

def Represents (N c : Int) (n z : Octet) : Prop :=
  Payload N c n ∧ ∀ i, z i = decode N c n i

/-- Construct a finite tuple from coordinatewise divisibility witnesses. -/
theorem assemble {m : Nat} {R : Fin m → Int → Prop} (h : ∀ i, ∃ a, R i a) :
    ∃ w : Fin m → Int, ∀ i, R i (w i) := by
  induction m with
  | zero => exact ⟨fun _ => 0, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := h ⟨0, Nat.succ_pos m⟩
    obtain ⟨w, hw⟩ := ih (R := fun i => R i.succ) (fun i => h i.succ)
    refine ⟨fun ⟨j, hj⟩ => match j with
      | 0 => a
      | k+1 => w ⟨k, Nat.le_of_succ_le_succ hj⟩, ?_⟩
    intro i
    obtain ⟨j, hj⟩ := i
    cases j with
    | zero => exact ha
    | succ k => exact hw ⟨k, Nat.le_of_succ_le_succ hj⟩

theorem bit_bounds {c : Int} (h : IsBit c) : 0 ≤ c ∧ c ≤ 1 := by
  rcases h with rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem twice_int (x : Int) : 2 * x = x + x := by
  change (1 + 1) * x = x + x
  rw [int_add_mul, int_one_mul]

/-- Adjacent pairs {2u, 2u + 1} are strictly ordered. -/
theorem split_lt {u v c d : Int} (h : u < v) (hc : c ≤ 1) (hd : 0 ≤ d) :
    2 * u + c < 2 * v + d := by
  have h' := int_le_trans (int_add_le_add_left hc u) (Int.add_one_le_of_lt h)
  have h'' := int_add_le_add_left hd v
  rw [int_add_zero] at h''
  rw [twice_int, twice_int, int_add_assoc, int_add_assoc]
  exact int_add_lt_add_of_lt_of_le h (int_le_trans h' h'')

theorem split_le {u v c d : Int} (h : 2 * u + c ≤ 2 * v + d)
    (hc : 0 ≤ c) (hd : d ≤ 1) : u ≤ v := by
  rcases int_lt_or_ge v u with h' | h'
  · exact False.elim (int_lt_irrefl _ (int_lt_of_lt_of_le (split_lt h' hd hc) h))
  · exact h'

theorem split_unique {u v c d : Int} (hc : IsBit c) (hd : IsBit d)
    (h : 2 * u + c = 2 * v + d) : u = v ∧ c = d := by
  have hu := split_le (h ▸ int_le_refl (2*u+c) : 2*u+c ≤ 2*v+d)
    (bit_bounds hc).1 (bit_bounds hd).2
  have hv := split_le (h ▸ int_le_refl (2*u+c) : 2*v+d ≤ 2*u+c)
    (bit_bounds hd).1 (bit_bounds hc).2
  have e := int_le_antisymm hu hv
  rw [e] at h
  have h' := congrArg (fun x => -(2*v) + x) h
  change -(2*v) + (2*v+c) = -(2*v) + (2*v+d) at h'
  rw [← int_add_assoc, ← int_add_assoc, int_neg_add_self, int_zero_add, int_zero_add] at h'
  exact ⟨e, h'⟩

theorem uncenter (N c n : Int) : 2 * n + (c - N) + N = 2 * n + c := by
  rw [int_sub_eq_add_neg, int_add_assoc, int_add_assoc, int_neg_add_self, int_add_zero]

theorem center_bounds (N n : Int) {c : Int} (hc : IsBit c) :
    (0 ≤ n ∧ n < N) ↔ (-N ≤ 2 * n + (c - N) ∧ 2 * n + (c - N) < N) := by
  have ⟨lo, hi⟩ := bit_bounds hc
  constructor
  · intro hn
    have a := int_add_le_add_both (int_add_le_add_both hn.1 hn.1) lo
    have b := split_lt hn.2 hi (int_le_refl 0)
    rw [int_add_zero, twice_int N] at b
    rw [← twice_int n] at a
    have a' := int_add_le_add_right a (-N)
    have b' := int_add_lt_add_right b (-N)
    rw [int_zero_add, int_zero_add, int_zero_add, int_add_assoc] at a'
    rw [int_add_assoc, int_add_assoc N, int_add_neg_self, int_add_zero] at b'
    exact ⟨a', b'⟩
  · intro hz
    have a := int_add_le_add_right hz.1 N
    have b := int_add_lt_add_right hz.2 N
    rw [int_neg_add_self, uncenter] at a
    rw [uncenter, ← twice_int N] at b
    refine ⟨split_le (u := 0) (c := 0) a (int_le_refl 0) hi, ?_⟩
    rcases int_lt_or_ge n N with h | h
    · exact h
    · have h' := int_add_le_add_both (int_add_le_add_both h h) lo
      rw [int_add_zero, ← twice_int N, ← twice_int n] at h'
      exact False.elim (int_lt_irrefl _ (int_lt_of_lt_of_le b h'))

theorem affine_pair (u v a b : Int) :
    (2*u + a) + (2*v + b) = 2*(u+v) + (a+b) := by
  rw [int_add_assoc, ← int_add_assoc a, int_add_comm a, int_add_assoc (2*v),
    ← int_add_assoc, ← int_mul_add]

theorem affine_sum {z n : Octet} {b : Int} (h : ∀ i, z i = 2 * n i + b) :
    sum8 z = 2 * sum8 n + 8 * b := by
  unfold sum8
  rw [h, h, h, h, h, h, h, h]
  rw [affine_pair, affine_pair, affine_pair (n i4), affine_pair (n i6)]
  rw [affine_pair, affine_pair, affine_pair]
  change _ = _ + (2 * (2 * 2)) * b
  rw [int_mul_assoc 2, int_mul_assoc 2, twice_int (2*(2*b)), twice_int (2*b), twice_int b]

/-- The rank-one translation contributes a multiple of eight to the sum. -/
theorem sum_check {z n : Octet} {N c : Int} (h : ∀ i, z i = decode N c n i) :
    4 ∣ sum8 z ↔ 2 ∣ sum8 n := by
  have s := affine_sum (n := n) (b := c - N) h
  constructor
  · rintro ⟨r, hr⟩
    have e := congrArg (fun t => t + -(8*(c-N))) (s.symm.trans hr)
    change (2*sum8 n + 8*(c-N)) + -(8*(c-N)) = 4*r + -(8*(c-N)) at e
    rw [int_add_assoc, int_add_neg_self, int_add_zero] at e
    refine ⟨r - 2*(c-N), ?_⟩
    have f : 2 * sum8 n = 2 * (2 * (r - 2*(c-N))) := by
      rw [e, ← int_mul_assoc, int_sub_eq_add_neg r, int_mul_add (2*2),
        int_mul_neg (2*2), ← int_mul_assoc]
      rfl
    have g := congrArg (fun t => t + 0) f
    exact (split_unique (Or.inl rfl) (Or.inl rfl) g).1
  · rintro ⟨r, hr⟩
    refine ⟨r + 2*(c-N), ?_⟩
    rw [s, hr, int_mul_add, ← int_mul_assoc, ← int_mul_assoc 4]
    rfl

theorem common_parity {N c : Int} {n z : Octet} (even : 2 ∣ N)
    (h : ∀ i, z i = decode N c n i) : ∀ i, 2 ∣ z i - c := by
  obtain ⟨q, hq⟩ := even
  intro i
  refine ⟨n i - q, ?_⟩
  rw [h i, hq]
  unfold decode
  rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_add_assoc, int_add_comm c,
    int_add_assoc, int_add_neg_self, int_add_zero, int_sub_eq_add_neg, int_mul_add, int_mul_neg]

theorem recover_payload {N c : Int} {z : Octet} (even : 2 ∣ N)
    (h : ∀ i, 2 ∣ z i - c) : ∃ n, ∀ i, z i = decode N c n i := by
  obtain ⟨q, hq⟩ := even
  refine assemble (R := fun i u => z i = 2*u + (c-N)) ?_
  intro i
  obtain ⟨w, hw⟩ := h i
  refine ⟨w + q, ?_⟩
  rw [hq, int_mul_add, ← hw, int_sub_eq_add_neg, int_sub_eq_add_neg]
  rw [int_add_assoc, int_add_comm c, ← int_add_assoc (2*q), int_add_neg_self,
    int_zero_add, int_add_assoc, int_neg_add_self, int_add_zero]

/-- Centering by any even N preserves both lattice checks. -/
theorem encode_sound {N c : Int} {z n : Octet} (even : 2 ∣ N) (h : Represents N c n z) :
    DoubleE8 z ∧ InBox N z := by
  obtain ⟨⟨hc, hb, hs⟩, he⟩ := h
  refine ⟨⟨⟨c, hc, common_parity even he⟩, (sum_check he).mpr hs⟩, ?_⟩
  intro i
  rw [he i]
  exact (center_bounds N (n i) hc).mp (hb i)

/-- For both selectors the range and parity tests are necessary and sufficient. -/
theorem payload_iff_decode {N c : Int} (even : 2 ∣ N) (hc : IsBit c) (n : Octet) :
    Payload N c n ↔ DoubleE8 (decode N c n) ∧ InBox N (decode N c n) := by
  constructor
  · intro hp
    exact encode_sound even (c := c) (n := n) ⟨hp, fun _ => rfl⟩
  · intro h
    have he : ∀ i, decode N c n i = decode N c n i := fun _ => rfl
    exact ⟨hc, fun i => (center_bounds N (n i) hc).mpr (h.2 i), (sum_check he).mp h.1.2⟩

theorem encode_complete {N : Int} {z : Octet} (even : 2 ∣ N)
    (hz : DoubleE8 z) (hb : InBox N z) : ∃ c n, Represents N c n z := by
  obtain ⟨⟨c, hc, hp⟩, hs⟩ := hz
  obtain ⟨n, he⟩ := recover_payload even hp
  refine ⟨c, n, ⟨hc, ?_, (sum_check he).mp hs⟩, he⟩
  intro i
  have h := hb i
  rw [he i] at h
  exact (center_bounds N (n i) hc).mpr h

/-- Injective before restricting to payloads with even coordinate sum. -/
theorem decode_injective {N c d : Int} {n m : Octet} (hc : IsBit c) (hd : IsBit d)
    (he : ∀ i, decode N c n i = decode N d m i) : c = d ∧ ∀ i, n i = m i := by
  have per (i : Fin 8) : n i = m i ∧ c = d := by
    apply split_unique hc hd
    rw [← uncenter N c, ← uncenter N d]
    exact congrArg (fun t => t + N) (he i)
  exact ⟨(per i0).2, fun i => (per i).1⟩

/-- Exactly one selector and exactly one digit in every lane. -/
def UniqueEncoding (N : Int) (z : Octet) : Prop :=
  ∃ c n, Represents N c n z ∧
    ∀ d m, Represents N d m z → c = d ∧ ∀ i, n i = m i

theorem glue_iff {N : Int} (even : 2 ∣ N) (z : Octet) :
    DoubleE8 z ∧ InBox N z ↔ UniqueEncoding N z := by
  constructor
  · intro h
    obtain ⟨c, n, he⟩ := encode_complete even h.1 h.2
    refine ⟨c, n, he, ?_⟩
    intro d m hd
    exact decode_injective he.1.1 hd.1.1 (fun i => (he.2 i).symm.trans (hd.2 i))
  · rintro ⟨_, _, he, _⟩
    exact encode_sound even he

theorem sq4_glue_iff (z : Octet) : DoubleE8 z ∧ InBox 16 z ↔ UniqueEncoding 16 z :=
  glue_iff ⟨8, rfl⟩ z

theorem sq2_glue_iff (z : Octet) : DoubleE8 z ∧ InBox 4 z ↔ UniqueEncoding 4 z :=
  glue_iff ⟨2, rfl⟩ z

end HoloEmit.E8
