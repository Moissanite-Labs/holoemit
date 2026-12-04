/-
  HoloEmitLift/WHTAlgebra.lean

  Tier-2 Mathematical Core: Arbitrary-Size (`N = 2^k`) Sylvester Walsh-Hadamard
  Transform (`H_2, H_4, H_8, H_16, H_32, H_64, ...`), exact equivalence with
  `(-1)^{popcount(i & j)}`, exact equivalence with `k`-stage XOR-butterfly networks,
  Parseval energy conservation (`||H_N x||^2 = N ||x||^2`), exact involution
  (`H_N (H_N x) = N x`), and per-stage 32-bit no-overflow bounds.

  Pure-Init Lean 4.36.0: zero Mathlib, zero `Std`, zero `Classical.choice`, zero `sorry`.
-/

import HoloEmitLift.Int32Semantics

namespace HoloEmitLift

/-- Finite exact integer summation `∑_{i=0}^{n-1} f(i)`. -/
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

/-- Exact squared Euclidean norm `∑_{i=0}^{n-1} (x i)^2`. -/
def normSq (n : Nat) (x : Nat → Int) : Int :=
  sumRange n (fun i => x i * x i)

/-- Exact Sylvester Walsh-Hadamard matrix entry `(H_{2^k})_{i, j} ∈ {-1, 1}`. -/
def hadMat : Nat → Nat → Nat → Int
  | 0, _, _ => 1
  | k + 1, i, j =>
    let h := 2 ^ k
    (if h ≤ i ∧ h ≤ j then (-1 : Int) else 1) * hadMat k (i % h) (j % h)

/-- Structural popcount of the lowest `k` bits of `n`. -/
def popcountLow : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => popcountLow k (n % 2 ^ k) + (n / 2 ^ k) % 2

/-- Bit-parity Walsh-Hadamard sign `(-1)^{popcount_k(i & j)}`. -/
def bitParitySign (k i j : Nat) : Int :=
  if popcountLow k (i &&& j) % 2 = 0 then 1 else -1

/-- Exact matrix-vector product `(H_{2^k} x)_i = ∑_{j < 2^k} (H_{2^k})_{i,j} x_j`. -/
def whtMatVec (k : Nat) (x : Nat → Int) (i : Nat) : Int :=
  sumRange (2 ^ k) (fun j => hadMat k i j * x j)

/-- Single XOR-butterfly stage `s` (`mask = 2^s`) on an unbounded-precision integer vector. -/
def butterflyStage (s : Nat) (v : Nat → Int) (lane : Nat) : Int :=
  let mask := 2 ^ s
  let partner := lane ^^^ mask
  if (lane &&& mask) = 0 then
    v lane + v partner
  else
    v partner - v lane

/-- Execute `m` sequential butterfly stages `0, 1, ..., m - 1` on `x`. -/
def runButterflies : Nat → (Nat → Int) → (Nat → Int)
  | 0, x => x
  | m + 1, x => butterflyStage m (runButterflies m x)

/-! ### Exact `sumRange` Algebra -/

theorem sumRange_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ i, i < n → f i = g i) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumRange
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumRange
    rw [ih]
    dsimp only
    omega

theorem sumRange_sub (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i - g i) = sumRange n f - sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumRange
    rw [ih]
    dsimp only
    omega

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    unfold sumRange
    rw [ih, Int.mul_add]

theorem sumRange_split (a b : Nat) (f : Nat → Int) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    have heq : a + (b + 1) = (a + b) + 1 := Nat.add_assoc a b 1
    rw [heq]
    change sumRange (a + b) f + f (a + b) = sumRange a f + (sumRange b (fun i => f (a + i)) + f (a + b))
    rw [ih]
    omega

theorem two_pow_succ_eq_add (k : Nat) : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
  rw [Nat.pow_succ]
  omega

theorem sumRange_two_pow_succ (k : Nat) (f : Nat → Int) :
    sumRange (2 ^ (k + 1)) f = sumRange (2 ^ k) f + sumRange (2 ^ k) (fun i => f (2 ^ k + i)) := by
  rw [two_pow_succ_eq_add k]
  exact sumRange_split (2 ^ k) (2 ^ k) f

/-! ### Bitwise Decomposition Lemmas for `2^k` Butterfly Indexing -/

private theorem nat_testBit_two_pow (k b : Nat) : (2 ^ k).testBit b = decide (b = k) := by
  rw [Nat.testBit_two_pow]
  if h : b = k then
    subst h; simp
  else
    have hne : k ≠ b := fun heq => h heq.symm
    simp [h, hne]

theorem low_and_two_pow (k i : Nat) (hi : i < 2 ^ k) : i &&& 2 ^ k = 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and, nat_testBit_two_pow, Nat.zero_testBit]
  if hb : b = k then
    subst hb
    have hfalse : i.testBit b = false := Nat.testBit_lt_two_pow hi
    simp [hfalse]
  else
    simp [hb]

theorem low_xor_two_pow (k i : Nat) (hi : i < 2 ^ k) : i ^^^ 2 ^ k = 2 ^ k + i := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_xor, nat_testBit_two_pow]
  if hlt : b < k then
    have hne : b ≠ k := Nat.ne_of_lt hlt
    simp only [hne, decide_false, Bool.bne_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow_div : 2 ^ k = 2 ^ b * 2 ^ (k - b) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hdiv : (2 ^ k + i) / 2 ^ b = 2 ^ (k - b) + i / 2 ^ b := by
      rw [hpow_div, Nat.mul_add_div hpos]
    have heven : 2 ^ (k - b) % 2 = 0 := by
      have hge1 : 1 ≤ k - b := by omega
      have hsplit : k - b = (k - b - 1) + 1 := by omega
      rw [hsplit, Nat.pow_succ]
      omega
    rw [hdiv]
    have hmod : (2 ^ (k - b) + i / 2 ^ b) % 2 = (i / 2 ^ b) % 2 := by omega
    rw [hmod]
  else if heq : b = k then
    subst heq
    have hfalse : i.testBit b = false := Nat.testBit_lt_two_pow hi
    simp only [hfalse, decide_true, Bool.false_bne]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hdiv : (2 ^ b + i) / 2 ^ b = 1 := by
      rw [Nat.add_div_left i hpos, Nat.div_eq_of_lt hi]
    rw [hdiv]
    rfl
  else
    have hgt : k < b := by omega
    have hne : b ≠ k := by omega
    have hpow_le : 2 ^ (k + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have hsum_lt : 2 ^ k + i < 2 ^ b := by
      have h2 := two_pow_succ_eq_add k
      omega
    have hfalse_i : i.testBit b = false := Nat.testBit_lt_two_pow (by omega)
    have hfalse_sum : (2 ^ k + i).testBit b = false := Nat.testBit_lt_two_pow hsum_lt
    simp [hne, hfalse_i, hfalse_sum]

theorem high_and_two_pow (k r : Nat) (hr : r < 2 ^ k) : (2 ^ k + r) &&& 2 ^ k = 2 ^ k := by
  have h1 : 2 ^ k + r = r ^^^ 2 ^ k := (low_xor_two_pow k r hr).symm
  rw [h1]
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and, Nat.testBit_xor, nat_testBit_two_pow]
  if hb : b = k then
    subst hb
    have hfalse : r.testBit b = false := Nat.testBit_lt_two_pow hr
    simp [hfalse]
  else
    simp [hb]

theorem high_xor_two_pow (k r : Nat) (hr : r < 2 ^ k) : (2 ^ k + r) ^^^ 2 ^ k = r := by
  have h1 : 2 ^ k + r = r ^^^ 2 ^ k := (low_xor_two_pow k r hr).symm
  rw [h1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem shift_and_low_pow (s k r : Nat) (hsk : s < k) (hr : r < 2 ^ k) :
    (2 ^ k + r) &&& 2 ^ s = r &&& 2 ^ s := by
  have h1 : 2 ^ k + r = r ^^^ 2 ^ k := (low_xor_two_pow k r hr).symm
  rw [h1]
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, nat_testBit_two_pow, nat_testBit_two_pow]
  if hbs : b = s then
    subst hbs
    have hne : b ≠ k := Nat.ne_of_lt hsk
    simp [hne]
  else
    simp [hbs]

private theorem two_pow_lt_two_pow {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have hle : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
  have h2 := two_pow_succ_eq_add a
  have hp := Nat.two_pow_pos a
  omega

theorem shift_xor_low_pow (s k r : Nat) (hsk : s < k) (hr : r < 2 ^ k) :
    (2 ^ k + r) ^^^ 2 ^ s = 2 ^ k + (r ^^^ 2 ^ s) := by
  have hr2 : r ^^^ 2 ^ s < 2 ^ k := by
    have hs_lt : 2 ^ s < 2 ^ k := two_pow_lt_two_pow hsk
    exact Nat.xor_lt_two_pow hr hs_lt
  rw [← low_xor_two_pow k r hr, ← low_xor_two_pow k (r ^^^ 2 ^ s) hr2]
  rw [Nat.xor_assoc, Nat.xor_comm (2 ^ k) (2 ^ s), ← Nat.xor_assoc]

/-! ### Exact Sylvester = `(-1)^{popcount(i & j)}` Equivalence -/

theorem hadMat_eq_bitParitySign (k i j : Nat) (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    hadMat k i j = bitParitySign k i j := by
  induction k generalizing i j with
  | zero =>
    unfold hadMat bitParitySign popcountLow
    rfl
  | succ k ih =>
    unfold hadMat bitParitySign popcountLow
    have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hi_mod : i % 2 ^ k < 2 ^ k := Nat.mod_lt i hpow_pos
    have hj_mod : j % 2 ^ k < 2 ^ k := Nat.mod_lt j hpow_pos
    have hih := ih (i % 2 ^ k) (j % 2 ^ k) hi_mod hj_mod
    unfold bitParitySign at hih
    dsimp only
    rw [hih]
    have hand_mod : (i &&& j) % 2 ^ k = (i % 2 ^ k) &&& (j % 2 ^ k) := by
      apply Nat.eq_of_testBit_eq
      intro b
      rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_and,
          Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      cases decide (b < k) <;> simp
    have hand_div : ((i &&& j) / 2 ^ k) % 2 = if 2 ^ k ≤ i ∧ 2 ^ k ≤ j then 1 else 0 := by
      have htb : ((i &&& j) / 2 ^ k) % 2 = if (i &&& j).testBit k then 1 else 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hlt2 : ((i &&& j) / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
        if heq1 : ((i &&& j) / 2 ^ k) % 2 = 1 then
          simp [heq1]
        else
          have h0 : ((i &&& j) / 2 ^ k) % 2 = 0 := by omega
          simp [h0]
      rw [htb, Nat.testBit_and]
      have hbi : i.testBit k = decide (2 ^ k ≤ i) := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have h2 : i < 2 ^ k + 2 ^ k := by rw [← two_pow_succ_eq_add]; exact hi
        if hle : 2 ^ k ≤ i then
          have hdiv : i / 2 ^ k = 1 := by
            have h1 : i = 2 ^ k + (i - 2 ^ k) := by omega
            have hrem : i - 2 ^ k < 2 ^ k := by omega
            rw [h1, Nat.add_div_left _ hpow_pos, Nat.div_eq_of_lt hrem]
          simp [hle, hdiv]
        else
          have hdiv : i / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
          simp [hle, hdiv]
      have hbj : j.testBit k = decide (2 ^ k ≤ j) := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have h2 : j < 2 ^ k + 2 ^ k := by rw [← two_pow_succ_eq_add]; exact hj
        if hle : 2 ^ k ≤ j then
          have hdiv : j / 2 ^ k = 1 := by
            have h1 : j = 2 ^ k + (j - 2 ^ k) := by omega
            have hrem : j - 2 ^ k < 2 ^ k := by omega
            rw [h1, Nat.add_div_left _ hpow_pos, Nat.div_eq_of_lt hrem]
          simp [hle, hdiv]
        else
          have hdiv : j / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
          simp [hle, hdiv]
      rw [hbi, hbj]
      if h1 : 2 ^ k ≤ i then
        if h2 : 2 ^ k ≤ j then
          simp [h1, h2]
        else
          simp [h1, h2]
      else
        simp [h1]
    rw [hand_mod, hand_div]
    if hcond : 2 ^ k ≤ i ∧ 2 ^ k ≤ j then
      simp only [hcond, and_self, ↓reduceIte]
      have hmod2 : popcountLow k (i % 2 ^ k &&& j % 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      if heven : popcountLow k (i % 2 ^ k &&& j % 2 ^ k) % 2 = 0 then
        have hodd : (popcountLow k (i % 2 ^ k &&& j % 2 ^ k) + 1) % 2 = 1 := by omega
        simp [heven, hodd]
      else
        have hodd : (popcountLow k (i % 2 ^ k &&& j % 2 ^ k) + 1) % 2 = 0 := by omega
        simp [heven, hodd]
    else
      simp [hcond]

/-! ### Exact Recursive Block Structure, Linearity, Parseval, and Involution -/

theorem whtMatVec_congr (k : Nat) (x y : Nat → Int) (i : Nat)
    (h : ∀ j, j < 2 ^ k → x j = y j) : whtMatVec k x i = whtMatVec k y i := by
  unfold whtMatVec
  apply sumRange_congr
  intro j hj
  rw [h j hj]

theorem whtMatVec_add (k : Nat) (x y : Nat → Int) (i : Nat) :
    whtMatVec k (fun j => x j + y j) i = whtMatVec k x i + whtMatVec k y i := by
  unfold whtMatVec
  rw [← sumRange_add]
  apply sumRange_congr
  intro j _
  rw [Int.mul_add]

theorem whtMatVec_sub (k : Nat) (x y : Nat → Int) (i : Nat) :
    whtMatVec k (fun j => x j - y j) i = whtMatVec k x i - whtMatVec k y i := by
  unfold whtMatVec
  rw [← sumRange_sub]
  apply sumRange_congr
  intro j _
  rw [Int.mul_sub]

theorem whtMatVec_succ_lo (k : Nat) (x : Nat → Int) (i : Nat) (hi : i < 2 ^ k) :
    whtMatVec (k + 1) x i =
      whtMatVec k x i + whtMatVec k (fun j => x (2 ^ k + j)) i := by
  unfold whtMatVec
  rw [sumRange_two_pow_succ]
  have h1 : sumRange (2 ^ k) (fun j => hadMat (k + 1) i j * x j) =
      sumRange (2 ^ k) (fun j => hadMat k i j * x j) := by
    apply sumRange_congr
    intro j hj
    have hnot : ¬ (2 ^ k ≤ i ∧ 2 ^ k ≤ j) := by omega
    change ((if 2 ^ k ≤ i ∧ 2 ^ k ≤ j then (-1 : Int) else 1) * hadMat k (i % 2 ^ k) (j % 2 ^ k)) * x j = _
    simp only [hnot, ↓reduceIte, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Int.one_mul]
  have h2 : sumRange (2 ^ k) (fun j => hadMat (k + 1) i (2 ^ k + j) * x (2 ^ k + j)) =
      sumRange (2 ^ k) (fun j => hadMat k i j * x (2 ^ k + j)) := by
    apply sumRange_congr
    intro j hj
    have hnot : ¬ (2 ^ k ≤ i ∧ 2 ^ k ≤ 2 ^ k + j) := by omega
    have hmod : (2 ^ k + j) % 2 ^ k = j := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hj]
    change ((if 2 ^ k ≤ i ∧ 2 ^ k ≤ 2 ^ k + j then (-1 : Int) else 1) * hadMat k (i % 2 ^ k) ((2 ^ k + j) % 2 ^ k)) * x (2 ^ k + j) = _
    simp only [hnot, ↓reduceIte, Nat.mod_eq_of_lt hi, hmod, Int.one_mul]
  rw [h1, h2]

theorem whtMatVec_succ_hi (k : Nat) (x : Nat → Int) (r : Nat) (hr : r < 2 ^ k) :
    whtMatVec (k + 1) x (2 ^ k + r) =
      whtMatVec k x r - whtMatVec k (fun j => x (2 ^ k + j)) r := by
  unfold whtMatVec
  rw [sumRange_two_pow_succ]
  have hmod_r : (2 ^ k + r) % 2 ^ k = r := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hr]
  have h1 : sumRange (2 ^ k) (fun j => hadMat (k + 1) (2 ^ k + r) j * x j) =
      sumRange (2 ^ k) (fun j => hadMat k r j * x j) := by
    apply sumRange_congr
    intro j hj
    have hnot : ¬ (2 ^ k ≤ 2 ^ k + r ∧ 2 ^ k ≤ j) := by omega
    change ((if 2 ^ k ≤ 2 ^ k + r ∧ 2 ^ k ≤ j then (-1 : Int) else 1) * hadMat k ((2 ^ k + r) % 2 ^ k) (j % 2 ^ k)) * x j = _
    simp only [hnot, ↓reduceIte, hmod_r, Nat.mod_eq_of_lt hj, Int.one_mul]
  have h2 : sumRange (2 ^ k) (fun j => hadMat (k + 1) (2 ^ k + r) (2 ^ k + j) * x (2 ^ k + j)) =
      - sumRange (2 ^ k) (fun j => hadMat k r j * x (2 ^ k + j)) := by
    have hneg : sumRange (2 ^ k) (fun j => (-1 : Int) * (hadMat k r j * x (2 ^ k + j))) =
        (-1 : Int) * sumRange (2 ^ k) (fun j => hadMat k r j * x (2 ^ k + j)) :=
      sumRange_mul_left (2 ^ k) (-1) _
    have hcongr : sumRange (2 ^ k) (fun j => hadMat (k + 1) (2 ^ k + r) (2 ^ k + j) * x (2 ^ k + j)) =
        sumRange (2 ^ k) (fun j => (-1 : Int) * (hadMat k r j * x (2 ^ k + j))) := by
      apply sumRange_congr
      intro j hj
      have hyes : 2 ^ k ≤ 2 ^ k + r ∧ 2 ^ k ≤ 2 ^ k + j := ⟨by omega, by omega⟩
      have hmod_j : (2 ^ k + j) % 2 ^ k = j := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hj]
      change ((if 2 ^ k ≤ 2 ^ k + r ∧ 2 ^ k ≤ 2 ^ k + j then (-1 : Int) else 1) *
        hadMat k ((2 ^ k + r) % 2 ^ k) ((2 ^ k + j) % 2 ^ k)) * x (2 ^ k + j) = _
      simp only [hyes, and_self, ↓reduceIte, hmod_r, hmod_j, Int.mul_assoc]
    rw [hcongr, hneg]
    omega
  rw [h1, h2]
  dsimp only
  omega

/-- **THEOREM (Exact Parseval Energy Conservation for ALL `N = 2^k`)**:
    `||H_{2^k} x||^2 = 2^k · ||x||^2` over exact integers `Int`. -/
theorem wht_parseval (k : Nat) (x : Nat → Int) :
    normSq (2 ^ k) (whtMatVec k x) = ((2 ^ k : Nat) : Int) * normSq (2 ^ k) x := by
  induction k generalizing x with
  | zero =>
    simp [normSq, whtMatVec, sumRange, hadMat]
  | succ k ih =>
    unfold normSq
    rw [sumRange_two_pow_succ]
    have hlo : sumRange (2 ^ k) (fun i => whtMatVec (k + 1) x i * whtMatVec (k + 1) x i) =
        sumRange (2 ^ k) (fun i =>
          (whtMatVec k x i + whtMatVec k (fun j => x (2 ^ k + j)) i) *
          (whtMatVec k x i + whtMatVec k (fun j => x (2 ^ k + j)) i)) := by
      apply sumRange_congr
      intro i hi
      rw [whtMatVec_succ_lo k x i hi]
    have hhi : sumRange (2 ^ k) (fun r => whtMatVec (k + 1) x (2 ^ k + r) * whtMatVec (k + 1) x (2 ^ k + r)) =
        sumRange (2 ^ k) (fun r =>
          (whtMatVec k x r - whtMatVec k (fun j => x (2 ^ k + j)) r) *
          (whtMatVec k x r - whtMatVec k (fun j => x (2 ^ k + j)) r)) := by
      apply sumRange_congr
      intro r hr
      rw [whtMatVec_succ_hi k x r hr]
    rw [hlo, hhi, ← sumRange_add]
    have hpara : sumRange (2 ^ k) (fun i =>
        (whtMatVec k x i + whtMatVec k (fun j => x (2 ^ k + j)) i) *
        (whtMatVec k x i + whtMatVec k (fun j => x (2 ^ k + j)) i) +
        (whtMatVec k x i - whtMatVec k (fun j => x (2 ^ k + j)) i) *
        (whtMatVec k x i - whtMatVec k (fun j => x (2 ^ k + j)) i)) =
        sumRange (2 ^ k) (fun i =>
          (2 : Int) * (whtMatVec k x i * whtMatVec k x i +
            whtMatVec k (fun j => x (2 ^ k + j)) i * whtMatVec k (fun j => x (2 ^ k + j)) i)) := by
      apply sumRange_congr
      intro i _
      let a := whtMatVec k x i
      let b := whtMatVec k (fun j => x (2 ^ k + j)) i
      change (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b)
      have h1 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
      have h2 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      omega
    rw [hpara, sumRange_mul_left, sumRange_add]
    have ih1 : sumRange (2 ^ k) (fun i => whtMatVec k x i * whtMatVec k x i) =
        ((2 ^ k : Nat) : Int) * normSq (2 ^ k) x := ih x
    have ih2 : sumRange (2 ^ k) (fun i => whtMatVec k (fun j => x (2 ^ k + j)) i *
          whtMatVec k (fun j => x (2 ^ k + j)) i) =
        ((2 ^ k : Nat) : Int) * normSq (2 ^ k) (fun j => x (2 ^ k + j)) :=
      ih (fun j => x (2 ^ k + j))
    rw [ih1, ih2]
    unfold normSq
    rw [sumRange_two_pow_succ]
    have hpow : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by
      rw [two_pow_succ_eq_add]
      omega
    rw [hpow, ← Int.mul_add, ← Int.mul_assoc]

/-- **THEOREM (Exact Involution for ALL `N = 2^k`)**:
    `H_{2^k} (H_{2^k} x) = 2^k · x` on all coordinates `i < 2^k`. -/
theorem wht_involution (k : Nat) (x : Nat → Int) (i : Nat) (hi : i < 2 ^ k) :
    whtMatVec k (whtMatVec k x) i = ((2 ^ k : Nat) : Int) * x i := by
  induction k generalizing x i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [whtMatVec, sumRange, hadMat]
  | succ k ih =>
    have hpow : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by
      rw [two_pow_succ_eq_add]
      omega
    have hlo_vec : ∀ r, r < 2 ^ k →
        whtMatVec k (whtMatVec (k + 1) x) r =
          ((2 ^ k : Nat) : Int) * x r + ((2 ^ k : Nat) : Int) * x (2 ^ k + r) := by
      intro r hr
      have hcongr : whtMatVec k (whtMatVec (k + 1) x) r =
          whtMatVec k (fun j => whtMatVec k x j + whtMatVec k (fun t => x (2 ^ k + t)) j) r :=
        whtMatVec_congr k _ _ r (fun j hj => whtMatVec_succ_lo k x j hj)
      rw [hcongr, whtMatVec_add, ih x r hr, ih (fun t => x (2 ^ k + t)) r hr]
    have hhi_vec : ∀ r, r < 2 ^ k →
        whtMatVec k (fun j => whtMatVec (k + 1) x (2 ^ k + j)) r =
          ((2 ^ k : Nat) : Int) * x r - ((2 ^ k : Nat) : Int) * x (2 ^ k + r) := by
      intro r hr
      have hcongr : whtMatVec k (fun j => whtMatVec (k + 1) x (2 ^ k + j)) r =
          whtMatVec k (fun j => whtMatVec k x j - whtMatVec k (fun t => x (2 ^ k + t)) j) r :=
        whtMatVec_congr k _ _ r (fun j hj => whtMatVec_succ_hi k x j hj)
      rw [hcongr, whtMatVec_sub, ih x r hr, ih (fun t => x (2 ^ k + t)) r hr]
    if hlt : i < 2 ^ k then
      rw [whtMatVec_succ_lo k _ i hlt, hlo_vec i hlt, hhi_vec i hlt, hpow, Int.mul_assoc]
      omega
    else
      let r := i - 2 ^ k
      have hr : r < 2 ^ k := by
        have h2 := two_pow_succ_eq_add k
        omega
      have hi_eq : i = 2 ^ k + r := by omega
      rw [hi_eq, whtMatVec_succ_hi k _ r hr, hlo_vec r hr, hhi_vec r hr, hpow, Int.mul_assoc]
      omega

/-! ### Exact Butterfly Network Equivalence & Per-Stage No-Overflow Bounds -/

theorem runButterflies_shift (m k : Nat) (hmk : m ≤ k) (x : Nat → Int) (r : Nat) (hr : r < 2 ^ k) :
    runButterflies m x (2 ^ k + r) = runButterflies m (fun j => x (2 ^ k + j)) r := by
  induction m generalizing r with
  | zero => rfl
  | succ m ih =>
    have hm_lt : m < k := Nat.lt_of_succ_le hmk
    have hm_le : m ≤ k := Nat.le_of_lt hm_lt
    unfold runButterflies butterflyStage
    dsimp only
    rw [shift_and_low_pow m k r hm_lt hr, shift_xor_low_pow m k r hm_lt hr]
    have hr_xor : r ^^^ 2 ^ m < 2 ^ k := by
      have hpow_lt : 2 ^ m < 2 ^ k := two_pow_lt_two_pow hm_lt
      exact Nat.xor_lt_two_pow hr hpow_lt
    rw [ih hm_le r hr, ih hm_le (r ^^^ 2 ^ m) hr_xor]

theorem runButterflies_congr (m k : Nat) (hmk : m ≤ k) (x y : Nat → Int)
    (hxy : ∀ j, j < 2 ^ k → x j = y j) (i : Nat) (hi : i < 2 ^ k) :
    runButterflies m x i = runButterflies m y i := by
  induction m generalizing i with
  | zero => exact hxy i hi
  | succ m ih =>
    have hm_lt : m < k := Nat.lt_of_succ_le hmk
    have hm_le : m ≤ k := Nat.le_of_lt hm_lt
    unfold runButterflies butterflyStage
    dsimp only
    have hi_xor : i ^^^ 2 ^ m < 2 ^ k := by
      have hpow_lt : 2 ^ m < 2 ^ k := two_pow_lt_two_pow hm_lt
      exact Nat.xor_lt_two_pow hi hpow_lt
    rw [ih hm_le i hi, ih hm_le (i ^^^ 2 ^ m) hi_xor]

/-- **THEOREM (Exact Equivalence of `k`-Stage XOR-Butterfly Network & Sylvester WHT Matrix-Vector Product)**:
    For EVERY `k : Nat`, ANY `x : Nat → Int`, and EVERY lane `i < 2^k`:
    `runButterflies k x i = whtMatVec k x i`. -/
theorem runButterflies_eq_whtMatVec (k : Nat) (x : Nat → Int) (i : Nat) (hi : i < 2 ^ k) :
    runButterflies k x i = whtMatVec k x i := by
  induction k generalizing x i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [runButterflies, whtMatVec, sumRange, hadMat]
  | succ k ih =>
    unfold runButterflies butterflyStage
    dsimp only
    if hlt : i < 2 ^ k then
      have hand := low_and_two_pow k i hlt
      have hxor := low_xor_two_pow k i hlt
      rw [hand, hxor]
      simp only [↓reduceIte]
      rw [runButterflies_shift k k (Nat.le_refl k) x i hlt]
      rw [ih x i hlt, ih (fun j => x (2 ^ k + j)) i hlt]
      rw [whtMatVec_succ_lo k x i hlt]
    else
      let r := i - 2 ^ k
      have hr : r < 2 ^ k := by
        have h2 := two_pow_succ_eq_add k
        omega
      have hi_eq : i = 2 ^ k + r := by omega
      rw [hi_eq]
      have hand := high_and_two_pow k r hr
      have hxor := high_xor_two_pow k r hr
      have hne : 2 ^ k ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos k)
      rw [hand, hxor]
      simp only [hne, ↓reduceIte]
      rw [runButterflies_shift k k (Nat.le_refl k) x r hr]
      rw [ih x r hr, ih (fun j => x (2 ^ k + j)) r hr]
      rw [whtMatVec_succ_hi k x r hr]

/-- Every single butterfly stage at most doubles the infinity-norm bound `B`. -/
theorem butterflyStage_bound (s k : Nat) (hsk : s < k) (v : Nat → Int) (B : Int)
    (hv : ∀ i, i < 2 ^ k → -B ≤ v i ∧ v i ≤ B) :
    ∀ i, i < 2 ^ k → -(2 * B) ≤ butterflyStage s v i ∧ butterflyStage s v i ≤ 2 * B := by
  intro i hi
  unfold butterflyStage
  dsimp only
  have hi_xor : i ^^^ 2 ^ s < 2 ^ k := by
    have hpow_lt : 2 ^ s < 2 ^ k := two_pow_lt_two_pow hsk
    exact Nat.xor_lt_two_pow hi hpow_lt
  have h1 := hv i hi
  have h2 := hv (i ^^^ 2 ^ s) hi_xor
  if hbit : (i &&& 2 ^ s) = 0 then
    simp only [hbit, ↓reduceIte]
    exact ⟨by omega, by omega⟩
  else
    simp only [hbit, ↓reduceIte]
    exact ⟨by omega, by omega⟩

/-- After `m ≤ k` butterfly stages, every lane is bounded in magnitude by `2^m * B`. -/
theorem runButterflies_bound (m k : Nat) (hmk : m ≤ k) (x : Nat → Int) (B : Int)
    (hx : ∀ i, i < 2 ^ k → -B ≤ x i ∧ x i ≤ B) :
    ∀ i, i < 2 ^ k →
      -(((2 ^ m : Nat) : Int) * B) ≤ runButterflies m x i ∧
      runButterflies m x i ≤ ((2 ^ m : Nat) : Int) * B := by
  induction m with
  | zero =>
    intro i hi
    have h1 := hx i hi
    unfold runButterflies
    change -((1 : Int) * B) ≤ x i ∧ x i ≤ (1 : Int) * B
    rw [Int.one_mul]
    exact h1
  | succ m ih =>
    have hm_lt : m < k := Nat.lt_of_succ_le hmk
    have hm_le : m ≤ k := Nat.le_of_lt hm_lt
    have hprev := ih hm_le
    have hstep := butterflyStage_bound m k hm_lt (runButterflies m x) (((2 ^ m : Nat) : Int) * B) hprev
    intro i hi
    have hs := hstep i hi
    have hpow : ((2 ^ (m + 1) : Nat) : Int) * B = 2 * (((2 ^ m : Nat) : Int) * B) := by
      have h2 : ((2 ^ (m + 1) : Nat) : Int) = 2 * ((2 ^ m : Nat) : Int) := by
        rw [two_pow_succ_eq_add]; omega
      rw [h2, Int.mul_assoc]
    rw [hpow]
    exact hs

/-- **THEOREM (Exact Per-Stage 32-Bit No-Overflow Guarantee for ALL `N = 2^k`)**:
    If `0 ≤ B`, `2^k * B ≤ S32_MAX`, and `∀ i < 2^k, |x_i| ≤ B`, then EVERY intermediate value
    at EVERY butterfly stage `m ≤ k` lies strictly inside `[-2^31 + 1, 2^31 - 1] ⊂ [S32_MIN, S32_MAX]`. -/
theorem wht_stage_no_overflow (m k : Nat) (hmk : m ≤ k) (x : Nat → Int) (B : Int)
    (hB0 : 0 ≤ B)
    (hBk : ((2 ^ k : Nat) : Int) * B ≤ S32_MAX)
    (hx : ∀ i, i < 2 ^ k → -B ≤ x i ∧ x i ≤ B) :
    ∀ i, i < 2 ^ k → inS32 (runButterflies m x i) := by
  have hb := runButterflies_bound m k hmk x B hx
  have hpow_le : (2 ^ m : Nat) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hmk
  have hpow_le_int : ((2 ^ m : Nat) : Int) ≤ ((2 ^ k : Nat) : Int) := by omega
  have hmul_le : ((2 ^ m : Nat) : Int) * B ≤ ((2 ^ k : Nat) : Int) * B :=
    Int.mul_le_mul_of_nonneg_right hpow_le_int hB0
  intro i hi
  have hbi := hb i hi
  unfold inS32 S32_MIN S32_MAX at *
  exact ⟨by omega, by omega⟩

end HoloEmitLift
