/-
  HoloEmitLift/Int32Semantics.lean

  Tier-1 Foundation: Exact two's-complement 32-bit signed/unsigned PTX arithmetic
  semantics (`add.s32`, `sub.s32`, `mul.lo.s32`, `shr.s32`, `shl.b32`, `min.s32`,
  `max.s32`, `clamp`), wrapping modular equivalences, exact no-overflow preconditions,
  exact-cliff guarded quant scale-shift, and INT8 / BF16 quantization cliff &
  necessity witnesses (`W_max=64`, `BF16` scale-256, `INT8` dot cliffs).

  Pure-Init Lean 4.36.0: zero Mathlib, zero `Std`, zero `Classical.choice`, zero `sorry`.
-/

namespace HoloEmitLift

/-- Exact modulus `2^32` as `Nat`. -/
def MOD32_NAT : Nat := 4294967296

/-- Exact sign threshold `2^31` as `Nat`. -/
def SIGN32_NAT : Nat := 2147483648

/-- Exact modulus `2^32` as `Int`. -/
def MOD32 : Int := 4294967296

/-- Minimum signed 32-bit integer `-2^31`. -/
def S32_MIN : Int := -2147483648

/-- Maximum signed 32-bit integer `2^31 - 1`. -/
def S32_MAX : Int := 2147483647

/-- Exact representability predicate for signed 32-bit two's-complement integers. -/
def inS32 (z : Int) : Prop :=
  S32_MIN ≤ z ∧ z ≤ S32_MAX

/-- Constructive (`0`-choice) equality on `UInt8`. -/
def u8Eq (x y : UInt8) : Bool :=
  Nat.beq x.toNat y.toNat

/-- Constructive (`0`-choice) equality on `UInt32`. -/
def u32Eq (x y : UInt32) : Bool :=
  Nat.beq x.toNat y.toNat

/-- Constructive (`0`-choice) inequality on `UInt32`. -/
def u32Ne (x y : UInt32) : Bool :=
  !Nat.beq x.toNat y.toNat

/-- Exact signed two's-complement interpretation of a 32-bit `.b32` hardware register. -/
def toS32 (w : UInt32) : Int :=
  if w.toNat < SIGN32_NAT then
    (w.toNat : Int)
  else
    (w.toNat : Int) - MOD32

/-- Exact two's-complement 32-bit modular encoding (`z mod 2^32`) into a `.b32` register. -/
def ofS32 (z : Int) : UInt32 :=
  UInt32.ofNat (z % MOD32).toNat

/-- Constructive signed less-or-equal predicate on `.s32` hardware registers. -/
def s32Le (a b : UInt32) : Bool :=
  decide (toS32 a ≤ toS32 b)

/-- Constructive signed strict less-than predicate on `.s32` hardware registers. -/
def s32Lt (a b : UInt32) : Bool :=
  decide (toS32 a < toS32 b)

/-- Exact NVIDIA PTX 32-bit shift count semantics: shift counts `≥ 32` are clamped to `32`
    (`min sh.toNat 32`, matching PTX ISA `shl.b32`/`shr.u32`/`shr.s32`, NOT mod-32 masking). -/
def shiftAmt32 (sh : UInt32) : Nat :=
  if sh.toNat < 32 then sh.toNat else 32

/-- Exact wrapping PTX `add.s32` semantics on `.b32` registers. -/
def addS32 (a b : UInt32) : UInt32 :=
  ofS32 (toS32 a + toS32 b)

/-- Exact wrapping PTX `sub.s32` semantics on `.b32` registers. -/
def subS32 (a b : UInt32) : UInt32 :=
  ofS32 (toS32 a - toS32 b)

/-- Exact wrapping PTX `mul.lo.s32` semantics on `.b32` registers. -/
def mulLoS32 (a b : UInt32) : UInt32 :=
  ofS32 (toS32 a * toS32 b)

/-- Exact PTX `shr.s32` arithmetic right shift with clamp-to-32 shift count
    (exact floor/Euclidean division by `2^(min sh 32)`: yields `0` or `-1` sign-fill for `sh ≥ 32`). -/
def shrS32 (a sh : UInt32) : UInt32 :=
  ofS32 (Int.ediv (toS32 a) ((2 ^ shiftAmt32 sh : Nat) : Int))

/-- Exact PTX `shr.u32` logical right shift with clamp-to-32 shift count (`0` for `sh ≥ 32`). -/
def shrU32 (a sh : UInt32) : UInt32 :=
  if sh.toNat < 32 then a >>> sh else 0

/-- Exact PTX `shl.b32` shift-left with clamp-to-32 shift count (`0` for `sh ≥ 32`). -/
def shlB32 (a sh : UInt32) : UInt32 :=
  if sh.toNat < 32 then a <<< sh else 0

/-- Exact PTX `min.s32` semantics on `.b32` registers. -/
def minS32 (a b : UInt32) : UInt32 :=
  if s32Le a b then a else b

/-- Exact PTX `max.s32` semantics on `.b32` registers. -/
def maxS32 (a b : UInt32) : UInt32 :=
  if s32Le a b then b else a

/-- Exact PTX signed clamp `min.s32 (max.s32 x lo) hi`. -/
def clampS32 (x lo hi : UInt32) : UInt32 :=
  minS32 (maxS32 x lo) hi

/-- Exact mathematical integer clamp `min (max x lo) hi`. -/
def clampInt (x lo hi : Int) : Int :=
  if (if x ≤ lo then lo else x) ≤ hi then (if x ≤ lo then lo else x) else hi

/-- Exact mathematical affine quantization scale-shift-clamp reference specification
    matching PTX clamp-to-32 shift count (`min shiftBits 32`). -/
def quantScaleShiftInt (x mult bias : Int) (shiftBits : Nat) (lo hi : Int) : Int :=
  clampInt (Int.ediv (x * mult + bias) ((2 ^ (Nat.min shiftBits 32) : Nat) : Int)) lo hi

/-- Hardware 32-bit PTX affine quantization scale-shift-clamp composition. -/
def quantScaleShiftHW (x mult bias sh lo hi : UInt32) : UInt32 :=
  clampS32 (shrS32 (addS32 (mulLoS32 x mult) bias) sh) lo hi

/-! ### Core Two's-Complement Bit-Exactness Theorems -/

private theorem u32_toNat_lt (w : UInt32) : w.toNat < MOD32_NAT :=
  w.toBitVec.isLt

private theorem u32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem shiftAmt32_le_32 (sh : UInt32) : shiftAmt32 sh ≤ 32 := by
  unfold shiftAmt32
  if h : sh.toNat < 32 then
    simp only [h, ↓reduceIte]
    omega
  else
    simp only [h, ↓reduceIte]
    omega

theorem shiftAmt32_eq_min (sh : UInt32) : shiftAmt32 sh = Nat.min sh.toNat 32 := by
  change (if sh.toNat < 32 then sh.toNat else 32) = (if sh.toNat ≤ 32 then sh.toNat else 32)
  if h1 : sh.toNat < 32 then
    have h2 : sh.toNat ≤ 32 := by omega
    simp only [h1, h2, ↓reduceIte]
  else if h2 : sh.toNat ≤ 32 then
    simp only [h1, h2, ↓reduceIte]
    omega
  else
    simp only [h1, h2, ↓reduceIte]

theorem shiftAmt32_eq_self_of_lt (sh : UInt32) (h : sh.toNat < 32) : shiftAmt32 sh = sh.toNat := by
  unfold shiftAmt32
  simp only [h, ↓reduceIte]

theorem shiftAmt32_clamp_ge_32 (sh : UInt32) (h : 32 ≤ sh.toNat) : shiftAmt32 sh = 32 := by
  unfold shiftAmt32
  have hlt : ¬ sh.toNat < 32 := by omega
  simp only [hlt, ↓reduceIte]

theorem shlB32_clamp_ge_32 (a sh : UInt32) (h : 32 ≤ sh.toNat) : shlB32 a sh = 0 := by
  unfold shlB32
  have hlt : ¬ sh.toNat < 32 := by omega
  simp only [hlt, ↓reduceIte]

theorem shrU32_clamp_ge_32 (a sh : UInt32) (h : 32 ≤ sh.toNat) : shrU32 a sh = 0 := by
  unfold shrU32
  have hlt : ¬ sh.toNat < 32 := by omega
  simp only [hlt, ↓reduceIte]

theorem toS32_bounds (w : UInt32) : inS32 (toS32 w) := by
  have hlt := u32_toNat_lt w
  unfold inS32 toS32 S32_MIN S32_MAX SIGN32_NAT MOD32 MOD32_NAT at *
  if h : w.toNat < 2147483648 then
    simp only [h, ↓reduceIte]
    exact ⟨by omega, by omega⟩
  else
    simp only [h, ↓reduceIte]
    exact ⟨by omega, by omega⟩

theorem shrS32_clamp_ge_32 (a sh : UInt32) (h : 32 ≤ sh.toNat) :
    toS32 (shrS32 a sh) = if 0 ≤ toS32 a then 0 else -1 := by
  unfold shrS32
  rw [shiftAmt32_clamp_ge_32 sh h]
  have hb := toS32_bounds a
  unfold inS32 S32_MIN S32_MAX at hb
  have hpow : ((2 ^ 32 : Nat) : Int) = 4294967296 := rfl
  rw [hpow]
  have hpos : (0 : Int) < 4294967296 := by decide
  if hnn : 0 ≤ toS32 a then
    simp only [hnn, ↓reduceIte]
    have hlo : (0 : Int) ≤ Int.ediv (toS32 a) 4294967296 :=
      (Int.le_ediv_iff_mul_le hpos).2 (by omega)
    have hhi : Int.ediv (toS32 a) 4294967296 < 1 :=
      (Int.ediv_lt_iff_lt_mul hpos).2 (by omega)
    have hdiv : Int.ediv (toS32 a) 4294967296 = 0 := by omega
    rw [hdiv]
    decide
  else
    simp only [hnn, ↓reduceIte]
    have hlo : (-1 : Int) ≤ Int.ediv (toS32 a) 4294967296 :=
      (Int.le_ediv_iff_mul_le hpos).2 (by omega)
    have hhi : Int.ediv (toS32 a) 4294967296 < 0 :=
      (Int.ediv_lt_iff_lt_mul hpos).2 (by omega)
    have hdiv : Int.ediv (toS32 a) 4294967296 = -1 := by omega
    rw [hdiv]
    decide

theorem ofS32_toNat (z : Int) : (ofS32 z).toNat = (z % MOD32).toNat := by
  unfold ofS32 MOD32
  have hnn : 0 ≤ z % 4294967296 := Int.emod_nonneg z (by decide)
  have hlt : z % 4294967296 < 4294967296 := Int.emod_lt_of_pos z (by decide)
  have hnat : (z % 4294967296).toNat < 4294967296 := by omega
  change (z % 4294967296).toNat % 4294967296 = (z % 4294967296).toNat
  exact Nat.mod_eq_of_lt hnat

theorem ofS32_toS32 (w : UInt32) : ofS32 (toS32 w) = w := by
  apply u32_eq_of_toNat
  rw [ofS32_toNat]
  have hlt := u32_toNat_lt w
  unfold toS32 SIGN32_NAT MOD32 MOD32_NAT at *
  if h : w.toNat < 2147483648 then
    simp only [h, ↓reduceIte]
    omega
  else
    simp only [h, ↓reduceIte]
    omega

theorem toS32_ofS32_exact (z : Int) (h : inS32 z) : toS32 (ofS32 z) = z := by
  unfold inS32 S32_MIN S32_MAX at h
  unfold toS32 SIGN32_NAT MOD32
  rw [ofS32_toNat]
  unfold MOD32
  if hnn : 0 ≤ z then
    have hmod : z % 4294967296 = z := Int.emod_eq_of_lt hnn (by omega)
    rw [hmod]
    have hlt : z.toNat < 2147483648 := by omega
    simp only [hlt, ↓reduceIte]
    omega
  else
    have hmod : z % 4294967296 = z + 4294967296 := by
      have h1 : (z + 4294967296) % 4294967296 = z + 4294967296 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have h2 : (z + 4294967296) % 4294967296 = z % 4294967296 :=
        Int.add_emod_right z 4294967296
      omega
    rw [hmod]
    have hge : ¬ ((z + 4294967296).toNat < 2147483648) := by omega
    simp only [hge, ↓reduceIte]
    omega

theorem ofS32_emod (z : Int) : ofS32 (z % MOD32) = ofS32 z := by
  unfold ofS32
  rw [Int.emod_emod]

theorem toS32_mod_eq_toNat (w : UInt32) : (toS32 w) % MOD32 = (w.toNat : Int) := by
  have hlt := u32_toNat_lt w
  unfold toS32 SIGN32_NAT MOD32 MOD32_NAT at *
  if h : w.toNat < 2147483648 then
    simp only [h, ↓reduceIte]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  else
    simp only [h, ↓reduceIte]
    have hsub : ((w.toNat : Int) - 4294967296) % 4294967296 = (w.toNat : Int) % 4294967296 := by
      have h1 : (w.toNat : Int) - 4294967296 = (w.toNat : Int) + (-1) * 4294967296 := by omega
      rw [h1, Int.add_mul_emod_self_right]
    rw [hsub]
    exact Int.emod_eq_of_lt (by omega) (by omega)

theorem addS32_eq_u32_add (a b : UInt32) : addS32 a b = a + b := by
  apply u32_eq_of_toNat
  unfold addS32
  rw [ofS32_toNat]
  have ha := toS32_mod_eq_toNat a
  have hb := toS32_mod_eq_toNat b
  have hsum : (toS32 a + toS32 b) % MOD32 = ((a.toNat : Int) + (b.toNat : Int)) % MOD32 := by
    rw [Int.add_emod, ha, hb]
  rw [hsum]
  unfold MOD32
  change (((a.toNat + b.toNat : Nat) : Int) % 4294967296).toNat = (a.toNat + b.toNat) % 4294967296
  omega

theorem subS32_eq_u32_sub (a b : UInt32) : subS32 a b = a - b := by
  apply u32_eq_of_toNat
  unfold subS32
  rw [ofS32_toNat]
  have ha := toS32_mod_eq_toNat a
  have hb := toS32_mod_eq_toNat b
  have hdiff : (toS32 a - toS32 b) % MOD32 = ((a.toNat : Int) - (b.toNat : Int)) % MOD32 := by
    rw [Int.sub_emod, ha, hb]
  rw [hdiff]
  have hltA := u32_toNat_lt a
  have hltB := u32_toNat_lt b
  unfold MOD32 MOD32_NAT at *
  change (((a.toNat : Int) - (b.toNat : Int)) % 4294967296).toNat =
    (4294967296 - b.toNat + a.toNat) % 4294967296
  omega

theorem mulLoS32_eq_u32_mul (a b : UInt32) : mulLoS32 a b = a * b := by
  apply u32_eq_of_toNat
  unfold mulLoS32
  rw [ofS32_toNat]
  have ha := toS32_mod_eq_toNat a
  have hb := toS32_mod_eq_toNat b
  have hprod : (toS32 a * toS32 b) % MOD32 = ((a.toNat : Int) * (b.toNat : Int)) % MOD32 := by
    rw [Int.mul_emod, ha, hb]
  rw [hprod]
  unfold MOD32
  change (((a.toNat * b.toNat : Nat) : Int) % 4294967296).toNat = (a.toNat * b.toNat) % 4294967296
  omega

theorem shlB32_eq_ofS32_mul (a sh : UInt32) :
    shlB32 a sh = ofS32 (toS32 a * ((2 ^ shiftAmt32 sh : Nat) : Int)) := by
  apply u32_eq_of_toNat
  rw [ofS32_toNat]
  have ha := toS32_mod_eq_toNat a
  have hprod : (toS32 a * ((2 ^ shiftAmt32 sh : Nat) : Int)) % MOD32 =
      ((a.toNat : Int) * ((2 ^ shiftAmt32 sh : Nat) : Int)) % MOD32 := by
    have ha2 : (a.toNat : Int) % MOD32 = (a.toNat : Int) := by
      have hlt := u32_toNat_lt a
      unfold MOD32 MOD32_NAT at *
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [Int.mul_emod, ha, ← ha2, ← Int.mul_emod, ha2]
  rw [hprod]
  unfold shlB32 shiftAmt32 MOD32 at *
  if hk : sh.toNat < 32 then
    simp only [hk, ↓reduceIte]
    have hsh : (a <<< sh).toNat = (a.toNat * 2 ^ sh.toNat) % 4294967296 := by
      have hmod : sh.toNat % 32 = sh.toNat := Nat.mod_eq_of_lt hk
      rw [UInt32.toNat_shiftLeft, hmod, Nat.shiftLeft_eq]
    rw [hsh]
    change (a.toNat * 2 ^ sh.toNat) % 4294967296 =
      (((a.toNat * 2 ^ sh.toNat : Nat) : Int) % 4294967296).toNat
    omega
  else
    simp only [hk, ↓reduceIte]
    have hpow : ((2 ^ 32 : Nat) : Int) = 4294967296 := rfl
    rw [hpow]
    have hz : ((a.toNat : Int) * 4294967296) % 4294967296 = 0 := Int.mul_emod_left _ _
    rw [hz]
    rfl

/-! ### Exact No-Overflow Homomorphism Theorems -/

theorem toS32_addS32_exact (a b : UInt32) (h : inS32 (toS32 a + toS32 b)) :
    toS32 (addS32 a b) = toS32 a + toS32 b :=
  toS32_ofS32_exact (toS32 a + toS32 b) h

theorem toS32_subS32_exact (a b : UInt32) (h : inS32 (toS32 a - toS32 b)) :
    toS32 (subS32 a b) = toS32 a - toS32 b :=
  toS32_ofS32_exact (toS32 a - toS32 b) h

theorem toS32_mulLoS32_exact (a b : UInt32) (h : inS32 (toS32 a * toS32 b)) :
    toS32 (mulLoS32 a b) = toS32 a * toS32 b :=
  toS32_ofS32_exact (toS32 a * toS32 b) h

private theorem ediv_inS32 (z : Int) (d : Nat) (hz : inS32 z) (hd : 1 ≤ d) :
    inS32 (Int.ediv z (d : Int)) := by
  unfold inS32 S32_MIN S32_MAX at *
  have hd_pos : (0 : Int) < (d : Int) := by omega
  have h1 : (1 : Int) ≤ (d : Int) := by omega
  have h2 : (0 : Int) ≤ 2147483648 := by decide
  have h3 : (2147483648 : Int) * 1 ≤ (2147483648 : Int) * (d : Int) :=
    Int.mul_le_mul_of_nonneg_left h1 h2
  have hlo : -2147483648 ≤ Int.ediv z (d : Int) := by
    have hmul : (-2147483648 : Int) * (d : Int) ≤ z := by omega
    exact (Int.le_ediv_iff_mul_le hd_pos).2 hmul
  have hhi : Int.ediv z (d : Int) ≤ 2147483647 := by
    have hmul : z < (2147483648 : Int) * (d : Int) := by omega
    have hlt : Int.ediv z (d : Int) < 2147483648 :=
      (Int.ediv_lt_iff_lt_mul hd_pos).2 hmul
    omega
  exact ⟨hlo, hhi⟩

/-- Arithmetic right shift `shr.s32` NEVER overflows for ANY 32-bit word and shift amount! -/
theorem toS32_shrS32_exact (a sh : UInt32) :
    toS32 (shrS32 a sh) = Int.ediv (toS32 a) ((2 ^ shiftAmt32 sh : Nat) : Int) := by
  unfold shrS32
  have hpow : 1 ≤ 2 ^ shiftAmt32 sh := Nat.one_le_two_pow
  exact toS32_ofS32_exact _ (ediv_inS32 (toS32 a) (2 ^ shiftAmt32 sh) (toS32_bounds a) hpow)

theorem toS32_shlB32_exact (a sh : UInt32) (hsh : sh.toNat < 32)
    (h : inS32 (toS32 a * ((2 ^ sh.toNat : Nat) : Int))) :
    toS32 (shlB32 a sh) = toS32 a * ((2 ^ sh.toNat : Nat) : Int) := by
  rw [shlB32_eq_ofS32_mul, shiftAmt32_eq_self_of_lt sh hsh]
  exact toS32_ofS32_exact _ h

theorem toS32_minS32_exact (a b : UInt32) :
    toS32 (minS32 a b) = if toS32 a ≤ toS32 b then toS32 a else toS32 b := by
  unfold minS32 s32Le
  if h : toS32 a ≤ toS32 b then
    simp [h]
  else
    simp [h]

theorem toS32_maxS32_exact (a b : UInt32) :
    toS32 (maxS32 a b) = if toS32 a ≤ toS32 b then toS32 b else toS32 a := by
  unfold maxS32 s32Le
  if h : toS32 a ≤ toS32 b then
    simp [h]
  else
    simp [h]

theorem toS32_clampS32_exact (x lo hi : UInt32) :
    toS32 (clampS32 x lo hi) = clampInt (toS32 x) (toS32 lo) (toS32 hi) := by
  unfold clampS32 clampInt
  rw [toS32_minS32_exact, toS32_maxS32_exact]

theorem clampInt_bounds (x lo hi : Int) (hle : lo ≤ hi) :
    lo ≤ clampInt x lo hi ∧ clampInt x lo hi ≤ hi := by
  if h1 : x ≤ lo then
    have heq : clampInt x lo hi = lo := by
      unfold clampInt
      simp [h1, hle]
    rw [heq]
    exact ⟨Int.le_refl lo, hle⟩
  else
    if h2 : x ≤ hi then
      have heq : clampInt x lo hi = x := by
        unfold clampInt
        simp [h1, h2]
      rw [heq]
      exact ⟨by omega, h2⟩
    else
      have heq : clampInt x lo hi = hi := by
        unfold clampInt
        simp [h1, h2]
      rw [heq]
      exact ⟨hle, Int.le_refl hi⟩

theorem toS32_clampS32_bounds (x lo hi : UInt32) (hle : toS32 lo ≤ toS32 hi) :
    toS32 lo ≤ toS32 (clampS32 x lo hi) ∧ toS32 (clampS32 x lo hi) ≤ toS32 hi := by
  rw [toS32_clampS32_exact]
  exact clampInt_bounds (toS32 x) (toS32 lo) (toS32 hi) hle

/-- **Exact-Cliff Guarded Quant Scale-Shift Theorem**:
    Whenever `x * mult` and `x * mult + bias` lie within `[-2^31, 2^31 - 1]`,
    the 32-bit PTX sequence `mul.lo.s32 -> add.s32 -> shr.s32 -> max.s32 -> min.s32`
    computes the exact mathematical clamped affine quantization with zero wraparound error. -/
theorem quantScaleShiftHW_exact (x mult bias sh lo hi : UInt32)
    (hmul : inS32 (toS32 x * toS32 mult))
    (hadd : inS32 (toS32 x * toS32 mult + toS32 bias)) :
    toS32 (quantScaleShiftHW x mult bias sh lo hi) =
      quantScaleShiftInt (toS32 x) (toS32 mult) (toS32 bias) sh.toNat (toS32 lo) (toS32 hi) := by
  unfold quantScaleShiftHW quantScaleShiftInt
  rw [toS32_clampS32_exact, toS32_shrS32_exact, shiftAmt32_eq_min]
  have h1 : toS32 (mulLoS32 x mult) = toS32 x * toS32 mult := toS32_mulLoS32_exact x mult hmul
  have h2 : toS32 (addS32 (mulLoS32 x mult) bias) = toS32 x * toS32 mult + toS32 bias := by
    rw [toS32_addS32_exact]
    · rw [h1]
    · rw [h1]; exact hadd
  rw [h2]

/-! ### INT8 / BF16 Quantization Cliffs & Wraparound Necessity Witnesses -/

/-- Exact wraparound necessity witness: `S32_MAX + 1` wraps to `S32_MIN` in 32-bit PTX `add.s32`!
    Proves the `inS32` exact-cliff precondition is strictly necessary. -/
theorem s32_add_overflow_wrap_witness :
    toS32 (addS32 (ofS32 S32_MAX) (ofS32 1)) = S32_MIN := by
  decide

/-- Unlike BF16 scale-256 (`(256 + 1) + 1 = 256`), exact Int32 `add.s32` preserves `256 + 1 + 1 = 258`. -/
theorem bf16_scale256_cliff_exact_in_s32 :
    toS32 (addS32 (addS32 (ofS32 256) (ofS32 1)) (ofS32 1)) = 258 := by
  decide

/-- Sharp `INT8` symmetric dot-product accumulation cliff: any dot product of `K ≤ 133144` INT8 pairs
    (`|a_i| ≤ 127`, `|w_i| ≤ 127`) fits strictly inside signed 32-bit PTX (`133144 * 16129 = 2147479576 ≤ 2^31 - 1`). -/
theorem int8_dot_acc_s32_safe (K : Nat) (hK : K ≤ 133144) :
    inS32 ((K : Int) * (127 * 127)) ∧ inS32 (-((K : Int) * (127 * 127))) := by
  unfold inS32 S32_MIN S32_MAX
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Sharp failure witness at `K = 133145`: `133145 * 127^2 = 2147495705 > S32_MAX`, proving `K = 133144` is exact. -/
theorem int8_dot_acc_s32_cliff_133145 :
    ¬ inS32 ((133145 : Int) * (127 * 127)) := by
  intro h
  unfold inS32 S32_MAX at h
  omega

/-- `W_max = 64` INT8 block scale-shift cliff: for any `|x| ≤ 64 * 127 = 8128`,
    `|mult| ≤ 32768`, and `|bias| ≤ 32768`, both `x * mult` and `x * mult + bias`
    lie strictly inside signed 32-bit PTX (`|x * mult + bias| ≤ 266,371,072 < 2^31`). -/
theorem wmax64_quant_scale_shift_no_overflow (x mult bias : Int)
    (hx : -8128 ≤ x ∧ x ≤ 8128)
    (hm : -32768 ≤ mult ∧ mult ≤ 32768)
    (hb : -32768 ≤ bias ∧ bias ≤ 32768) :
    inS32 (x * mult) ∧ inS32 (x * mult + bias) := by
  have habs_x : x.natAbs ≤ 8128 := by omega
  have habs_m : mult.natAbs ≤ 32768 := by omega
  have hprod_abs : (x * mult).natAbs ≤ 8128 * 32768 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul habs_x habs_m
  unfold inS32 S32_MIN S32_MAX
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- `INT8` `WHT_8` peak `156` overflows INT8 (`> 127`) yet fits trivially inside signed 32-bit PTX. -/
theorem int8_wht8_peak_156_s32_safe :
    156 > (127 : Int) ∧ inS32 156 ∧ inS32 (-156) := by
  unfold inS32 S32_MIN S32_MAX
  exact ⟨by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

end HoloEmitLift
