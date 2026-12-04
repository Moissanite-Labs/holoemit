/-
  HoloEmitLift/WarpPTX.lean

  Tier-2 `HoloIR` Lift: Volta+/Hopper/Blackwell-Safe Warp-Synchronous `ctaThreads k`
  (`32` for 1-warp `H_2..H_32`, `64` for 2-warp `U_64 = H_64`) CTA PTX Semantics:
  - Explicit `membermask` validation on `shfl.sync.bfly.b32` (rejects partial-warp
    `0xffffffff` UB and unpredicated sub-warp masks on full warps),
  - Operationally active `bar.sync 0` flushing `(smemPending -> smemVisible, smemDirty)`
    plus direct `tidReg`-indexed `st.shared.u32` and formal necessity witness
    `barSync0_necessary_for_U64`,
  - Guarded `%tid.x < N` global load/store kernel wrapper (`runWHTKernel`) with OOB
    `memFault` tracking and necessity proof `unguarded_H4_H8_H16_memFault`,
  - Operand-disjointness invariant (`compileWHT_PTX_scratch_disjoint`) certifying
    `%r6` shared-memory address scratch safety across all `k ≤ 6`,
  - End-to-end soundness `compileWHT_to_PTX_end_to_end_sound`, involution, and
    exhaustive single-pass / two-pass INT8 & INT16 overflow clearance.

  Pure-Init Lean 4.36.0: zero Mathlib, zero `Std`, zero `Classical.choice`, zero `sorry`.
-/

import HoloEmitLift.Tier1IR
import HoloEmitLift.WHTAlgebra

namespace HoloEmitLift

/-- Fixed zero-spill physical register allocation for Tier-2 WHT butterfly kernels (`6` regs, `0` spills). -/
def regVal  : PReg := ⟨0, by decide⟩  -- `%r0`: active lane value
def regPart : PReg := ⟨1, by decide⟩  -- `%r1`: butterfly partner value
def regSum  : PReg := ⟨2, by decide⟩  -- `%r2`: `partner + val`
def regDiff : PReg := ⟨3, by decide⟩  -- `%r3`: `partner - val`
def regBit  : PReg := ⟨4, by decide⟩  -- `%r4`: `tid & mask`
def regTid  : PReg := ⟨5, by decide⟩  -- `%r5`: `%tid.x`

/-- Reserved Tier-2 shared-memory address scratch register (`%r6`). -/
def regSmemScratch : PReg := ⟨6, by decide⟩

/-- Required CTA thread count (`.reqntid`): `32` (1 full warp) for `k ≤ 5`, `64` (2 full warps) for `k = 6`. -/
def ctaThreads (k : Nat) : Nat :=
  if k ≤ 5 then 32 else 64

/-- Symbolic NVIDIA PTX 8.5/8.7 warp-synchronous + CTA shared-memory instruction set. -/
inductive WarpPTXInsn where
  | movTidX         (dst : PReg)
  | shflSyncBflyB32 (dst src : PReg) (laneMask membermask : UInt32)
  | stSharedTidU32  (src tidReg : PReg)
  | barSync0
  | ldSharedXorU32  (dst tidReg : PReg) (xorMask : UInt32)
  | addS32          (dst lhs rhs : PReg)
  | subS32          (dst lhs rhs : PReg)
  | andB32Imm       (dst src : PReg) (imm : UInt32)
  | setpEqU32Imm    (src : PReg) (imm : UInt32)
  | selpB32         (dst tVal fVal : PReg)
  deriving Repr, DecidableEq

/-- Predicate checking that a `WarpPTXInsn` only touches `%r0..%r5` (disjoint from `%r6` smem scratch). -/
def warpInsnScratchDisjoint : WarpPTXInsn → Bool
  | .movTidX d                 => decide (d.val < 6)
  | .shflSyncBflyB32 d s _ _   => decide (d.val < 6) && decide (s.val < 6)
  | .stSharedTidU32 s tidR     => decide (s.val < 6) && decide (tidR.val < 6)
  | .barSync0                  => true
  | .ldSharedXorU32 d tidR _   => decide (d.val < 6) && decide (tidR.val < 6)
  | .addS32 d l r              => decide (d.val < 6) && decide (l.val < 6) && decide (r.val < 6)
  | .subS32 d l r              => decide (d.val < 6) && decide (l.val < 6) && decide (r.val < 6)
  | .andB32Imm d s _           => decide (d.val < 6) && decide (s.val < 6)
  | .setpEqU32Imm s _          => decide (s.val < 6)
  | .selpB32 d t f             => decide (d.val < 6) && decide (t.val < 6) && decide (f.val < 6)

/-- Exact Volta+ (`sm_70+`, `sm_90`, `sm_120`) `shfl.sync` active-lane `membermask` contract
    for uniform (unpredicated) warp execution across a CTA of `ctaN` threads:
    1. Every executing thread `t < ctaN` must have its lane bit `t % 32` set in `membermask`.
    2. Every lane bit set in `membermask` in every active warp `w` must correspond to an
       existing non-exited thread `w * 32 + lane < ctaN`. -/
def shflMembermaskValid (ctaN : Nat) (membermask : UInt32) : Bool :=
  decide (0 < ctaN) &&
  (List.range ctaN).all (fun t =>
    u32Eq ((membermask >>> (t % 32).toUInt32) &&& 1) 1) &&
  (List.range ((ctaN + 31) / 32)).all (fun w =>
    (List.range 32).all (fun lane =>
      if u32Eq ((membermask >>> lane.toUInt32) &&& 1) 1 then
        decide (w * 32 + lane < ctaN)
      else true))

/-- CTA-level synchronous PTX machine state for `ctaN` hardware threads (`32` for 1-warp, `64` for 2-warp),
    with operationally active `bar.sync 0` (`smemPending` flushed to `smemVisible` only on `.barSync0`),
    Volta+ `syncFault` tracking, and OOB `memFault` tracking. -/
structure CTAState (ctaN : Nat) where
  lanes       : Fin ctaN → PTXState
  smemPending : Fin ctaN → UInt32
  smemVisible : Fin ctaN → UInt32
  smemDirty   : Bool
  syncFault   : Bool
  memFault    : Bool

/-- Exact hardware warp-bounded butterfly partner index:
    within each 32-lane warp (`w = tid / 32`, `lane = tid % 32`), `shfl.sync.bfly.b32`
    reads from `w * 32 + (lane ^^^ (laneMask % 32))`. -/
def shflBflyPartner (tid mask : Nat) : Nat :=
  32 * (tid / 32) + ((tid % 32) ^^^ (mask % 32))

/-- Direct `tidReg`-indexed shared memory scatter for `st.shared.u32 [smem + 4 * tidReg], src`.
    Writes directly to index `(lanes t).regs tidReg`, flagging `memFault` if out of `[0, ctaN)`. -/
def applySharedStoresAux {ctaN : Nat} (src tidReg : PReg) (lanes : Fin ctaN → PTXState) :
    Nat → (Fin ctaN → UInt32) → Bool → (Fin ctaN → UInt32) × Bool
  | 0, mem, fault => (mem, fault)
  | t + 1, mem, fault =>
    let (mem', fault') := applySharedStoresAux src tidReg lanes t mem fault
    if ht : t < ctaN then
      let addr := ((lanes ⟨t, ht⟩).regs tidReg).toNat
      if addr < ctaN then
        (fun j => if j.val = addr then (lanes ⟨t, ht⟩).regs src else mem' j, fault')
      else
        (mem', true)
    else
      (mem', fault')

/-- Check whether any thread's `ld.shared.u32` address `tidReg ^^^ xorMask` is out of `[0, ctaN)`. -/
def checkLdSharedOob {ctaN : Nat} (tidReg : PReg) (xorMask : UInt32)
    (lanes : Fin ctaN → PTXState) : Nat → Bool
  | 0 => false
  | t + 1 =>
    checkLdSharedOob tidReg xorMask lanes t ||
    if ht : t < ctaN then
      decide (ctaN ≤ ((lanes ⟨t, ht⟩).regs tidReg).toNat ^^^ xorMask.toNat)
    else false

/-- Execute one `WarpPTXInsn` lockstep across all `ctaN` hardware threads in `CTAState ctaN`. -/
def execWarpPTXInsn {ctaN : Nat} (insn : WarpPTXInsn) (st : CTAState ctaN) : CTAState ctaN :=
  match insn with
  | .movTidX dst =>
    { st with
      lanes := fun i =>
        { (st.lanes i) with regs := writeReg (st.lanes i).regs dst i.val.toUInt32 } }
  | .shflSyncBflyB32 dst src laneMask membermask =>
    let maskOk := shflMembermaskValid ctaN membermask
    { st with
      syncFault := st.syncFault || !maskOk
      lanes := fun i =>
        let pIdx := shflBflyPartner i.val laneMask.toNat
        let v := if h : pIdx < ctaN then (st.lanes ⟨pIdx, h⟩).regs src else 0
        { (st.lanes i) with regs := writeReg (st.lanes i).regs dst v } }
  | .stSharedTidU32 src tidReg =>
    let (newPending, stFault) := applySharedStoresAux src tidReg st.lanes ctaN st.smemPending false
    { st with
      smemPending := newPending
      smemDirty   := true
      memFault    := st.memFault || stFault }
  | .barSync0 =>
    { st with
      smemVisible := st.smemPending
      smemDirty   := false }
  | .ldSharedXorU32 dst tidReg xorMask =>
    let oob := checkLdSharedOob tidReg xorMask st.lanes ctaN
    { st with
      syncFault := st.syncFault || st.smemDirty
      memFault  := st.memFault || oob
      lanes := fun i =>
        let pIdx := ((st.lanes i).regs tidReg).toNat ^^^ xorMask.toNat
        let v := if h : pIdx < ctaN then st.smemVisible ⟨pIdx, h⟩ else 0
        { (st.lanes i) with regs := writeReg (st.lanes i).regs dst v } }
  | .addS32 dst l r =>
    { st with
      lanes := fun i =>
        let ls := st.lanes i
        { ls with regs := writeReg ls.regs dst (HoloEmitLift.addS32 (ls.regs l) (ls.regs r)) } }
  | .subS32 dst l r =>
    { st with
      lanes := fun i =>
        let ls := st.lanes i
        { ls with regs := writeReg ls.regs dst (HoloEmitLift.subS32 (ls.regs l) (ls.regs r)) } }
  | .andB32Imm dst s imm =>
    { st with
      lanes := fun i =>
        let ls := st.lanes i
        { ls with regs := writeReg ls.regs dst (ls.regs s &&& imm) } }
  | .setpEqU32Imm s imm =>
    { st with
      lanes := fun i =>
        let ls := st.lanes i
        { ls with p0 := u32Eq (ls.regs s) imm } }
  | .selpB32 dst t f =>
    { st with
      lanes := fun i =>
        let ls := st.lanes i
        { ls with regs := writeReg ls.regs dst (if ls.p0 then ls.regs t else ls.regs f) } }

def execWarpPTX {ctaN : Nat} : List WarpPTXInsn → CTAState ctaN → CTAState ctaN
  | [], st => st
  | i :: is, st => execWarpPTX is (execWarpPTXInsn i st)

/-- Compile a single Walsh-Hadamard butterfly stage `s` to real NVIDIA PTX instructions:
    - Stages `0..4` (`mask = 1, 2, 4, 8, 16`): pure intra-warp `shfl.sync.bfly.b32` with
      full-warp `membermask = 0xffffffff` (`6` insns, `0` smem).
    - Stage `5` (`mask = 32`, for 2-warp `U_64 = H_64`): cross-warp `.shared` + `bar.sync 0` (`8` insns). -/
def whtStagePTX (s : Nat) : List WarpPTXInsn :=
  let maskU32 : UInt32 := (2 ^ s).toUInt32
  let exchange : List WarpPTXInsn :=
    if s < 5 then
      [.shflSyncBflyB32 regPart regVal maskU32 0xffffffff]
    else
      [.stSharedTidU32 regVal regTid, .barSync0, .ldSharedXorU32 regPart regTid maskU32]
  exchange ++ [
    .addS32       regSum  regPart regVal,
    .subS32       regDiff regPart regVal,
    .andB32Imm    regBit  regTid  maskU32,
    .setpEqU32Imm regBit  0,
    .selpB32      regVal  regSum  regDiff
  ]

def compileWHTStages : Nat → List WarpPTXInsn
  | 0 => []
  | m + 1 => compileWHTStages m ++ whtStagePTX m

/-- Full Tier-2 WHT-to-PTX compiler for `H_{2^k}` (`k = 1..6` -> `H_2, H_4, H_8, H_16, H_32, U_64 = H_64`). -/
def compileWHT_PTX (k : Nat) : List WarpPTXInsn :=
  .movTidX regTid :: compileWHTStages k

/-- Initial full-warp CTA state loading input vector `x : Nat → Int` into lanes `0..2^k - 1`
    and `0` into inactive padding lanes `2^k..ctaThreads k - 1` (modeling `mov.u32 %r0, 0; @%p1 ld.global.u32`). -/
def initWHTState (k : Nat) (x : Nat → Int) : CTAState (ctaThreads k) where
  lanes := fun i =>
    let v := if i.val < 2 ^ k then ofS32 (x i.val) else 0
    { regs := writeReg (fun _ => 0) regVal v, p0 := false }
  smemPending := fun _ => 0
  smemVisible := fun _ => 0
  smemDirty   := false
  syncFault   := false
  memFault    := false

/-- Extract the exact signed integer lane vector from `%r0` of a `CTAState (ctaThreads k)`. -/
def readLaneInt {k : Nat} (st : CTAState (ctaThreads k)) (i : Nat) : Int :=
  if i < 2 ^ k then
    if h2 : i < ctaThreads k then toS32 ((st.lanes ⟨i, h2⟩).regs regVal) else 0
  else 0

/-- Execute compiled `H_{2^k}` PTX kernel from initial exact integer input `x`. -/
def runWHTPTX (k : Nat) (x : Nat → Int) : CTAState (ctaThreads k) :=
  execWarpPTX (compileWHT_PTX k) (initWHTState k x)

/-- Execute compiled `H_{2^k}` PTX kernel twice (two-pass involution composition). -/
def runWHTPTX2 (k : Nat) (x : Nat → Int) : CTAState (ctaThreads k) :=
  runWHTPTX k (readLaneInt (runWHTPTX k x))

/-- End-to-end Tier-2 WHT kernel execution result including guarded prologue/epilogue global memory buffers. -/
structure WHTKernelResult (k : Nat) where
  cta       : CTAState (ctaThreads k)
  outBuf    : Fin (2 ^ k) → UInt32
  syncFault : Bool
  memFault  : Bool

/-- Execute full emitted Tier-2 WHT kernel prologue (`mov %tid.x`, zero-init `%r0`, `%p1 = (%r5 < 2^k)`,
    `[@%p1] ld.global.u32`), butterfly stages `compileWHTStages k`, and epilogue (`[@%p1] st.global.u32`)
    against exact length-`2^k` input/output global buffers. -/
def execWHTKernel (k : Nat) (x : Nat → Int) (guarded : Bool) : WHTKernelResult k :=
  let ctaN := ctaThreads k
  let n := 2 ^ k
  let loadOob := !guarded && decide (n < ctaN)
  let st0 : CTAState ctaN := {
    lanes := fun i =>
      let r0 := if i.val < n then ofS32 (x i.val) else 0
      let regs1 := writeReg (fun _ => 0) regTid i.val.toUInt32
      let regs2 := writeReg regs1 regVal r0
      { regs := regs2, p0 := false }
    smemPending := fun _ => 0
    smemVisible := fun _ => 0
    smemDirty   := false
    syncFault   := false
    memFault    := loadOob
  }
  let stF := execWarpPTX (compileWHTStages k) st0
  let storeOob := !guarded && decide (n < ctaN)
  { cta       := stF
    outBuf    := fun i =>
      if hi : i.val < ctaN then (stF.lanes ⟨i.val, hi⟩).regs regVal else 0
    syncFault := stF.syncFault
    memFault  := stF.memFault || storeOob }

/-- Defective stage-5 variant with `.barSync0` removed (used to prove barrier operational necessity). -/
def whtStagePTX_noBar (s : Nat) : List WarpPTXInsn :=
  let maskU32 : UInt32 := (2 ^ s).toUInt32
  [.stSharedTidU32 regVal regTid, .ldSharedXorU32 regPart regTid maskU32,
   .addS32 regSum regPart regVal, .subS32 regDiff regPart regVal,
   .andB32Imm regBit regTid maskU32, .setpEqU32Imm regBit 0, .selpB32 regVal regSum regDiff]

/-! ### Volta+ `membermask`, Warp-Boundary Locality, Barrier Necessity & Scratch Safety Theorems -/

/-- Partial-warp launches (`N = 4, 8, 16`) with `membermask = 0xffffffff` violate Volta+ `shfl.sync` rules! -/
theorem shflMembermask_partialWarp_invalid :
    shflMembermaskValid 4 0xffffffff = false ∧
    shflMembermaskValid 8 0xffffffff = false ∧
    shflMembermaskValid 16 0xffffffff = false := by
  decide

/-- Unpredicated full-warp launches (`32` threads) with sub-warp masks (`0xf/0xff/0xffff`) also violate Volta+! -/
theorem shflMembermask_submask_fullWarp_invalid :
    shflMembermaskValid 32 0xf = false ∧
    shflMembermaskValid 32 0xff = false ∧
    shflMembermaskValid 32 0xffff = false := by
  decide

/-- Full-warp launches (`32` for 1-warp, `64` for 2-warp) with uniform `0xffffffff` satisfy Volta+ `shfl.sync`! -/
theorem shflMembermask_fullWarp_valid :
    shflMembermaskValid 32 0xffffffff = true ∧
    shflMembermaskValid 64 0xffffffff = true := by
  decide

/-- For any `k : Nat`, `ctaThreads k` (`32` or `64`) satisfies `shflMembermaskValid (ctaThreads k) 0xffffffff = true`. -/
theorem shflMembermaskValid_ctaThreads (k : Nat) :
    shflMembermaskValid (ctaThreads k) 0xffffffff = true := by
  unfold ctaThreads
  if hk : k ≤ 5 then
    simp only [hk, ↓reduceIte]; decide
  else
    simp only [hk, ↓reduceIte]; decide

/-- Removing the `%tid.x < N` global load/store guard on `H_4`, `H_8`, or `H_16` (`.reqntid 32, 1, 1`)
    triggers an immediate out-of-bounds global memory fault (`memFault = true`)! -/
theorem unguarded_H4_H8_H16_memFault (x : Nat → Int) :
    (execWHTKernel 2 x false).memFault = true ∧
    (execWHTKernel 3 x false).memFault = true ∧
    (execWHTKernel 4 x false).memFault = true := by
  have hAux : ∀ k, 2 ^ k < ctaThreads k → (execWHTKernel k x false).memFault = true := by
    intro k hlt
    dsimp only [execWHTKernel]
    simp [hlt]
  exact ⟨hAux 2 (by decide), hAux 3 (by decide), hAux 4 (by decide)⟩

/-- Operand-disjointness invariant: every instruction in `compileWHT_PTX k` (`k ≤ 6`) uses only `%r0..%r5`,
    formally certifying that `%r6` shared-memory scratch in `EmitPTX.lean` never clobbers live state. -/
theorem compileWHT_PTX_scratch_disjoint (k : Nat) (hk : k ≤ 6) :
    (compileWHT_PTX k).all warpInsnScratchDisjoint = true := by
  match k, hk with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | 5, _ => decide
  | 6, _ => decide

/-- For any thread `tid < 64` and intra-warp mask `mask < 32`, NVIDIA `shfl.sync.bfly.b32`
    partner indexing stays strictly inside the same 32-lane warp AND equals global `tid ^^^ mask`. -/
theorem intraWarp_shfl_eq_xor (tid mask : Nat) (htid : tid < 64) (hmask : mask < 32) :
    shflBflyPartner tid mask = tid ^^^ mask ∧ shflBflyPartner tid mask / 32 = tid / 32 := by
  unfold shflBflyPartner
  have hmod : mask % 32 = mask := Nat.mod_eq_of_lt hmask
  rw [hmod]
  have hlt32 : (tid % 32) ^^^ mask < 2 ^ 5 :=
    Nat.xor_lt_two_pow (Nat.mod_lt tid (by decide)) hmask
  have hdiv_eq : (32 * (tid / 32) + ((tid % 32) ^^^ mask)) / 32 = tid / 32 := by
    rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlt32, Nat.add_zero]
  refine ⟨?_, hdiv_eq⟩
  if hlo : tid < 32 then
    have hd0 : tid / 32 = 0 := Nat.div_eq_of_lt hlo
    have hm0 : tid % 32 = tid := Nat.mod_eq_of_lt hlo
    rw [hd0, hm0]
    simp
  else
    let r := tid - 32
    have hr : r < 32 := by omega
    have htid_eq : tid = 32 + r := by omega
    have hd1 : tid / 32 = 1 := by
      rw [htid_eq, Nat.add_div_left r (by decide), Nat.div_eq_of_lt hr]
    have hm1 : tid % 32 = r := by
      rw [htid_eq, Nat.add_mod_left, Nat.mod_eq_of_lt hr]
    rw [hd1, hm1]
    have h32 : (32 : Nat) = 2 ^ 5 := rfl
    have h32_add : 32 * 1 + (r ^^^ mask) = 2 ^ 5 + (r ^^^ mask) := by omega
    rw [h32_add, htid_eq]
    have hlow1 := low_xor_two_pow 5 r hr
    have hr_mask : r ^^^ mask < 2 ^ 5 := Nat.xor_lt_two_pow hr hmask
    have hlow2 := low_xor_two_pow 5 (r ^^^ mask) hr_mask
    rw [← hlow2, h32, ← hlow1]
    rw [Nat.xor_assoc, Nat.xor_comm mask (2 ^ 5), ← Nat.xor_assoc]

/-- Hardware impossibility witness: `shfl.sync.bfly.b32` with `mask = 32` wraps `32 % 32 = 0`
    and CANNOT exchange data across the 32-lane warp boundary (`shflBflyPartner tid 32 = tid ≠ tid ^^^ 32`)!
    This formally proves why `U_64 = H_64` requires the cross-warp `.shared` + `bar.sync 0` stage. -/
theorem shfl_cannot_cross_warp (tid : Nat) :
    shflBflyPartner tid 32 = tid ∧ shflBflyPartner tid 32 ≠ tid ^^^ 32 := by
  unfold shflBflyPartner
  have h32m : 32 % 32 = 0 := rfl
  rw [h32m, Nat.xor_zero]
  have heq : 32 * (tid / 32) + tid % 32 = tid := Nat.div_add_mod tid 32
  refine ⟨heq, ?_⟩
  rw [heq]
  intro hcontra
  have hxor : tid ^^^ 32 ≠ tid := by
    intro h2
    have h3 : (tid ^^^ 32) ^^^ tid = tid ^^^ tid := congrArg (fun z => z ^^^ tid) h2
    rw [Nat.xor_comm tid 32, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h3
    omega
  exact hxor hcontra.symm

/-! ### Stage-Level & Whole-Program WHT PTX Soundness Proofs -/

private theorem execWarpPTX_append {ctaN : Nat} (xs ys : List WarpPTXInsn) (st : CTAState ctaN) :
    execWarpPTX (xs ++ ys) st = execWarpPTX ys (execWarpPTX xs st) := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => exact ih (execWarpPTXInsn x st)

private theorem toUInt32_toNat_small (n : Nat) (hn : n < 4294967296) :
    n.toUInt32.toNat = n := by
  change n % 4294967296 = n
  exact Nat.mod_eq_of_lt hn

private theorem pow2_le_ctaThreads (k : Nat) (hk : k ≤ 6) : 2 ^ k ≤ ctaThreads k := by
  unfold ctaThreads
  if h5 : k ≤ 5 then
    simp only [h5, ↓reduceIte]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) h5
  else
    have hk6 : k = 6 := by omega
    subst hk6
    decide

private theorem ctaThreads_le_64 (k : Nat) : ctaThreads k ≤ 64 := by
  unfold ctaThreads
  if h5 : k ≤ 5 then
    simp only [h5, ↓reduceIte]; decide
  else
    simp only [h5, ↓reduceIte]; decide

private theorem pow2_lt_u32 (s : Nat) (hs : s < 6) : 2 ^ s < 4294967296 := by
  have h : 2 ^ s ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem applySharedStoresAux_tid {ctaN : Nat} (src tidReg : PReg)
    (lanes : Fin ctaN → PTXState) (hcta : ctaN < 4294967296)
    (htid : ∀ i : Fin ctaN, (lanes i).regs tidReg = i.val.toUInt32)
    (mem : Fin ctaN → UInt32) :
    ∀ m, m ≤ ctaN →
      (applySharedStoresAux src tidReg lanes m mem false).2 = false ∧
      (∀ j : Fin ctaN, j.val < m →
        (applySharedStoresAux src tidReg lanes m mem false).1 j = (lanes j).regs src) := by
  intro m hm
  induction m with
  | zero =>
    exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    have hm_lt : m < ctaN := Nat.lt_of_succ_le hm
    rcases ih (Nat.le_of_lt hm_lt) with ⟨hf, hmem⟩
    dsimp only [applySharedStoresAux]
    have haddr : ((lanes ⟨m, hm_lt⟩).regs tidReg).toNat = m := by
      rw [htid ⟨m, hm_lt⟩, toUInt32_toNat_small m (by omega)]
    simp only [hm_lt, ↓reduceDIte, haddr, ↓reduceIte]
    refine ⟨hf, fun j hj => ?_⟩
    if hjm : j.val = m then
      have hjeq : j = ⟨m, hm_lt⟩ := Fin.ext hjm
      simp only [hjeq, ↓reduceIte]
    else
      simp only [hjm, ↓reduceIte]
      exact hmem j (by omega)

private theorem checkLdSharedOob_false {ctaN : Nat} (tidReg : PReg) (xorMask : UInt32)
    (lanes : Fin ctaN → PTXState) (hcta : ctaN < 4294967296)
    (htid : ∀ i : Fin ctaN, (lanes i).regs tidReg = i.val.toUInt32)
    (hclosed : ∀ t, t < ctaN → t ^^^ xorMask.toNat < ctaN) :
    ∀ m, m ≤ ctaN → checkLdSharedOob tidReg xorMask lanes m = false := by
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm_lt : m < ctaN := Nat.lt_of_succ_le hm
    dsimp only [checkLdSharedOob]
    rw [ih (Nat.le_of_lt hm_lt)]
    have haddr : ((lanes ⟨m, hm_lt⟩).regs tidReg).toNat = m := by
      rw [htid ⟨m, hm_lt⟩, toUInt32_toNat_small m (by omega)]
    have hlt : m ^^^ xorMask.toNat < ctaN := hclosed m hm_lt
    have hnot : ¬ (ctaN ≤ m ^^^ xorMask.toNat) := by omega
    simp only [hm_lt, ↓reduceDIte, haddr, hnot, decide_false, Bool.false_or]

/-- **Operational Barrier Necessity Theorem (`barSync0_necessary_for_U64`)**:
    Removing `.barSync0` from stage 5 of `U_64` causes BOTH a `syncFault = true` hardware
    barrier race AND an incorrect mathematical result (`32 ≠ 64` at lane `0` for `x ≡ 1`)! -/
theorem barSync0_necessary_for_U64 :
    let stNoBar :=
      execWarpPTX (.movTidX regTid :: compileWHTStages 5 ++ whtStagePTX_noBar 5)
        (initWHTState 6 (fun _ => 1))
    stNoBar.syncFault = true ∧
    toS32 ((stNoBar.lanes ⟨0, by decide⟩).regs regVal) = 32 ∧
    whtMatVec 6 (fun _ => 1) 0 = 64 := by
  decide

/-- Single butterfly stage PTX soundness:
    For ANY `k ≤ 6`, stage `s < k`, and any lane vector `v : Nat → Int` whose values lie in `inS32`
    before stage `s`, executing `whtStagePTX s` on full-warp `CTAState (ctaThreads k)` computes exact
    `butterflyStage s v` in `%r0` across all `2^k` active lanes while preserving `%r5 = tid`,
    `syncFault = false`, and `memFault = false`! -/
theorem whtStagePTX_sound (k s : Nat) (hk : k ≤ 6) (hsk : s < k)
    (v : Nat → Int) (st : CTAState (ctaThreads k))
    (hval : ∀ i : Fin (ctaThreads k), i.val < 2 ^ k → (st.lanes i).regs regVal = ofS32 (v i.val))
    (htid : ∀ i : Fin (ctaThreads k), (st.lanes i).regs regTid = i.val.toUInt32)
    (hsync : st.syncFault = false)
    (hmem : st.memFault = false)
    (hvin : ∀ i, i < 2 ^ k → inS32 (v i)) :
    (∀ i : Fin (ctaThreads k), i.val < 2 ^ k →
      ((execWarpPTX (whtStagePTX s) st).lanes i).regs regVal = ofS32 (butterflyStage s v i.val)) ∧
    (∀ i : Fin (ctaThreads k),
      ((execWarpPTX (whtStagePTX s) st).lanes i).regs regTid = i.val.toUInt32) ∧
    (execWarpPTX (whtStagePTX s) st).syncFault = false ∧
    (execWarpPTX (whtStagePTX s) st).memFault = false := by
  have h2k_le_cta : 2 ^ k ≤ ctaThreads k := pow2_le_ctaThreads k hk
  have hcta_le64 : ctaThreads k ≤ 64 := ctaThreads_le_64 k
  have hs_lt6 : s < 6 := by omega
  have hpow_lt_k : 2 ^ s < 2 ^ k := by
    have hle : 2 ^ (s + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hsk
    have h2 := two_pow_succ_eq_add s
    have hp := Nat.two_pow_pos s
    omega
  have hmask_toNat : (2 ^ s).toUInt32.toNat = 2 ^ s := toUInt32_toNat_small (2 ^ s) (pow2_lt_u32 s hs_lt6)
  have hstep_exchange :
      let ex := if s < 5 then [.shflSyncBflyB32 regPart regVal (2 ^ s).toUInt32 0xffffffff]
                else [.stSharedTidU32 regVal regTid, .barSync0, .ldSharedXorU32 regPart regTid (2 ^ s).toUInt32]
      let st1 := execWarpPTX ex st
      (∀ i : Fin (ctaThreads k), i.val < 2 ^ k → (st1.lanes i).regs regVal = ofS32 (v i.val)) ∧
      (∀ i : Fin (ctaThreads k), i.val < 2 ^ k → (st1.lanes i).regs regPart = ofS32 (v (i.val ^^^ 2 ^ s))) ∧
      (∀ i : Fin (ctaThreads k), (st1.lanes i).regs regTid = i.val.toUInt32) ∧
      st1.syncFault = false ∧
      st1.memFault = false := by
    if hs5 : s < 5 then
      simp only [hs5, ↓reduceIte, execWarpPTX, execWarpPTXInsn]
      have hmaskOk : shflMembermaskValid (ctaThreads k) 0xffffffff = true := shflMembermaskValid_ctaThreads k
      refine ⟨?_, ?_, ?_, ?_, hmem⟩
      · intro i hi
        dsimp only [writeReg]
        have hne : regVal ≠ regPart := by decide
        simp only [hne, ↓reduceIte, hval i hi]
      · intro i hi
        dsimp only [writeReg]
        simp only [↓reduceIte]
        have hmask32 : 2 ^ s < 32 := by
          have h1 : 2 ^ s ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hi64 : i.val < 64 := Nat.lt_of_lt_of_le i.isLt hcta_le64
        have hshfl := (intraWarp_shfl_eq_xor i.val (2 ^ s) hi64 hmask32).1
        have hpx_k : i.val ^^^ 2 ^ s < 2 ^ k := Nat.xor_lt_two_pow hi hpow_lt_k
        have hpx_cta : i.val ^^^ 2 ^ s < ctaThreads k := Nat.lt_of_lt_of_le hpx_k h2k_le_cta
        simp only [hmask_toNat, hshfl, hpx_cta, ↓reduceDIte, hval ⟨i.val ^^^ 2 ^ s, hpx_cta⟩ hpx_k]
      · intro i
        dsimp only [writeReg]
        have hne : regTid ≠ regPart := by decide
        simp only [hne, ↓reduceIte, htid i]
      · simp only [hsync, hmaskOk, Bool.not_true, Bool.false_or]
    else
      have hs_eq5 : s = 5 := by omega
      have hk_eq6 : k = 6 := by omega
      have hcta_eq_2k : ctaThreads k = 2 ^ k := by
        subst hk_eq6; decide
      have hcta_lt_u32 : ctaThreads k < 4294967296 := by omega
      have hstore := applySharedStoresAux_tid regVal regTid st.lanes hcta_lt_u32 htid st.smemPending (ctaThreads k) (Nat.le_refl _)
      have hoob : checkLdSharedOob regTid (2 ^ s).toUInt32 st.lanes (ctaThreads k) = false :=
        checkLdSharedOob_false regTid (2 ^ s).toUInt32 st.lanes hcta_lt_u32 htid
          (fun t ht => by rw [hcta_eq_2k] at ht ⊢; rw [hmask_toNat]; exact Nat.xor_lt_two_pow ht hpow_lt_k)
          (ctaThreads k) (Nat.le_refl _)
      simp only [hs5, ↓reduceIte, execWarpPTX, execWarpPTXInsn]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        dsimp only [writeReg]
        have hne : regVal ≠ regPart := by decide
        simp only [hne, ↓reduceIte, hval i hi]
      · intro i hi
        dsimp only [writeReg]
        simp only [↓reduceIte]
        have hi_toNat : ((st.lanes i).regs regTid).toNat = i.val := by
          rw [htid i, toUInt32_toNat_small i.val (by omega)]
        have hpx_k : i.val ^^^ 2 ^ s < 2 ^ k := Nat.xor_lt_two_pow hi hpow_lt_k
        have hpx_cta : i.val ^^^ 2 ^ s < ctaThreads k := Nat.lt_of_lt_of_le hpx_k h2k_le_cta
        simp only [hi_toNat, hmask_toNat, hpx_cta, ↓reduceDIte]
        rw [hstore.2 ⟨i.val ^^^ 2 ^ s, hpx_cta⟩ hpx_cta]
        exact hval ⟨i.val ^^^ 2 ^ s, hpx_cta⟩ hpx_k
      · intro i
        dsimp only [writeReg]
        have hne : regTid ≠ regPart := by decide
        simp only [hne, ↓reduceIte, htid i]
      · simp only [hsync, Bool.false_or]
      · simp only [hmem, hstore.1, hoob, Bool.false_or]
  dsimp only [whtStagePTX]
  rw [execWarpPTX_append]
  rcases hstep_exchange with ⟨h1_val, h1_part, h1_tid, h1_sync, h1_mem⟩
  generalize execWarpPTX
    (if s < 5 then [.shflSyncBflyB32 regPart regVal (2 ^ s).toUInt32 0xffffffff]
     else [.stSharedTidU32 regVal regTid, .barSync0, .ldSharedXorU32 regPart regTid (2 ^ s).toUInt32]) st = st1
    at h1_val h1_part h1_tid h1_sync h1_mem ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    dsimp only [execWarpPTX, execWarpPTXInsn, writeReg]
    have h02 : regVal ≠ regSum := by decide
    have h12 : regPart ≠ regSum := by decide
    have h23 : regSum ≠ regDiff := by decide
    have h24 : regSum ≠ regBit := by decide
    have h34 : regDiff ≠ regBit := by decide
    have h52 : regTid ≠ regSum := by decide
    have h53 : regTid ≠ regDiff := by decide
    simp only [h02, h12, h23, h24, h34, h52, h53, ↓reduceIte]
    rw [h1_val i hi, h1_part i hi, h1_tid i]
    have hi_lt_u32 : i.val < 4294967296 := by omega
    have hpx : i.val ^^^ 2 ^ s < 2 ^ k := Nat.xor_lt_two_pow hi hpow_lt_k
    have hself_s32 : toS32 (ofS32 (v i.val)) = v i.val := toS32_ofS32_exact _ (hvin i.val hi)
    have hpart_s32 : toS32 (ofS32 (v (i.val ^^^ 2 ^ s))) = v (i.val ^^^ 2 ^ s) :=
      toS32_ofS32_exact _ (hvin (i.val ^^^ 2 ^ s) hpx)
    have hbit_eq : u32Eq (i.val.toUInt32 &&& (2 ^ s).toUInt32) 0 = decide ((i.val &&& 2 ^ s) = 0) := by
      unfold u32Eq
      have hto : (i.val.toUInt32 &&& (2 ^ s).toUInt32).toNat = i.val &&& 2 ^ s := by
        change (i.val.toUInt32.toNat &&& (2 ^ s).toUInt32.toNat) = i.val &&& 2 ^ s
        rw [toUInt32_toNat_small i.val hi_lt_u32, hmask_toNat]
      rw [hto]
      change Nat.beq (i.val &&& 2 ^ s) 0 = decide ((i.val &&& 2 ^ s) = 0)
      if hz : (i.val &&& 2 ^ s) = 0 then
        rw [hz]; rfl
      else
        simp only [hz, decide_false]
        cases hb : Nat.beq (i.val &&& 2 ^ s) 0 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hb) hz
    rw [hbit_eq]
    unfold butterflyStage HoloEmitLift.addS32 HoloEmitLift.subS32
    dsimp only
    rw [hself_s32, hpart_s32]
    if hz : (i.val &&& 2 ^ s) = 0 then
      simp only [hz, decide_true, ↓reduceIte]
      rw [Int.add_comm]
    else
      simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
  · intro i
    dsimp only [execWarpPTX, execWarpPTXInsn, writeReg]
    have h50 : regTid ≠ regVal := by decide
    have h52 : regTid ≠ regSum := by decide
    have h53 : regTid ≠ regDiff := by decide
    have h54 : regTid ≠ regBit := by decide
    simp only [h50, h52, h53, h54, ↓reduceIte, h1_tid i]
  · exact h1_sync
  · exact h1_mem

/-- Multi-stage induction: executing `compileWHTStages m` computes exact `runButterflies m x`
    in `%r0` across all `2^k` active threads of `CTAState (ctaThreads k)` with zero overflow,
    zero `syncFault`, and zero `memFault`. -/
theorem compileWHTStages_sound (m k : Nat) (hk : k ≤ 6) (hmk : m ≤ k)
    (x : Nat → Int) (B : Int) (hB0 : 0 ≤ B)
    (hBk : ((2 ^ k : Nat) : Int) * B ≤ S32_MAX)
    (hx : ∀ i, i < 2 ^ k → -B ≤ x i ∧ x i ≤ B) :
    let st0 := execWarpPTXInsn (.movTidX regTid) (initWHTState k x)
    let stM := execWarpPTX (compileWHTStages m) st0
    (∀ i : Fin (ctaThreads k), i.val < 2 ^ k → (stM.lanes i).regs regVal = ofS32 (runButterflies m x i.val)) ∧
    (∀ i : Fin (ctaThreads k), (stM.lanes i).regs regTid = i.val.toUInt32) ∧
    stM.syncFault = false ∧
    stM.memFault = false := by
  induction m with
  | zero =>
    dsimp only [compileWHTStages, execWarpPTX, execWarpPTXInsn, initWHTState, runButterflies, writeReg]
    refine ⟨?_, ?_, rfl, rfl⟩
    · intro i hi
      have h05 : regVal ≠ regTid := by decide
      simp only [h05, hi, ↓reduceIte]
    · intro i
      simp only [↓reduceIte]
  | succ m ih =>
    have hm_lt : m < k := Nat.lt_of_succ_le hmk
    have hm_le : m ≤ k := Nat.le_of_lt hm_lt
    rcases ih hm_le with ⟨hval_m, htid_m, hsync_m, hmem_m⟩
    have hvin_m : ∀ i, i < 2 ^ k → inS32 (runButterflies m x i) :=
      wht_stage_no_overflow m k hm_le x B hB0 hBk hx
    dsimp only [compileWHTStages]
    rw [execWarpPTX_append]
    exact whtStagePTX_sound k m hk hm_lt (runButterflies m x) _ hval_m htid_m hsync_m hmem_m hvin_m

/-- **CROWN JEWEL THEOREM (`compileWHT_to_PTX_end_to_end_sound`)**:
    For ANY `k ≤ 6` (`H_2, H_4, H_8, H_16, H_32`, and 2-warp tiled `U_64 = H_64`),
    ANY exact integer vector `x : Nat → Int`, and ANY magnitude bound `B ≥ 0` with `2^k · B ≤ 2^31 - 1`,
    compiling and executing the real Volta+/Hopper/Blackwell PTX butterfly kernel `compileWHT_PTX k`
    on `ctaThreads k` (`32`/`64`) full-warp threads preserves:
    1. **Exact Walsh-Hadamard matrix-vector product** (`toS32 (%r0[i]) = (H_{2^k} x)_i`),
    2. **Exact 32-bit no-overflow bound** (`|toS32 (%r0[i])| ≤ 2^k · B < 2^31`),
    3. **Exact Parseval energy conservation** (`||y||^2 = 2^k · ||x||^2`),
    4. **Zero hardware sync/barrier faults** (`syncFault = false`, Volta+ `membermask` + `bar.sync 0` verified),
    5. **Zero out-of-bounds memory faults** (`memFault = false`). -/
theorem compileWHT_to_PTX_end_to_end_sound (k : Nat) (hk : k ≤ 6)
    (x : Nat → Int) (B : Int) (hB0 : 0 ≤ B)
    (hBk : ((2 ^ k : Nat) : Int) * B ≤ S32_MAX)
    (hx : ∀ i, i < 2 ^ k → -B ≤ x i ∧ x i ≤ B) :
    (∀ i : Fin (ctaThreads k), i.val < 2 ^ k → toS32 (((runWHTPTX k x).lanes i).regs regVal) = whtMatVec k x i.val) ∧
    (∀ i : Fin (ctaThreads k), i.val < 2 ^ k →
      -(((2 ^ k : Nat) : Int) * B) ≤ toS32 (((runWHTPTX k x).lanes i).regs regVal) ∧
      toS32 (((runWHTPTX k x).lanes i).regs regVal) ≤ ((2 ^ k : Nat) : Int) * B ∧
      inS32 (toS32 (((runWHTPTX k x).lanes i).regs regVal))) ∧
    normSq (2 ^ k) (readLaneInt (runWHTPTX k x)) = ((2 ^ k : Nat) : Int) * normSq (2 ^ k) x ∧
    (runWHTPTX k x).syncFault = false ∧
    (runWHTPTX k x).memFault = false := by
  dsimp only [runWHTPTX, compileWHT_PTX, execWarpPTX]
  rcases compileWHTStages_sound k k hk (Nat.le_refl k) x B hB0 hBk hx with ⟨hvalF, _, hsyncF, hmemF⟩
  have h2k_le_cta : 2 ^ k ≤ ctaThreads k := pow2_le_ctaThreads k hk
  have hnoovF : ∀ i, i < 2 ^ k → inS32 (runButterflies k x i) :=
    wht_stage_no_overflow k k (Nat.le_refl k) x B hB0 hBk hx
  have hboundF : ∀ i, i < 2 ^ k →
      -(((2 ^ k : Nat) : Int) * B) ≤ runButterflies k x i ∧
      runButterflies k x i ≤ ((2 ^ k : Nat) : Int) * B :=
    runButterflies_bound k k (Nat.le_refl k) x B hx
  have hmat : ∀ i : Fin (ctaThreads k), i.val < 2 ^ k →
      toS32 (((execWarpPTX (compileWHTStages k) (execWarpPTXInsn (.movTidX regTid) (initWHTState k x))).lanes i).regs regVal) =
      whtMatVec k x i.val := by
    intro i hi
    rw [hvalF i hi, toS32_ofS32_exact _ (hnoovF i.val hi), runButterflies_eq_whtMatVec k x i.val hi]
  refine ⟨hmat, ?_, ?_, hsyncF, hmemF⟩
  · intro i hi
    rw [hvalF i hi, toS32_ofS32_exact _ (hnoovF i.val hi)]
    rcases hboundF i.val hi with ⟨hlo, hhi⟩
    exact ⟨hlo, hhi, hnoovF i.val hi⟩
  · have hcongr : normSq (2 ^ k) (readLaneInt (execWarpPTX (compileWHTStages k)
        (execWarpPTXInsn (.movTidX regTid) (initWHTState k x)))) =
        normSq (2 ^ k) (whtMatVec k x) := by
      unfold normSq
      apply sumRange_congr
      intro i hi
      have hicta : i < ctaThreads k := Nat.lt_of_lt_of_le hi h2k_le_cta
      unfold readLaneInt
      simp only [hi, hicta, ↓reduceIte, ↓reduceDIte]
      rw [hmat ⟨i, hicta⟩ hi]
    rw [hcongr]
    exact wht_parseval k x

/-- **Guarded Full-Kernel Prologue/Epilogue Wrapper Soundness (`execWHTKernel_guarded_sound`)**:
    Formalizes the complete emitted `.visible .entry` PTX wrapper (`mov %tid.x`, zero-init `%r0`,
    `setp.lt.u32 %p1, %r5, 2^k`, `@%p1 ld.global.u32`, `compileWHTStages k`, `@%p1 st.global.u32`),
    proving exact `outBuf` equality, zero `syncFault`, and zero `memFault` across all `k ≤ 6`! -/
theorem execWHTKernel_guarded_sound (k : Nat) (hk : k ≤ 6)
    (x : Nat → Int) (B : Int) (hB0 : 0 ≤ B)
    (hBk : ((2 ^ k : Nat) : Int) * B ≤ S32_MAX)
    (hx : ∀ i, i < 2 ^ k → -B ≤ x i ∧ x i ≤ B) :
    let res := execWHTKernel k x true
    (∀ i : Fin (2 ^ k), toS32 (res.outBuf i) = whtMatVec k x i.val) ∧
    res.syncFault = false ∧
    res.memFault = false := by
  have h2k_le_cta : 2 ^ k ≤ ctaThreads k := pow2_le_ctaThreads k hk
  have hst_eq :
      ({ lanes := fun i : Fin (ctaThreads k) =>
           let r0 := if i.val < 2 ^ k then ofS32 (x i.val) else 0
           let regs1 := writeReg (fun _ => 0) regTid i.val.toUInt32
           let regs2 := writeReg regs1 regVal r0
           { regs := regs2, p0 := false }
         smemPending := fun _ => 0
         smemVisible := fun _ => 0
         smemDirty   := false
         syncFault   := false
         memFault    := !true && decide (2 ^ k < ctaThreads k) } : CTAState (ctaThreads k)) =
      execWarpPTXInsn (.movTidX regTid) (initWHTState k x) := by
    dsimp only [execWarpPTXInsn, initWHTState]
    congr 1
    funext i
    congr 1
    funext r
    dsimp only [writeReg]
    if hr0 : r = regVal then
      have hne : regVal ≠ regTid := by decide
      simp only [hr0, hne, ↓reduceIte]
    else if hr5 : r = regTid then
      have hne : regTid ≠ regVal := by decide
      simp only [hr5, hne, ↓reduceIte]
    else
      simp only [hr0, hr5, ↓reduceIte]
  rcases compileWHT_to_PTX_end_to_end_sound k hk x B hB0 hBk hx with ⟨hmat, _, _, hsync, hmem⟩
  dsimp only [execWHTKernel]
  rw [hst_eq]
  refine ⟨?_, hsync, ?_⟩
  · intro i
    have hicta : i.val < ctaThreads k := Nat.lt_of_lt_of_le i.isLt h2k_le_cta
    simp only [hicta, ↓reduceDIte]
    exact hmat ⟨i.val, hicta⟩ i.isLt
  · simp only [Bool.not_true, Bool.false_and, Bool.or_false]
    exact hmem

/-- **Two-Pass PTX Involution Theorem (`compileWHT_to_PTX_involution_sound`)**:
    Running the compiled PTX kernel `compileWHT_PTX k` twice in sequence (under `4^k · B ≤ S32_MAX`,
    which holds for ALL INT8 and INT16 inputs on `H_2..U_64`) recovers `2^k · x_i` bit-for-bit! -/
theorem compileWHT_to_PTX_involution_sound (k : Nat) (hk : k ≤ 6)
    (x : Nat → Int) (B : Int) (hB0 : 0 ≤ B)
    (hB2k : ((2 ^ k : Nat) : Int) * (((2 ^ k : Nat) : Int) * B) ≤ S32_MAX)
    (hx : ∀ i, i < 2 ^ k → -B ≤ x i ∧ x i ≤ B) :
    ∀ i : Fin (ctaThreads k), i.val < 2 ^ k →
      toS32 (((runWHTPTX2 k x).lanes i).regs regVal) = ((2 ^ k : Nat) : Int) * x i.val := by
  have h2k_le_cta : 2 ^ k ≤ ctaThreads k := pow2_le_ctaThreads k hk
  have h1_le : (1 : Int) ≤ ((2 ^ k : Nat) : Int) := by
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hBk : ((2 ^ k : Nat) : Int) * B ≤ S32_MAX := by
    have hmul : (1 : Int) * (((2 ^ k : Nat) : Int) * B) ≤ ((2 ^ k : Nat) : Int) * (((2 ^ k : Nat) : Int) * B) :=
      Int.mul_le_mul_of_nonneg_right h1_le (Int.mul_nonneg (by omega) hB0)
    omega
  rcases compileWHT_to_PTX_end_to_end_sound k hk x B hB0 hBk hx with ⟨hmat1, hbound1, _, _, _⟩
  have hB1_nn : 0 ≤ ((2 ^ k : Nat) : Int) * B := Int.mul_nonneg (by omega) hB0
  have hx1 : ∀ i, i < 2 ^ k → -(((2 ^ k : Nat) : Int) * B) ≤ readLaneInt (runWHTPTX k x) i ∧
      readLaneInt (runWHTPTX k x) i ≤ ((2 ^ k : Nat) : Int) * B := by
    intro i hi
    have hicta : i < ctaThreads k := Nat.lt_of_lt_of_le hi h2k_le_cta
    unfold readLaneInt
    simp only [hi, hicta, ↓reduceIte, ↓reduceDIte]
    rcases hbound1 ⟨i, hicta⟩ hi with ⟨hlo, hhi, _⟩
    exact ⟨hlo, hhi⟩
  rcases compileWHT_to_PTX_end_to_end_sound k hk (readLaneInt (runWHTPTX k x)) (((2 ^ k : Nat) : Int) * B) hB1_nn hB2k hx1
    with ⟨hmat2, _, _, _, _⟩
  intro i hi
  unfold runWHTPTX2
  rw [hmat2 i hi]
  have hcongr : whtMatVec k (readLaneInt (runWHTPTX k x)) i.val = whtMatVec k (whtMatVec k x) i.val := by
    apply whtMatVec_congr
    intro j hj
    have hjcta : j < ctaThreads k := Nat.lt_of_lt_of_le hj h2k_le_cta
    unfold readLaneInt
    simp only [hj, hjcta, ↓reduceIte, ↓reduceDIte]
    exact hmat1 ⟨j, hjcta⟩ hj
  rw [hcongr]
  exact wht_involution k x i.val hi

/-! ### Explicit Certified Specializations for `H_2`, `H_4`, `H_8`, `H_16`, `H_32`, `U_64 = H_64` & INT8/INT16 Cliffs -/

theorem compileWHT_H2_PTX_sound (x : Nat → Int) (B : Int) (hB0 : 0 ≤ B)
    (hB : 2 * B ≤ S32_MAX) (hx : ∀ i, i < 2 → -B ≤ x i ∧ x i ≤ B) :
    (∀ i : Fin 2, toS32 ((execWHTKernel 1 x true).outBuf i) = whtMatVec 1 x i.val) ∧
    (execWHTKernel 1 x true).syncFault = false ∧
    (execWHTKernel 1 x true).memFault = false ∧
    normSq 2 (readLaneInt (runWHTPTX 1 x)) = 2 * normSq 2 x := by
  rcases execWHTKernel_guarded_sound 1 (by decide) x B hB0 hB hx with ⟨ho, hs, hm⟩
  rcases compileWHT_to_PTX_end_to_end_sound 1 (by decide) x B hB0 hB hx with ⟨_, _, hp, _, _⟩
  exact ⟨ho, hs, hm, hp⟩

theorem compileWHT_H4_PTX_sound (x : Nat → Int) (B : Int) (hB0 : 0 ≤ B)
    (hB : 4 * B ≤ S32_MAX) (hx : ∀ i, i < 4 → -B ≤ x i ∧ x i ≤ B) :
    (∀ i : Fin 4, toS32 ((execWHTKernel 2 x true).outBuf i) = whtMatVec 2 x i.val) ∧
    (execWHTKernel 2 x true).syncFault = false ∧
    (execWHTKernel 2 x true).memFault = false ∧
    normSq 4 (readLaneInt (runWHTPTX 2 x)) = 4 * normSq 4 x := by
  rcases execWHTKernel_guarded_sound 2 (by decide) x B hB0 hB hx with ⟨ho, hs, hm⟩
  rcases compileWHT_to_PTX_end_to_end_sound 2 (by decide) x B hB0 hB hx with ⟨_, _, hp, _, _⟩
  exact ⟨ho, hs, hm, hp⟩

theorem compileWHT_H8_PTX_sound (x : Nat → Int) (B : Int) (hB0 : 0 ≤ B)
    (hB : 8 * B ≤ S32_MAX) (hx : ∀ i, i < 8 → -B ≤ x i ∧ x i ≤ B) :
    (∀ i : Fin 8, toS32 ((execWHTKernel 3 x true).outBuf i) = whtMatVec 3 x i.val) ∧
    (execWHTKernel 3 x true).syncFault = false ∧
    (execWHTKernel 3 x true).memFault = false ∧
    normSq 8 (readLaneInt (runWHTPTX 3 x)) = 8 * normSq 8 x := by
  rcases execWHTKernel_guarded_sound 3 (by decide) x B hB0 hB hx with ⟨ho, hs, hm⟩
  rcases compileWHT_to_PTX_end_to_end_sound 3 (by decide) x B hB0 hB hx with ⟨_, _, hp, _, _⟩
  exact ⟨ho, hs, hm, hp⟩

theorem compileWHT_H16_PTX_sound (x : Nat → Int) (B : Int) (hB0 : 0 ≤ B)
    (hB : 16 * B ≤ S32_MAX) (hx : ∀ i, i < 16 → -B ≤ x i ∧ x i ≤ B) :
    (∀ i : Fin 16, toS32 ((execWHTKernel 4 x true).outBuf i) = whtMatVec 4 x i.val) ∧
    (execWHTKernel 4 x true).syncFault = false ∧
    (execWHTKernel 4 x true).memFault = false ∧
    normSq 16 (readLaneInt (runWHTPTX 4 x)) = 16 * normSq 16 x := by
  rcases execWHTKernel_guarded_sound 4 (by decide) x B hB0 hB hx with ⟨ho, hs, hm⟩
  rcases compileWHT_to_PTX_end_to_end_sound 4 (by decide) x B hB0 hB hx with ⟨_, _, hp, _, _⟩
  exact ⟨ho, hs, hm, hp⟩

theorem compileWHT_H32_PTX_sound (x : Nat → Int) (B : Int) (hB0 : 0 ≤ B)
    (hB : 32 * B ≤ S32_MAX) (hx : ∀ i, i < 32 → -B ≤ x i ∧ x i ≤ B) :
    (∀ i : Fin 32, toS32 ((execWHTKernel 5 x true).outBuf i) = whtMatVec 5 x i.val) ∧
    (execWHTKernel 5 x true).syncFault = false ∧
    (execWHTKernel 5 x true).memFault = false ∧
    normSq 32 (readLaneInt (runWHTPTX 5 x)) = 32 * normSq 32 x := by
  rcases execWHTKernel_guarded_sound 5 (by decide) x B hB0 hB hx with ⟨ho, hs, hm⟩
  rcases compileWHT_to_PTX_end_to_end_sound 5 (by decide) x B hB0 hB hx with ⟨_, _, hp, _, _⟩
  exact ⟨ho, hs, hm, hp⟩

theorem compileWHT_U64_PTX_sound (x : Nat → Int) (B : Int) (hB0 : 0 ≤ B)
    (hB : 64 * B ≤ S32_MAX) (hx : ∀ i, i < 64 → -B ≤ x i ∧ x i ≤ B) :
    (∀ i : Fin 64, toS32 ((execWHTKernel 6 x true).outBuf i) = whtMatVec 6 x i.val) ∧
    (execWHTKernel 6 x true).syncFault = false ∧
    (execWHTKernel 6 x true).memFault = false ∧
    normSq 64 (readLaneInt (runWHTPTX 6 x)) = 64 * normSq 64 x := by
  rcases execWHTKernel_guarded_sound 6 (by decide) x B hB0 hB hx with ⟨ho, hs, hm⟩
  rcases compileWHT_to_PTX_end_to_end_sound 6 (by decide) x B hB0 hB hx with ⟨_, _, hp, _, _⟩
  exact ⟨ho, hs, hm, hp⟩

/-- Explicit `2 × 32` tiled decomposition of `U_64 = H_64 = H_2 ⊗ H_32` into two 32-lane warp transforms
    plus cross-warp sum/difference combine. -/
theorem u64_two_warp_decomposition (x : Nat → Int) (r : Nat) (hr : r < 32) :
    whtMatVec 6 x r = whtMatVec 5 x r + whtMatVec 5 (fun j => x (32 + j)) r ∧
    whtMatVec 6 x (32 + r) = whtMatVec 5 x r - whtMatVec 5 (fun j => x (32 + j)) r :=
  ⟨whtMatVec_succ_lo 5 x r hr, whtMatVec_succ_hi 5 x r hr⟩

/-- Real-world quantized activation/weight overflow clearance:
    ALL INT8 (`|x| ≤ 127`) and INT16 (`|x| ≤ 32767`) inputs clear BOTH single-pass AND two-pass
    involution 32-bit no-overflow bounds across ALL `5` kernels `H_4, H_8, H_16, H_32`, and `U_64 = H_64`! -/
theorem wht_int8_int16_overflow_free_bounds :
    -- Single-pass INT8 (`|x| ≤ 127`) across H_4, H_8, H_16, H_32, U_64
    4 * (127 : Int) ≤ S32_MAX ∧
    8 * (127 : Int) ≤ S32_MAX ∧
    16 * (127 : Int) ≤ S32_MAX ∧
    32 * (127 : Int) ≤ S32_MAX ∧
    64 * (127 : Int) ≤ S32_MAX ∧
    -- Two-pass INT8 involution across H_4, H_8, H_16, H_32, U_64
    4 * (4 * (127 : Int)) ≤ S32_MAX ∧
    8 * (8 * (127 : Int)) ≤ S32_MAX ∧
    16 * (16 * (127 : Int)) ≤ S32_MAX ∧
    32 * (32 * (127 : Int)) ≤ S32_MAX ∧
    64 * (64 * (127 : Int)) ≤ S32_MAX ∧
    -- Single-pass INT16 (`|x| ≤ 32767`) across H_4, H_8, H_16, H_32, U_64
    4 * (32767 : Int) ≤ S32_MAX ∧
    8 * (32767 : Int) ≤ S32_MAX ∧
    16 * (32767 : Int) ≤ S32_MAX ∧
    32 * (32767 : Int) ≤ S32_MAX ∧
    64 * (32767 : Int) ≤ S32_MAX ∧
    -- Two-pass INT16 involution across H_4, H_8, H_16, H_32, U_64
    4 * (4 * (32767 : Int)) ≤ S32_MAX ∧
    8 * (8 * (32767 : Int)) ≤ S32_MAX ∧
    16 * (16 * (32767 : Int)) ≤ S32_MAX ∧
    32 * (32 * (32767 : Int)) ≤ S32_MAX ∧
    64 * (64 * (32767 : Int)) ≤ S32_MAX := by
  decide

end HoloEmitLift
