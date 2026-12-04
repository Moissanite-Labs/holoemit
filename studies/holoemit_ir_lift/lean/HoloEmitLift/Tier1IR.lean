/-
  HoloEmitLift/Tier1IR.lean

  Tier-1 `HoloIR` Lift: Backward-compatible extension of `Moissanite-Labs/holoemit`
  (`e0e843e3a118`) adding exact signed/unsigned 32-bit integer arithmetic
  (`add.s32`, `sub.s32`, `mul.lo.s32`, `shr.s32`, `min.s32`, `max.s32`, `setp.lt.s32`)
  alongside all 12 original bitwise/predicated instructions (19 total scalar ops),
  with zero-spill register allocation (`checkValidAlloc`), real PTX lowering,
  and end-to-end soundness `compileTier1ToPTX_end_to_end_sound`.

  Pure-Init Lean 4.36.0: zero Mathlib, zero `Std`, zero `Classical.choice`, zero `sorry`.
-/

import HoloEmitLift.Int32Semantics

namespace HoloEmitLift

/-- Unbounded virtual SSA register index (`v0, v1, ...`). -/
abbrev VReg := Nat

/-- Bounded 32-register hardware bank (`%r0..%r31`). `%r31` is reserved PTX scratch. -/
abbrev PReg := Fin 32

/-- Dedicated PTX scratch register `%r31` reserved for masked variable shifts. -/
def ptxScratchReg : PReg := ⟨31, by decide⟩

/-- All-ones or all-zeros 32-bit mask from a `Bool`. -/
def mintermMask (bit : Bool) : UInt32 :=
  if bit then 0xFFFFFFFF else 0

/-- Exact 32-bit parallel 8-minterm Boolean LUT evaluation (`lop3.b32`). -/
def evalLop3 (imm8 : UInt8) (a b c : UInt32) : UInt32 :=
  let na := ~~~a
  let nb := ~~~b
  let nc := ~~~c
  (mintermMask (u8Eq ((imm8 >>> 0) &&& 1) 1) &&& na &&& nb &&& nc) |||
  (mintermMask (u8Eq ((imm8 >>> 1) &&& 1) 1) &&& na &&& nb &&& c)  |||
  (mintermMask (u8Eq ((imm8 >>> 2) &&& 1) 1) &&& na &&& b  &&& nc) |||
  (mintermMask (u8Eq ((imm8 >>> 3) &&& 1) 1) &&& na &&& b  &&& c)  |||
  (mintermMask (u8Eq ((imm8 >>> 4) &&& 1) 1) &&& a  &&& nb &&& nc) |||
  (mintermMask (u8Eq ((imm8 >>> 5) &&& 1) 1) &&& a  &&& nb &&& c)  |||
  (mintermMask (u8Eq ((imm8 >>> 6) &&& 1) 1) &&& a  &&& b  &&& nc) |||
  (mintermMask (u8Eq ((imm8 >>> 7) &&& 1) 1) &&& a  &&& b  &&& c)

/-- Count set bits among the lowest `k` bit positions of `x`. -/
def countBitsAux (x : UInt32) : Nat → Nat
  | 0 => 0
  | k + 1 => countBitsAux x k + (if u32Eq ((x >>> k.toUInt32) &&& 1) 1 then 1 else 0)

/-- Exact 32-bit population count (`popc.b32`). -/
def popc32 (x : UInt32) : UInt32 :=
  (countBitsAux x 32).toUInt32

/-- Extended Tier-1 `HoloIR` instruction set (`12` original bitwise ops + `7` Tier-1 `.s32` arith ops). -/
inductive Insn (Reg : Type) where
  -- Original 12 `Moissanite-Labs/holoemit` instructions
  | constU32  (dst : Reg) (imm : UInt32)
  | mov       (dst src : Reg)
  | and32     (dst lhs rhs : Reg)
  | or32      (dst lhs rhs : Reg)
  | xor32     (dst lhs rhs : Reg)
  | shlImm    (dst src : Reg) (sh : UInt32)
  | shrImm    (dst src : Reg) (sh : UInt32)
  | shlReg    (dst lhs rhs : Reg)
  | lop3      (imm8 : UInt8) (dst a b c : Reg)
  | popc      (dst src : Reg)
  | cmpEq     (dst lhs rhs : Reg)
  | selp      (dst cond tVal fVal : Reg)
  -- Tier-1 exact signed 32-bit arithmetic & quant scale-shift instructions
  | addS32    (dst lhs rhs : Reg)
  | subS32    (dst lhs rhs : Reg)
  | mulLoS32  (dst lhs rhs : Reg)
  | shrS32Imm (dst src : Reg) (sh : UInt32)
  | minS32    (dst lhs rhs : Reg)
  | maxS32    (dst lhs rhs : Reg)
  | cmpLtS32  (dst lhs rhs : Reg)
  deriving Repr, DecidableEq

/-- Straight-line predicated Tier-1 `HoloProg`. -/
structure HoloProg (Reg : Type) where
  params : List Reg
  body   : List (Insn Reg)
  retReg : Reg
  deriving Repr, DecidableEq

def Insn.defReg : Insn Reg → Reg
  | .constU32 dst _    => dst
  | .mov dst _         => dst
  | .and32 dst _ _     => dst
  | .or32 dst _ _      => dst
  | .xor32 dst _ _     => dst
  | .shlImm dst _ _    => dst
  | .shrImm dst _ _    => dst
  | .shlReg dst _ _    => dst
  | .lop3 _ dst _ _ _  => dst
  | .popc dst _        => dst
  | .cmpEq dst _ _     => dst
  | .selp dst _ _ _    => dst
  | .addS32 dst _ _    => dst
  | .subS32 dst _ _    => dst
  | .mulLoS32 dst _ _  => dst
  | .shrS32Imm dst _ _ => dst
  | .minS32 dst _ _    => dst
  | .maxS32 dst _ _    => dst
  | .cmpLtS32 dst _ _  => dst

def Insn.usedRegs : Insn Reg → List Reg
  | .constU32 _ _      => []
  | .mov _ s           => [s]
  | .and32 _ l r       => [l, r]
  | .or32 _ l r        => [l, r]
  | .xor32 _ l r       => [l, r]
  | .shlImm _ s _      => [s]
  | .shrImm _ s _      => [s]
  | .shlReg _ l r      => [l, r]
  | .lop3 _ _ a b c    => [a, b, c]
  | .popc _ s          => [s]
  | .cmpEq _ l r       => [l, r]
  | .selp _ c t f      => [c, t, f]
  | .addS32 _ l r      => [l, r]
  | .subS32 _ l r      => [l, r]
  | .mulLoS32 _ l r    => [l, r]
  | .shrS32Imm _ s _   => [s]
  | .minS32 _ l r      => [l, r]
  | .maxS32 _ l r      => [l, r]
  | .cmpLtS32 _ l r    => [l, r]

/-- Pure functional register update `st[r := v]`. -/
def writeReg {Reg : Type} [DecidableEq Reg] (st : Reg → UInt32) (r : Reg) (v : UInt32) : Reg → UInt32 :=
  fun r' => if r' = r then v else st r'

/-- Operational RHS semantics of Tier-1 `HoloIR` instructions. -/
def evalInsnRhs {Reg : Type} (insn : Insn Reg) (st : Reg → UInt32) : UInt32 :=
  match insn with
  | .constU32 _ imm    => imm
  | .mov _ s           => st s
  | .and32 _ l r       => st l &&& st r
  | .or32 _ l r        => st l ||| st r
  | .xor32 _ l r       => st l ^^^ st r
  | .shlImm _ s sh     => shlB32 (st s) sh
  | .shrImm _ s sh     => shrU32 (st s) sh
  | .shlReg _ l r      => shlB32 (st l) (st r &&& 31)
  | .lop3 imm8 _ a b c => evalLop3 imm8 (st a) (st b) (st c)
  | .popc _ s          => popc32 (st s)
  | .cmpEq _ l r       => if u32Eq (st l) (st r) then 1 else 0
  | .selp _ c t f      => if u32Ne (st c) 0 then st t else st f
  | .addS32 _ l r      => HoloEmitLift.addS32 (st l) (st r)
  | .subS32 _ l r      => HoloEmitLift.subS32 (st l) (st r)
  | .mulLoS32 _ l r    => HoloEmitLift.mulLoS32 (st l) (st r)
  | .shrS32Imm _ s sh  => HoloEmitLift.shrS32 (st s) sh
  | .minS32 _ l r      => HoloEmitLift.minS32 (st l) (st r)
  | .maxS32 _ l r      => HoloEmitLift.maxS32 (st l) (st r)
  | .cmpLtS32 _ l r    => if s32Lt (st l) (st r) then 1 else 0

def evalInsn {Reg : Type} [DecidableEq Reg] (insn : Insn Reg) (st : Reg → UInt32) : Reg → UInt32 :=
  writeReg st insn.defReg (evalInsnRhs insn st)

def evalInsns {Reg : Type} [DecidableEq Reg] : List (Insn Reg) → (Reg → UInt32) → (Reg → UInt32)
  | [], st => st
  | i :: is, st => evalInsns is (evalInsn i st)

def bindParams {Reg : Type} [DecidableEq Reg] : List Reg → List UInt32 → (Reg → UInt32)
  | [], _ => fun _ => 0
  | p :: ps, [] => writeReg (bindParams ps []) p 0
  | p :: ps, v :: vs => writeReg (bindParams ps vs) p v

def evalProg {Reg : Type} [DecidableEq Reg] (prog : HoloProg Reg) (args : List UInt32) : UInt32 :=
  let st0 := bindParams prog.params args
  let stF := evalInsns prog.body st0
  stF prog.retReg

/-! ### Zero-Spill Physical Register Allocation Certificate & Soundness -/

structure AllocMap where
  physOf     : List (VReg × PReg)
  spillCount : Nat
  maxRegs    : Nat
  deriving Repr, DecidableEq

def lookupPhysPairs : List (VReg × PReg) → VReg → Option PReg
  | [], _ => none
  | (k, p) :: rest, v => if Nat.beq v k then some p else lookupPhysPairs rest v

def AllocMap.lookup (m : AllocMap) (v : VReg) : Option PReg :=
  lookupPhysPairs m.physOf v

def containsVReg (v : VReg) : List VReg → Bool
  | [] => false
  | x :: xs => Nat.beq v x || containsVReg v xs

def insertLive (v : VReg) (live : List VReg) : List VReg :=
  if containsVReg v live then live else v :: live

def insertManyLive : List VReg → List VReg → List VReg
  | [], live => live
  | u :: us, live => insertLive u (insertManyLive us live)

def eraseLive (d : VReg) : List VReg → List VReg
  | [] => []
  | v :: vs => if Nat.beq v d then eraseLive d vs else v :: eraseLive d vs

def liveBeforeInsn (insn : Insn VReg) (liveAfter : List VReg) : List VReg :=
  insertManyLive insn.usedRegs (eraseLive insn.defReg liveAfter)

def applyAllocInsn (m : AllocMap) (insn : Insn VReg) : Option (Insn PReg) :=
  match insn with
  | .constU32 dst imm =>
    match m.lookup dst with
    | some d => some (.constU32 d imm)
    | none => none
  | .mov dst src =>
    match m.lookup dst, m.lookup src with
    | some d, some s => some (.mov d s)
    | _, _ => none
  | .and32 dst l r =>
    match m.lookup dst, m.lookup l, m.lookup r with
    | some d, some pl, some pr => some (.and32 d pl pr)
    | _, _, _ => none
  | .or32 dst l r =>
    match m.lookup dst, m.lookup l, m.lookup r with
    | some d, some pl, some pr => some (.or32 d pl pr)
    | _, _, _ => none
  | .xor32 dst l r =>
    match m.lookup dst, m.lookup l, m.lookup r with
    | some d, some pl, some pr => some (.xor32 d pl pr)
    | _, _, _ => none
  | .shlImm dst s sh =>
    match m.lookup dst, m.lookup s with
    | some d, some ps => some (.shlImm d ps sh)
    | _, _ => none
  | .shrImm dst s sh =>
    match m.lookup dst, m.lookup s with
    | some d, some ps => some (.shrImm d ps sh)
    | _, _ => none
  | .shlReg dst l r =>
    match m.lookup dst, m.lookup l, m.lookup r with
    | some d, some pl, some pr => some (.shlReg d pl pr)
    | _, _, _ => none
  | .lop3 imm8 dst a b c =>
    match m.lookup dst, m.lookup a, m.lookup b, m.lookup c with
    | some d, some pa, some pb, some pc => some (.lop3 imm8 d pa pb pc)
    | _, _, _, _ => none
  | .popc dst s =>
    match m.lookup dst, m.lookup s with
    | some d, some ps => some (.popc d ps)
    | _, _ => none
  | .cmpEq dst l r =>
    match m.lookup dst, m.lookup l, m.lookup r with
    | some d, some pl, some pr => some (.cmpEq d pl pr)
    | _, _, _ => none
  | .selp dst c t f =>
    match m.lookup dst, m.lookup c, m.lookup t, m.lookup f with
    | some d, some pc, some pt, some pf => some (.selp d pc pt pf)
    | _, _, _, _ => none
  | .addS32 dst l r =>
    match m.lookup dst, m.lookup l, m.lookup r with
    | some d, some pl, some pr => some (.addS32 d pl pr)
    | _, _, _ => none
  | .subS32 dst l r =>
    match m.lookup dst, m.lookup l, m.lookup r with
    | some d, some pl, some pr => some (.subS32 d pl pr)
    | _, _, _ => none
  | .mulLoS32 dst l r =>
    match m.lookup dst, m.lookup l, m.lookup r with
    | some d, some pl, some pr => some (.mulLoS32 d pl pr)
    | _, _, _ => none
  | .shrS32Imm dst s sh =>
    match m.lookup dst, m.lookup s with
    | some d, some ps => some (.shrS32Imm d ps sh)
    | _, _ => none
  | .minS32 dst l r =>
    match m.lookup dst, m.lookup l, m.lookup r with
    | some d, some pl, some pr => some (.minS32 d pl pr)
    | _, _, _ => none
  | .maxS32 dst l r =>
    match m.lookup dst, m.lookup l, m.lookup r with
    | some d, some pl, some pr => some (.maxS32 d pl pr)
    | _, _, _ => none
  | .cmpLtS32 dst l r =>
    match m.lookup dst, m.lookup l, m.lookup r with
    | some d, some pl, some pr => some (.cmpLtS32 d pl pr)
    | _, _, _ => none

def applyAllocInsns (m : AllocMap) : List (Insn VReg) → Option (List (Insn PReg))
  | [] => some []
  | i :: is =>
    match applyAllocInsn m i, applyAllocInsns m is with
    | some pi, some pis => some (pi :: pis)
    | _, _ => none

def applyAllocParams (m : AllocMap) : List VReg → Option (List PReg)
  | [] => some []
  | p :: ps =>
    match m.lookup p, applyAllocParams m ps with
    | some pp, some pps => some (pp :: pps)
    | _, _ => none

def applyAlloc (prog : HoloProg VReg) (m : AllocMap) : Option (HoloProg PReg) :=
  match applyAllocParams m prog.params, applyAllocInsns m prog.body, m.lookup prog.retReg with
  | some pParams, some pBody, some pRet =>
    some { params := pParams, body := pBody, retReg := pRet }
  | _, _, _ => none

def checkNonInterfere (m : AllocMap) (d : VReg) (pd : PReg) : List VReg → Bool
  | [] => true
  | v :: vs =>
    let okHead : Bool :=
      if Nat.beq v d then true
      else
        match m.lookup v with
        | some pv => !Nat.beq pv.val pd.val
        | none => false
    okHead && checkNonInterfere m d pd vs

def checkBodyStepsFast (m : AllocMap) : List (Insn VReg) → List VReg → Bool × List VReg
  | [], liveEnd => (true, liveEnd)
  | i :: is, liveEnd =>
    let resTail := checkBodyStepsFast m is liveEnd
    let liveAfter := resTail.2
    let headOk : Bool :=
      match applyAllocInsn m i, m.lookup i.defReg with
      | some _, some pd => checkNonInterfere m i.defReg pd liveAfter
      | _, _ => false
    (headOk && resTail.1, liveBeforeInsn i liveAfter)

def checkParamInjective (m : AllocMap) : List VReg → List VReg → Bool
  | [], _ => true
  | p :: ps, liveEntry =>
    let headOk : Bool :=
      match m.lookup p with
      | some pp =>
        !containsVReg p ps && checkNonInterfere m p pp (insertManyLive ps liveEntry)
      | none => false
    headOk && checkParamInjective m ps liveEntry

def checkBudget (maxRegs : Nat) : List (VReg × PReg) → Bool
  | [] => true
  | (_, p) :: rest => Nat.blt p.val maxRegs && Nat.blt p.val 31 && checkBudget maxRegs rest

def checkAllMapped (m : AllocMap) : List VReg → Bool
  | [] => true
  | v :: vs =>
    match m.lookup v with
    | some _ => checkAllMapped m vs
    | none => false

def checkValidAlloc (prog : HoloProg VReg) (m : AllocMap) : Bool :=
  let liveEnd : List VReg := [prog.retReg]
  let (bodyOk, liveEntry) := checkBodyStepsFast m prog.body liveEnd
  Nat.beq m.spillCount 0 &&
  Nat.ble m.maxRegs 31 &&
  checkBudget m.maxRegs m.physOf &&
  (m.lookup prog.retReg).isSome &&
  checkAllMapped m liveEntry &&
  checkParamInjective m prog.params liveEntry &&
  bodyOk

/-! ### Tier-1 Target PTX Machine Semantics (`PTXInsn`, `PTXState`, Lowering) -/

/-- Symbolic NVIDIA PTX 8.5 scalar + predicate instruction set (Tier-1 extended: 21 constructors). -/
inductive PTXInsn where
  | movU32Imm  (dst : PReg) (imm : UInt32)
  | movU32     (dst src : PReg)
  | andB32     (dst lhs rhs : PReg)
  | orB32      (dst lhs rhs : PReg)
  | xorB32     (dst lhs rhs : PReg)
  | shlB32Imm  (dst src : PReg) (sh : UInt32)
  | shrU32Imm  (dst src : PReg) (sh : UInt32)
  | shlB32Reg  (dst lhs rhs : PReg)
  | lop3B32    (imm8 : UInt8) (dst a b c : PReg)
  | popcB32    (dst src : PReg)
  | setpEqU32  (lhs rhs : PReg)
  | setpNeU32  (src : PReg) (imm : UInt32)
  | setpLtS32  (lhs rhs : PReg)
  | selpB32    (dst tVal fVal : PReg)
  | selpB32Imm (dst : PReg) (tImm fImm : UInt32)
  | addS32     (dst lhs rhs : PReg)
  | subS32     (dst lhs rhs : PReg)
  | mulLoS32   (dst lhs rhs : PReg)
  | shrS32Imm  (dst src : PReg) (sh : UInt32)
  | minS32     (dst lhs rhs : PReg)
  | maxS32     (dst lhs rhs : PReg)
  deriving Repr, DecidableEq

/-- Scalar PTX thread register + predicate `%p0` machine state. -/
structure PTXState where
  regs : PReg → UInt32
  p0   : Bool
  deriving Inhabited

/-- Execute one `PTXInsn` on `PTXState`. -/
def execPTXInsn (insn : PTXInsn) (st : PTXState) : PTXState :=
  match insn with
  | .movU32Imm dst imm   => { st with regs := writeReg st.regs dst imm }
  | .movU32 dst src      => { st with regs := writeReg st.regs dst (st.regs src) }
  | .andB32 dst l r      => { st with regs := writeReg st.regs dst (st.regs l &&& st.regs r) }
  | .orB32 dst l r       => { st with regs := writeReg st.regs dst (st.regs l ||| st.regs r) }
  | .xorB32 dst l r      => { st with regs := writeReg st.regs dst (st.regs l ^^^ st.regs r) }
  | .shlB32Imm dst s sh  => { st with regs := writeReg st.regs dst (shlB32 (st.regs s) sh) }
  | .shrU32Imm dst s sh  => { st with regs := writeReg st.regs dst (shrU32 (st.regs s) sh) }
  | .shlB32Reg dst l r   =>
    let regs1 := writeReg st.regs ptxScratchReg (st.regs r &&& 31)
    { st with regs := writeReg regs1 dst (shlB32 (regs1 l) (regs1 ptxScratchReg)) }
  | .lop3B32 imm8 d a b c => { st with regs := writeReg st.regs d (evalLop3 imm8 (st.regs a) (st.regs b) (st.regs c)) }
  | .popcB32 dst s       => { st with regs := writeReg st.regs dst (popc32 (st.regs s)) }
  | .setpEqU32 l r       => { st with p0 := u32Eq (st.regs l) (st.regs r) }
  | .setpNeU32 s imm     => { st with p0 := u32Ne (st.regs s) imm }
  | .setpLtS32 l r       => { st with p0 := s32Lt (st.regs l) (st.regs r) }
  | .selpB32 dst t f     => { st with regs := writeReg st.regs dst (if st.p0 then st.regs t else st.regs f) }
  | .selpB32Imm dst t f  => { st with regs := writeReg st.regs dst (if st.p0 then t else f) }
  | .addS32 dst l r      => { st with regs := writeReg st.regs dst (HoloEmitLift.addS32 (st.regs l) (st.regs r)) }
  | .subS32 dst l r      => { st with regs := writeReg st.regs dst (HoloEmitLift.subS32 (st.regs l) (st.regs r)) }
  | .mulLoS32 dst l r    => { st with regs := writeReg st.regs dst (HoloEmitLift.mulLoS32 (st.regs l) (st.regs r)) }
  | .shrS32Imm dst s sh  => { st with regs := writeReg st.regs dst (HoloEmitLift.shrS32 (st.regs s) sh) }
  | .minS32 dst l r      => { st with regs := writeReg st.regs dst (HoloEmitLift.minS32 (st.regs l) (st.regs r)) }
  | .maxS32 dst l r      => { st with regs := writeReg st.regs dst (HoloEmitLift.maxS32 (st.regs l) (st.regs r)) }

def execPTXInsns : List PTXInsn → PTXState → PTXState
  | [], st => st
  | i :: is, st => execPTXInsns is (execPTXInsn i st)

/-- Lower a single physical Tier-1 `HoloIR` instruction to `PTXInsn`s. -/
def lowerInsnPTX : Insn PReg → List PTXInsn
  | .constU32 dst imm    => [.movU32Imm dst imm]
  | .mov dst src         => [.movU32 dst src]
  | .and32 dst l r       => [.andB32 dst l r]
  | .or32 dst l r        => [.orB32 dst l r]
  | .xor32 dst l r       => [.xorB32 dst l r]
  | .shlImm dst s sh     => [.shlB32Imm dst s sh]
  | .shrImm dst s sh     => [.shrU32Imm dst s sh]
  | .shlReg dst l r      => [.shlB32Reg dst l r]
  | .lop3 imm8 dst a b c => [.lop3B32 imm8 dst a b c]
  | .popc dst s          => [.popcB32 dst s]
  | .cmpEq dst l r       => [.setpEqU32 l r, .selpB32Imm dst 1 0]
  | .selp dst c t f      => [.setpNeU32 c 0, .selpB32 dst t f]
  | .addS32 dst l r      => [.addS32 dst l r]
  | .subS32 dst l r      => [.subS32 dst l r]
  | .mulLoS32 dst l r    => [.mulLoS32 dst l r]
  | .shrS32Imm dst s sh  => [.shrS32Imm dst s sh]
  | .minS32 dst l r      => [.minS32 dst l r]
  | .maxS32 dst l r      => [.maxS32 dst l r]
  | .cmpLtS32 dst l r    => [.setpLtS32 l r, .selpB32Imm dst 1 0]

def lowerInsnsPTX : List (Insn PReg) → List PTXInsn
  | [] => []
  | i :: is => lowerInsnPTX i ++ lowerInsnsPTX is

def evalPTXProg (prog : HoloProg PReg) (args : List UInt32) : UInt32 :=
  let st0 : PTXState := { regs := bindParams prog.params args, p0 := false }
  let stF := execPTXInsns (lowerInsnsPTX prog.body) st0
  stF.regs prog.retReg

/-! ### Register Allocation & PTX Lowering Soundness Proofs -/

private theorem nat_beq_true_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

private theorem containsVReg_true_iff (v : VReg) (vs : List VReg) :
    containsVReg v vs = true ↔ v ∈ vs := by
  induction vs with
  | nil => simp [containsVReg]
  | cons x xs ih =>
    unfold containsVReg
    rw [Bool.or_eq_true, nat_beq_true_iff, ih]
    simp

private theorem mem_insertLive_iff (u v : VReg) (live : List VReg) :
    v ∈ insertLive u live ↔ v = u ∨ v ∈ live := by
  unfold insertLive
  cases hc : containsVReg u live with
  | true =>
    simp only [↓reduceIte]
    have hu : u ∈ live := (containsVReg_true_iff u live).mp hc
    constructor
    · intro hv; exact Or.inr hv
    · intro h
      cases h with
      | inl heq => rw [heq]; exact hu
      | inr hin => exact hin
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]

private theorem mem_insertManyLive_iff (us live : List VReg) (v : VReg) :
    v ∈ insertManyLive us live ↔ v ∈ us ∨ v ∈ live := by
  induction us with
  | nil => simp [insertManyLive]
  | cons u us ih =>
    unfold insertManyLive
    rw [mem_insertLive_iff, ih]
    simp only [List.mem_cons]
    constructor
    · intro h
      rcases h with rfl | h1 | h2
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
    · intro h
      rcases h with (rfl | h1) | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)

private theorem mem_eraseLive_iff (d v : VReg) (live : List VReg) :
    v ∈ eraseLive d live ↔ v ∈ live ∧ v ≠ d := by
  induction live with
  | nil => simp [eraseLive]
  | cons x xs ih =>
    unfold eraseLive
    cases hb : Nat.beq x d with
    | true =>
      have hxd : x = d := (nat_beq_true_iff x d).mp hb
      simp only [↓reduceIte, ih, List.mem_cons]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl heq => exact absurd (heq.trans hxd) h2
        | inr hin => exact ⟨hin, h2⟩
    | false =>
      have hxd : x ≠ d := by
        intro heq
        have ht := (nat_beq_true_iff x d).mpr heq
        rw [ht] at hb
        cases hb
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      constructor
      · intro h
        cases h with
        | inl heq => exact ⟨Or.inl heq, heq ▸ hxd⟩
        | inr hrest => exact ⟨Or.inr hrest.1, hrest.2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl heq => exact Or.inl heq
        | inr hin => exact Or.inr ⟨hin, h2⟩

private theorem checkNonInterfere_sound (m : AllocMap) (d : VReg) (pd : PReg) (vs : List VReg)
    (hok : checkNonInterfere m d pd vs = true) :
    ∀ v ∈ vs, v ≠ d → ∃ pv, m.lookup v = some pv ∧ pv ≠ pd := by
  induction vs with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    unfold checkNonInterfere at hok
    simp only [Bool.and_eq_true] at hok
    intro v hv hne
    cases hv with
    | head =>
      have hhead := hok.1
      cases hb : Nat.beq x d with
      | true =>
        exact absurd ((nat_beq_true_iff x d).mp hb) hne
      | false =>
        rw [hb] at hhead
        simp only [Bool.false_eq_true, ↓reduceIte] at hhead
        cases hl : m.lookup x with
        | none => rw [hl] at hhead; cases hhead
        | some pv =>
          rw [hl] at hhead
          dsimp only at hhead
          refine ⟨pv, rfl, ?_⟩
          intro heq
          have hval : pv.val = pd.val := congrArg Fin.val heq
          have ht : Nat.beq pv.val pd.val = true := (nat_beq_true_iff _ _).mpr hval
          rw [ht] at hhead
          cases hhead
    | tail _ hxs => exact ih hok.2 v hxs hne

private def StateAgree (m : AllocMap) (live : List VReg) (stP : PReg → UInt32) (stV : VReg → UInt32) : Prop :=
  ∀ v ∈ live, ∃ pv, m.lookup v = some pv ∧ stP pv = stV v

private theorem evalInsnRhs_alloc_agree (m : AllocMap) (insn : Insn VReg) (pInsn : Insn PReg)
    (stP : PReg → UInt32) (stV : VReg → UInt32)
    (happ : applyAllocInsn m insn = some pInsn)
    (hagree : ∀ u ∈ insn.usedRegs, ∃ pu, m.lookup u = some pu ∧ stP pu = stV u) :
    evalInsnRhs pInsn stP = evalInsnRhs insn stV ∧
    ∃ pd, m.lookup insn.defReg = some pd ∧ pInsn.defReg = pd := by
  cases insn with
  | constU32 dst imm =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> rw [hd] at happ <;> try contradiction
    rename_i pd; injection happ with hp; rw [← hp]
    exact ⟨rfl, pd, hd, rfl⟩
  | mov dst s =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hs : m.lookup s <;> rw [hd, hs] at happ <;> try contradiction
    rename_i pd ps; injection happ with hp; rw [← hp]
    rcases hagree s (.head _) with ⟨pu, hlu, hequ⟩
    rw [hs] at hlu; injection hlu with hsu; rw [← hsu] at hequ
    exact ⟨hequ, pd, hd, rfl⟩
  | and32 dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hp; rw [← hp]
    rcases hagree l (.head _) with ⟨pu, hlu, heql⟩
    rcases hagree r (.tail _ (.head _)) with ⟨pv, hlv, heqr⟩
    rw [hl] at hlu; injection hlu with h1; rw [← h1] at heql
    rw [hr] at hlv; injection hlv with h2; rw [← h2] at heqr
    exact ⟨by dsimp only [evalInsnRhs]; rw [heql, heqr], pd, hd, rfl⟩
  | or32 dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hp; rw [← hp]
    rcases hagree l (.head _) with ⟨pu, hlu, heql⟩
    rcases hagree r (.tail _ (.head _)) with ⟨pv, hlv, heqr⟩
    rw [hl] at hlu; injection hlu with h1; rw [← h1] at heql
    rw [hr] at hlv; injection hlv with h2; rw [← h2] at heqr
    exact ⟨by dsimp only [evalInsnRhs]; rw [heql, heqr], pd, hd, rfl⟩
  | xor32 dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hp; rw [← hp]
    rcases hagree l (.head _) with ⟨pu, hlu, heql⟩
    rcases hagree r (.tail _ (.head _)) with ⟨pv, hlv, heqr⟩
    rw [hl] at hlu; injection hlu with h1; rw [← h1] at heql
    rw [hr] at hlv; injection hlv with h2; rw [← h2] at heqr
    exact ⟨by dsimp only [evalInsnRhs]; rw [heql, heqr], pd, hd, rfl⟩
  | shlImm dst s sh =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hs : m.lookup s <;> rw [hd, hs] at happ <;> try contradiction
    rename_i pd ps; injection happ with hp; rw [← hp]
    rcases hagree s (.head _) with ⟨pu, hlu, hequ⟩
    rw [hs] at hlu; injection hlu with hsu; rw [← hsu] at hequ
    exact ⟨by dsimp only [evalInsnRhs]; rw [hequ], pd, hd, rfl⟩
  | shrImm dst s sh =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hs : m.lookup s <;> rw [hd, hs] at happ <;> try contradiction
    rename_i pd ps; injection happ with hp; rw [← hp]
    rcases hagree s (.head _) with ⟨pu, hlu, hequ⟩
    rw [hs] at hlu; injection hlu with hsu; rw [← hsu] at hequ
    exact ⟨by dsimp only [evalInsnRhs]; rw [hequ], pd, hd, rfl⟩
  | shlReg dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hp; rw [← hp]
    rcases hagree l (.head _) with ⟨pu, hlu, heql⟩
    rcases hagree r (.tail _ (.head _)) with ⟨pv, hlv, heqr⟩
    rw [hl] at hlu; injection hlu with h1; rw [← h1] at heql
    rw [hr] at hlv; injection hlv with h2; rw [← h2] at heqr
    exact ⟨by dsimp only [evalInsnRhs]; rw [heql, heqr], pd, hd, rfl⟩
  | lop3 imm8 dst a b c =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases ha : m.lookup a <;> cases hb : m.lookup b <;> cases hc : m.lookup c <;>
      rw [hd, ha, hb, hc] at happ <;> try contradiction
    rename_i pd pa pb pc; injection happ with hp; rw [← hp]
    rcases hagree a (.head _) with ⟨pu, hlu, heqa⟩
    rcases hagree b (.tail _ (.head _)) with ⟨pv, hlv, heqb⟩
    rcases hagree c (.tail _ (.tail _ (.head _))) with ⟨pw, hlw, heqc⟩
    rw [ha] at hlu; injection hlu with h1; rw [← h1] at heqa
    rw [hb] at hlv; injection hlv with h2; rw [← h2] at heqb
    rw [hc] at hlw; injection hlw with h3; rw [← h3] at heqc
    exact ⟨by dsimp only [evalInsnRhs]; rw [heqa, heqb, heqc], pd, hd, rfl⟩
  | popc dst s =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hs : m.lookup s <;> rw [hd, hs] at happ <;> try contradiction
    rename_i pd ps; injection happ with hp; rw [← hp]
    rcases hagree s (.head _) with ⟨pu, hlu, hequ⟩
    rw [hs] at hlu; injection hlu with hsu; rw [← hsu] at hequ
    exact ⟨by dsimp only [evalInsnRhs]; rw [hequ], pd, hd, rfl⟩
  | cmpEq dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hp; rw [← hp]
    rcases hagree l (.head _) with ⟨pu, hlu, heql⟩
    rcases hagree r (.tail _ (.head _)) with ⟨pv, hlv, heqr⟩
    rw [hl] at hlu; injection hlu with h1; rw [← h1] at heql
    rw [hr] at hlv; injection hlv with h2; rw [← h2] at heqr
    exact ⟨by dsimp only [evalInsnRhs]; rw [heql, heqr], pd, hd, rfl⟩
  | selp dst c t f =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hc : m.lookup c <;> cases ht : m.lookup t <;> cases hf : m.lookup f <;>
      rw [hd, hc, ht, hf] at happ <;> try contradiction
    rename_i pd pc pt pf; injection happ with hp; rw [← hp]
    rcases hagree c (.head _) with ⟨pu, hlu, heqc⟩
    rcases hagree t (.tail _ (.head _)) with ⟨pv, hlv, heqt⟩
    rcases hagree f (.tail _ (.tail _ (.head _))) with ⟨pw, hlw, heqf⟩
    rw [hc] at hlu; injection hlu with h1; rw [← h1] at heqc
    rw [ht] at hlv; injection hlv with h2; rw [← h2] at heqt
    rw [hf] at hlw; injection hlw with h3; rw [← h3] at heqf
    exact ⟨by dsimp only [evalInsnRhs]; rw [heqc, heqt, heqf], pd, hd, rfl⟩
  | addS32 dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hp; rw [← hp]
    rcases hagree l (.head _) with ⟨pu, hlu, heql⟩
    rcases hagree r (.tail _ (.head _)) with ⟨pv, hlv, heqr⟩
    rw [hl] at hlu; injection hlu with h1; rw [← h1] at heql
    rw [hr] at hlv; injection hlv with h2; rw [← h2] at heqr
    exact ⟨by dsimp only [evalInsnRhs]; rw [heql, heqr], pd, hd, rfl⟩
  | subS32 dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hp; rw [← hp]
    rcases hagree l (.head _) with ⟨pu, hlu, heql⟩
    rcases hagree r (.tail _ (.head _)) with ⟨pv, hlv, heqr⟩
    rw [hl] at hlu; injection hlu with h1; rw [← h1] at heql
    rw [hr] at hlv; injection hlv with h2; rw [← h2] at heqr
    exact ⟨by dsimp only [evalInsnRhs]; rw [heql, heqr], pd, hd, rfl⟩
  | mulLoS32 dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hp; rw [← hp]
    rcases hagree l (.head _) with ⟨pu, hlu, heql⟩
    rcases hagree r (.tail _ (.head _)) with ⟨pv, hlv, heqr⟩
    rw [hl] at hlu; injection hlu with h1; rw [← h1] at heql
    rw [hr] at hlv; injection hlv with h2; rw [← h2] at heqr
    exact ⟨by dsimp only [evalInsnRhs]; rw [heql, heqr], pd, hd, rfl⟩
  | shrS32Imm dst s sh =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hs : m.lookup s <;> rw [hd, hs] at happ <;> try contradiction
    rename_i pd ps; injection happ with hp; rw [← hp]
    rcases hagree s (.head _) with ⟨pu, hlu, hequ⟩
    rw [hs] at hlu; injection hlu with hsu; rw [← hsu] at hequ
    exact ⟨by dsimp only [evalInsnRhs]; rw [hequ], pd, hd, rfl⟩
  | minS32 dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hp; rw [← hp]
    rcases hagree l (.head _) with ⟨pu, hlu, heql⟩
    rcases hagree r (.tail _ (.head _)) with ⟨pv, hlv, heqr⟩
    rw [hl] at hlu; injection hlu with h1; rw [← h1] at heql
    rw [hr] at hlv; injection hlv with h2; rw [← h2] at heqr
    exact ⟨by dsimp only [evalInsnRhs]; rw [heql, heqr], pd, hd, rfl⟩
  | maxS32 dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hp; rw [← hp]
    rcases hagree l (.head _) with ⟨pu, hlu, heql⟩
    rcases hagree r (.tail _ (.head _)) with ⟨pv, hlv, heqr⟩
    rw [hl] at hlu; injection hlu with h1; rw [← h1] at heql
    rw [hr] at hlv; injection hlv with h2; rw [← h2] at heqr
    exact ⟨by dsimp only [evalInsnRhs]; rw [heql, heqr], pd, hd, rfl⟩
  | cmpLtS32 dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hp; rw [← hp]
    rcases hagree l (.head _) with ⟨pu, hlu, heql⟩
    rcases hagree r (.tail _ (.head _)) with ⟨pv, hlv, heqr⟩
    rw [hl] at hlu; injection hlu with h1; rw [← h1] at heql
    rw [hr] at hlv; injection hlv with h2; rw [← h2] at heqr
    exact ⟨by dsimp only [evalInsnRhs]; rw [heql, heqr], pd, hd, rfl⟩

private theorem body_steps_agree_sound (m : AllocMap) (body : List (Insn VReg)) (liveEnd : List VReg)
    (hsteps : (checkBodyStepsFast m body liveEnd).1 = true)
    {stP : PReg → UInt32} {stV : VReg → UInt32}
    (hagree0 : StateAgree m (checkBodyStepsFast m body liveEnd).2 stP stV) :
    ∃ pBody, applyAllocInsns m body = some pBody ∧
      StateAgree m liveEnd (evalInsns pBody stP) (evalInsns body stV) := by
  induction body generalizing stP stV with
  | nil =>
    exact ⟨[], rfl, hagree0⟩
  | cons i is ih =>
    unfold checkBodyStepsFast at hsteps hagree0
    simp only [Bool.and_eq_true] at hsteps
    rcases hsteps with ⟨hhead, htail⟩
    cases happ : applyAllocInsn m i with
    | none => rw [happ] at hhead; cases hhead
    | some pi =>
      cases hdef : m.lookup i.defReg with
      | none => rw [happ, hdef] at hhead; cases hhead
      | some pd =>
        rw [happ, hdef] at hhead
        have hused : ∀ u ∈ i.usedRegs, ∃ pu, m.lookup u = some pu ∧ stP pu = stV u := by
          intro u hu
          apply hagree0 u
          unfold liveBeforeInsn
          exact (mem_insertManyLive_iff _ _ _).mpr (Or.inl hu)
        rcases evalInsnRhs_alloc_agree m i pi stP stV happ hused with ⟨hrhs, pd', hdef', hpdef⟩
        rw [hdef] at hdef'; injection hdef' with hpd; rw [← hpd] at hpdef
        have hni := checkNonInterfere_sound m i.defReg pd (checkBodyStepsFast m is liveEnd).2 hhead
        have hagree1 : StateAgree m (checkBodyStepsFast m is liveEnd).2 (evalInsn pi stP) (evalInsn i stV) := by
          intro v hv
          if hvd : v = i.defReg then
            refine ⟨pd, hvd ▸ hdef, ?_⟩
            unfold evalInsn writeReg
            rw [hpdef, hvd]
            simp only [↓reduceIte, hrhs]
          else
            rcases hni v hv hvd with ⟨pv, hlv, hne⟩
            have hmemBefore : v ∈ liveBeforeInsn i (checkBodyStepsFast m is liveEnd).2 := by
              unfold liveBeforeInsn
              exact (mem_insertManyLive_iff _ _ _).mpr (Or.inr ((mem_eraseLive_iff _ _ _).mpr ⟨hv, hvd⟩))
            rcases hagree0 v hmemBefore with ⟨pv', hlv', heq⟩
            rw [hlv] at hlv'; injection hlv' with hsame; rw [← hsame] at heq
            refine ⟨pv, hlv, ?_⟩
            unfold evalInsn writeReg
            rw [hpdef]
            simp only [hne, hvd, ↓reduceIte, heq]
        rcases ih htail hagree1 with ⟨pis, hpis, hagreeF⟩
        refine ⟨pi :: pis, ?_, hagreeF⟩
        unfold applyAllocInsns
        rw [happ, hpis]

private theorem bindParams_agree_sound (m : AllocMap) (params liveEntry : List VReg)
    (hmapped : checkAllMapped m liveEntry = true)
    (args : List UInt32)
    (hpinj : checkParamInjective m params liveEntry = true) :
    ∃ pParams, applyAllocParams m params = some pParams ∧
      StateAgree m liveEntry (bindParams pParams args) (bindParams params args) := by
  induction params generalizing args with
  | nil =>
    refine ⟨[], rfl, ?_⟩
    intro v hv
    have hlookup : ∃ pv, m.lookup v = some pv := by
      clear hpinj
      induction liveEntry with
      | nil => cases hv
      | cons x xs ihL =>
        unfold checkAllMapped at hmapped
        cases hx : m.lookup x with
        | none => rw [hx] at hmapped; cases hmapped
        | some px =>
          rw [hx] at hmapped
          cases hv with
          | head => exact ⟨px, hx⟩
          | tail _ hxs => exact ihL hmapped hxs
    rcases hlookup with ⟨pv, hlv⟩
    exact ⟨pv, hlv, rfl⟩
  | cons p ps ih =>
    unfold checkParamInjective at hpinj
    simp only [Bool.and_eq_true] at hpinj
    rcases hpinj with ⟨hhead, htail⟩
    cases hp : m.lookup p with
    | none => rw [hp] at hhead; cases hhead
    | some pp =>
      rw [hp] at hhead
      simp only [Bool.and_eq_true] at hhead
      rcases hhead with ⟨hnotmem, hni⟩
      have hni' := checkNonInterfere_sound m p pp (insertManyLive ps liveEntry) hni
      cases args with
      | nil =>
        rcases ih [] htail with ⟨pps, hpps, hagreeRest⟩
        refine ⟨pp :: pps, ?_, ?_⟩
        · unfold applyAllocParams; rw [hp, hpps]
        · intro v hv
          if hvp : v = p then
            refine ⟨pp, hvp ▸ hp, ?_⟩
            unfold bindParams writeReg
            rw [hvp]
            simp only [↓reduceIte]
          else
            have hmem : v ∈ insertManyLive ps liveEntry :=
              (mem_insertManyLive_iff _ _ _).mpr (Or.inr hv)
            rcases hni' v hmem hvp with ⟨pv, hlv, hne⟩
            rcases hagreeRest v hv with ⟨pv', hlv', heq⟩
            rw [hlv] at hlv'; injection hlv' with hsame; rw [← hsame] at heq
            refine ⟨pv, hlv, ?_⟩
            unfold bindParams writeReg
            simp only [hne, hvp, ↓reduceIte, heq]
      | cons a as =>
        rcases ih as htail with ⟨pps, hpps, hagreeRest⟩
        refine ⟨pp :: pps, ?_, ?_⟩
        · unfold applyAllocParams; rw [hp, hpps]
        · intro v hv
          if hvp : v = p then
            refine ⟨pp, hvp ▸ hp, ?_⟩
            unfold bindParams writeReg
            rw [hvp]
            simp only [↓reduceIte]
          else
            have hmem : v ∈ insertManyLive ps liveEntry :=
              (mem_insertManyLive_iff _ _ _).mpr (Or.inr hv)
            rcases hni' v hmem hvp with ⟨pv, hlv, hne⟩
            rcases hagreeRest v hv with ⟨pv', hlv', heq⟩
            rw [hlv] at hlv'; injection hlv' with hsame; rw [← hsame] at heq
            refine ⟨pv, hlv, ?_⟩
            unfold bindParams writeReg
            simp only [hne, hvp, ↓reduceIte, heq]

private theorem checkBudget_lookup_ne_scratch {m : AllocMap}
    (hb : checkBudget m.maxRegs m.physOf = true) (v : VReg) (p : PReg)
    (hl : m.lookup v = some p) : p ≠ ptxScratchReg := by
  unfold AllocMap.lookup at hl
  generalize hps : m.physOf = pairs at hb hl
  clear hps
  induction pairs with
  | nil => simp [lookupPhysPairs] at hl
  | cons kv rest ih =>
    rcases kv with ⟨k, pk⟩
    unfold checkBudget at hb
    simp only [Bool.and_eq_true] at hb
    unfold lookupPhysPairs at hl
    cases hbeq : Nat.beq v k with
    | true =>
      rw [hbeq] at hl
      simp only [↓reduceIte] at hl
      injection hl with heq
      rw [← heq]
      intro hscr
      have hval : pk.val = 31 := congrArg Fin.val hscr
      have hlt : pk.val < 31 := Nat.blt_eq.mp hb.1.2
      omega
    | false =>
      rw [hbeq] at hl
      simp only [Bool.false_eq_true, ↓reduceIte] at hl
      exact ih hb.2 hl

private theorem mem1_prop {a : PReg} (ha : a ≠ ptxScratchReg) : ∀ u ∈ [a], u ≠ ptxScratchReg := by
  intro u hu; cases hu with | head => exact ha | tail _ h => cases h

private theorem mem2_prop {a b : PReg} (ha : a ≠ ptxScratchReg) (hb : b ≠ ptxScratchReg) :
    ∀ u ∈ [a, b], u ≠ ptxScratchReg := by
  intro u hu; cases hu with | head => exact ha | tail _ h => exact mem1_prop hb u h

private theorem mem3_prop {a b c : PReg} (ha : a ≠ ptxScratchReg) (hb : b ≠ ptxScratchReg)
    (hc : c ≠ ptxScratchReg) : ∀ u ∈ [a, b, c], u ≠ ptxScratchReg := by
  intro u hu; cases hu with | head => exact ha | tail _ h => exact mem2_prop hb hc u h

private theorem applyAllocInsn_noScratch {m : AllocMap} {insn : Insn VReg} {pi : Insn PReg}
    (hb : checkBudget m.maxRegs m.physOf = true)
    (happ : applyAllocInsn m insn = some pi) :
    pi.defReg ≠ ptxScratchReg ∧ ∀ u ∈ pi.usedRegs, u ≠ ptxScratchReg := by
  have ne31 := checkBudget_lookup_ne_scratch hb
  cases insn with
  | constU32 dst imm =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> rw [hd] at happ <;> try contradiction
    rename_i pd; injection happ with hpi; rw [← hpi]
    exact ⟨ne31 dst pd hd, fun _ h => by cases h⟩
  | mov dst s =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hs : m.lookup s <;> rw [hd, hs] at happ <;> try contradiction
    rename_i pd ps; injection happ with hpi; rw [← hpi]
    exact ⟨ne31 dst pd hd, mem1_prop (ne31 s ps hs)⟩
  | and32 dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hpi; rw [← hpi]
    exact ⟨ne31 dst pd hd, mem2_prop (ne31 l pl hl) (ne31 r pr hr)⟩
  | or32 dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hpi; rw [← hpi]
    exact ⟨ne31 dst pd hd, mem2_prop (ne31 l pl hl) (ne31 r pr hr)⟩
  | xor32 dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hpi; rw [← hpi]
    exact ⟨ne31 dst pd hd, mem2_prop (ne31 l pl hl) (ne31 r pr hr)⟩
  | shlImm dst s sh =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hs : m.lookup s <;> rw [hd, hs] at happ <;> try contradiction
    rename_i pd ps; injection happ with hpi; rw [← hpi]
    exact ⟨ne31 dst pd hd, mem1_prop (ne31 s ps hs)⟩
  | shrImm dst s sh =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hs : m.lookup s <;> rw [hd, hs] at happ <;> try contradiction
    rename_i pd ps; injection happ with hpi; rw [← hpi]
    exact ⟨ne31 dst pd hd, mem1_prop (ne31 s ps hs)⟩
  | shlReg dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hpi; rw [← hpi]
    exact ⟨ne31 dst pd hd, mem2_prop (ne31 l pl hl) (ne31 r pr hr)⟩
  | lop3 imm8 dst a b c =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases ha : m.lookup a <;> cases hb1 : m.lookup b <;> cases hc : m.lookup c <;>
      rw [hd, ha, hb1, hc] at happ <;> try contradiction
    rename_i pd pa pb pc; injection happ with hpi; rw [← hpi]
    exact ⟨ne31 dst pd hd, mem3_prop (ne31 a pa ha) (ne31 b pb hb1) (ne31 c pc hc)⟩
  | popc dst s =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hs : m.lookup s <;> rw [hd, hs] at happ <;> try contradiction
    rename_i pd ps; injection happ with hpi; rw [← hpi]
    exact ⟨ne31 dst pd hd, mem1_prop (ne31 s ps hs)⟩
  | cmpEq dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hpi; rw [← hpi]
    exact ⟨ne31 dst pd hd, mem2_prop (ne31 l pl hl) (ne31 r pr hr)⟩
  | selp dst c t f =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hc : m.lookup c <;> cases ht : m.lookup t <;> cases hf : m.lookup f <;>
      rw [hd, hc, ht, hf] at happ <;> try contradiction
    rename_i pd pc pt pf; injection happ with hpi; rw [← hpi]
    exact ⟨ne31 dst pd hd, mem3_prop (ne31 c pc hc) (ne31 t pt ht) (ne31 f pf hf)⟩
  | addS32 dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hpi; rw [← hpi]
    exact ⟨ne31 dst pd hd, mem2_prop (ne31 l pl hl) (ne31 r pr hr)⟩
  | subS32 dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hpi; rw [← hpi]
    exact ⟨ne31 dst pd hd, mem2_prop (ne31 l pl hl) (ne31 r pr hr)⟩
  | mulLoS32 dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hpi; rw [← hpi]
    exact ⟨ne31 dst pd hd, mem2_prop (ne31 l pl hl) (ne31 r pr hr)⟩
  | shrS32Imm dst s sh =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hs : m.lookup s <;> rw [hd, hs] at happ <;> try contradiction
    rename_i pd ps; injection happ with hpi; rw [← hpi]
    exact ⟨ne31 dst pd hd, mem1_prop (ne31 s ps hs)⟩
  | minS32 dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hpi; rw [← hpi]
    exact ⟨ne31 dst pd hd, mem2_prop (ne31 l pl hl) (ne31 r pr hr)⟩
  | maxS32 dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hpi; rw [← hpi]
    exact ⟨ne31 dst pd hd, mem2_prop (ne31 l pl hl) (ne31 r pr hr)⟩
  | cmpLtS32 dst l r =>
    dsimp only [applyAllocInsn] at happ
    cases hd : m.lookup dst <;> cases hl : m.lookup l <;> cases hr : m.lookup r <;>
      rw [hd, hl, hr] at happ <;> try contradiction
    rename_i pd pl pr; injection happ with hpi; rw [← hpi]
    exact ⟨ne31 dst pd hd, mem2_prop (ne31 l pl hl) (ne31 r pr hr)⟩

private theorem applyAllocInsns_noScratch {m : AllocMap} {body : List (Insn VReg)} {pBody : List (Insn PReg)}
    (hb : checkBudget m.maxRegs m.physOf = true)
    (happ : applyAllocInsns m body = some pBody) :
    ∀ pi ∈ pBody, pi.defReg ≠ ptxScratchReg ∧ ∀ u ∈ pi.usedRegs, u ≠ ptxScratchReg := by
  induction body generalizing pBody with
  | nil =>
    injection happ with hp; rw [← hp]; intro _ h; cases h
  | cons i is ih =>
    unfold applyAllocInsns at happ
    cases hi : applyAllocInsn m i <;> cases his : applyAllocInsns m is <;>
      rw [hi, his] at happ <;> try contradiction
    rename_i pi pis; injection happ with hp; rw [← hp]
    intro q hq
    cases hq with
    | head => exact applyAllocInsn_noScratch hb hi
    | tail _ hqs => exact ih his q hqs

/-- **Tier-1 Register Allocation Soundness (`checkValidAlloc_sound`)**:
    Zero-spill physical register allocation preserves exact semantics across all 19 Tier-1 ops. -/
theorem checkValidAlloc_sound (prog : HoloProg VReg) (m : AllocMap) (args : List UInt32)
    (hvalid : checkValidAlloc prog m = true) :
    ∃ physProg,
      m.spillCount = 0 ∧
      applyAlloc prog m = some physProg ∧
      evalProg physProg args = evalProg prog args := by
  unfold checkValidAlloc at hvalid
  simp only [Bool.and_eq_true, nat_beq_true_iff, Nat.ble_eq] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨⟨hspill, _⟩, _⟩, hretSome⟩, hmapped⟩, hparams⟩, hbody⟩
  rcases bindParams_agree_sound m prog.params (checkBodyStepsFast m prog.body [prog.retReg]).2 hmapped args hparams
    with ⟨pParams, hpParams, hagree0⟩
  rcases body_steps_agree_sound m prog.body [prog.retReg] hbody hagree0
    with ⟨pBody, hpBody, hagreeF⟩
  cases hret : m.lookup prog.retReg with
  | none => rw [hret] at hretSome; cases hretSome
  | some pRet =>
    refine ⟨{ params := pParams, body := pBody, retReg := pRet }, hspill, ?_, ?_⟩
    · unfold applyAlloc; rw [hpParams, hpBody, hret]
    · rcases hagreeF prog.retReg (.head _) with ⟨pv, hpv, heq⟩
      rw [hret] at hpv; injection hpv with hsame
      rw [← hsame] at heq
      exact heq

private theorem execPTXInsns_append (xs ys : List PTXInsn) (st : PTXState) :
    execPTXInsns (xs ++ ys) st = execPTXInsns ys (execPTXInsns xs st) := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => exact ih (execPTXInsn x st)

/-- **Tier-1 Instruction-Level PTX Lowering Soundness (`lowerTier1InsnPTX_sound`)**:
    Every single one of the 19 Tier-1 `HoloIR` instructions (12 original + 7 signed `.s32` arith ops)
    lowers to exact `PTXInsn` operational semantics across all general-purpose registers `q ≠ %r31`. -/
theorem lowerTier1InsnPTX_sound (insn : Insn PReg) (st : PTXState) (stIR : PReg → UInt32)
    (_hd : insn.defReg ≠ ptxScratchReg)
    (hu : ∀ u ∈ insn.usedRegs, u ≠ ptxScratchReg)
    (hagree : ∀ r : PReg, r ≠ ptxScratchReg → st.regs r = stIR r) :
    ∀ q : PReg, q ≠ ptxScratchReg →
      (execPTXInsns (lowerInsnPTX insn) st).regs q = evalInsn insn stIR q := by
  intro q hq
  cases insn with
  | constU32 d imm =>
    dsimp only [lowerInsnPTX, execPTXInsns, execPTXInsn, evalInsn, evalInsnRhs, Insn.defReg, writeReg]
    if hqd : q = d then simp [hqd] else simp [hqd, hagree q hq]
  | mov d s =>
    have hs := hagree s (hu s (.head _))
    dsimp only [lowerInsnPTX, execPTXInsns, execPTXInsn, evalInsn, evalInsnRhs, Insn.defReg, writeReg]
    if hqd : q = d then simp [hqd, hs] else simp [hqd, hagree q hq]
  | and32 d l r =>
    have hl := hagree l (hu l (.head _))
    have hr := hagree r (hu r (.tail _ (.head _)))
    dsimp only [lowerInsnPTX, execPTXInsns, execPTXInsn, evalInsn, evalInsnRhs, Insn.defReg, writeReg]
    if hqd : q = d then simp [hqd, hl, hr] else simp [hqd, hagree q hq]
  | or32 d l r =>
    have hl := hagree l (hu l (.head _))
    have hr := hagree r (hu r (.tail _ (.head _)))
    dsimp only [lowerInsnPTX, execPTXInsns, execPTXInsn, evalInsn, evalInsnRhs, Insn.defReg, writeReg]
    if hqd : q = d then simp [hqd, hl, hr] else simp [hqd, hagree q hq]
  | xor32 d l r =>
    have hl := hagree l (hu l (.head _))
    have hr := hagree r (hu r (.tail _ (.head _)))
    dsimp only [lowerInsnPTX, execPTXInsns, execPTXInsn, evalInsn, evalInsnRhs, Insn.defReg, writeReg]
    if hqd : q = d then simp [hqd, hl, hr] else simp [hqd, hagree q hq]
  | shlImm d s sh =>
    have hs := hagree s (hu s (.head _))
    dsimp only [lowerInsnPTX, execPTXInsns, execPTXInsn, evalInsn, evalInsnRhs, Insn.defReg, writeReg]
    if hqd : q = d then simp [hqd, hs] else simp [hqd, hagree q hq]
  | shrImm d s sh =>
    have hs := hagree s (hu s (.head _))
    dsimp only [lowerInsnPTX, execPTXInsns, execPTXInsn, evalInsn, evalInsnRhs, Insn.defReg, writeReg]
    if hqd : q = d then simp [hqd, hs] else simp [hqd, hagree q hq]
  | shlReg d l r =>
    have hl_ne : l ≠ ptxScratchReg := hu l (.head _)
    have hl := hagree l hl_ne
    have hr := hagree r (hu r (.tail _ (.head _)))
    dsimp only [lowerInsnPTX, execPTXInsns, execPTXInsn, evalInsn, evalInsnRhs, Insn.defReg, writeReg]
    if hqd : q = d then simp [hqd, hl_ne, hl, hr] else simp [hqd, hq, hagree q hq]
  | lop3 imm8 d a b c =>
    have ha := hagree a (hu a (.head _))
    have hb := hagree b (hu b (.tail _ (.head _)))
    have hc := hagree c (hu c (.tail _ (.tail _ (.head _))))
    dsimp only [lowerInsnPTX, execPTXInsns, execPTXInsn, evalInsn, evalInsnRhs, Insn.defReg, writeReg]
    if hqd : q = d then simp [hqd, ha, hb, hc] else simp [hqd, hagree q hq]
  | popc d s =>
    have hs := hagree s (hu s (.head _))
    dsimp only [lowerInsnPTX, execPTXInsns, execPTXInsn, evalInsn, evalInsnRhs, Insn.defReg, writeReg]
    if hqd : q = d then simp [hqd, hs] else simp [hqd, hagree q hq]
  | cmpEq d l r =>
    have hl := hagree l (hu l (.head _))
    have hr := hagree r (hu r (.tail _ (.head _)))
    dsimp only [lowerInsnPTX, execPTXInsns, execPTXInsn, evalInsn, evalInsnRhs, Insn.defReg, writeReg]
    if hqd : q = d then simp only [hqd, ↓reduceIte, hl, hr] else simp only [hqd, ↓reduceIte, hagree q hq]
  | selp d c t f =>
    have hc := hagree c (hu c (.head _))
    have ht := hagree t (hu t (.tail _ (.head _)))
    have hf := hagree f (hu f (.tail _ (.tail _ (.head _))))
    dsimp only [lowerInsnPTX, execPTXInsns, execPTXInsn, evalInsn, evalInsnRhs, Insn.defReg, writeReg]
    if hqd : q = d then simp only [hqd, ↓reduceIte, hc, ht, hf] else simp only [hqd, ↓reduceIte, hagree q hq]
  | addS32 d l r =>
    have hl := hagree l (hu l (.head _))
    have hr := hagree r (hu r (.tail _ (.head _)))
    dsimp only [lowerInsnPTX, execPTXInsns, execPTXInsn, evalInsn, evalInsnRhs, Insn.defReg, writeReg]
    if hqd : q = d then simp [hqd, hl, hr] else simp [hqd, hagree q hq]
  | subS32 d l r =>
    have hl := hagree l (hu l (.head _))
    have hr := hagree r (hu r (.tail _ (.head _)))
    dsimp only [lowerInsnPTX, execPTXInsns, execPTXInsn, evalInsn, evalInsnRhs, Insn.defReg, writeReg]
    if hqd : q = d then simp [hqd, hl, hr] else simp [hqd, hagree q hq]
  | mulLoS32 d l r =>
    have hl := hagree l (hu l (.head _))
    have hr := hagree r (hu r (.tail _ (.head _)))
    dsimp only [lowerInsnPTX, execPTXInsns, execPTXInsn, evalInsn, evalInsnRhs, Insn.defReg, writeReg]
    if hqd : q = d then simp [hqd, hl, hr] else simp [hqd, hagree q hq]
  | shrS32Imm d s sh =>
    have hs := hagree s (hu s (.head _))
    dsimp only [lowerInsnPTX, execPTXInsns, execPTXInsn, evalInsn, evalInsnRhs, Insn.defReg, writeReg]
    if hqd : q = d then simp [hqd, hs] else simp [hqd, hagree q hq]
  | minS32 d l r =>
    have hl := hagree l (hu l (.head _))
    have hr := hagree r (hu r (.tail _ (.head _)))
    dsimp only [lowerInsnPTX, execPTXInsns, execPTXInsn, evalInsn, evalInsnRhs, Insn.defReg, writeReg]
    if hqd : q = d then simp [hqd, hl, hr] else simp [hqd, hagree q hq]
  | maxS32 d l r =>
    have hl := hagree l (hu l (.head _))
    have hr := hagree r (hu r (.tail _ (.head _)))
    dsimp only [lowerInsnPTX, execPTXInsns, execPTXInsn, evalInsn, evalInsnRhs, Insn.defReg, writeReg]
    if hqd : q = d then simp [hqd, hl, hr] else simp [hqd, hagree q hq]
  | cmpLtS32 d l r =>
    have hl := hagree l (hu l (.head _))
    have hr := hagree r (hu r (.tail _ (.head _)))
    dsimp only [lowerInsnPTX, execPTXInsns, execPTXInsn, evalInsn, evalInsnRhs, Insn.defReg, writeReg]
    if hqd : q = d then simp only [hqd, ↓reduceIte, hl, hr] else simp only [hqd, ↓reduceIte, hagree q hq]

private theorem lowerInsnsPTX_sound (body : List (Insn PReg)) (st : PTXState) (stIR : PReg → UInt32)
    (hno31 : ∀ pi ∈ body, pi.defReg ≠ ptxScratchReg ∧ ∀ u ∈ pi.usedRegs, u ≠ ptxScratchReg)
    (hagree : ∀ r : PReg, r ≠ ptxScratchReg → st.regs r = stIR r) :
    ∀ q : PReg, q ≠ ptxScratchReg →
      (execPTXInsns (lowerInsnsPTX body) st).regs q = evalInsns body stIR q := by
  induction body generalizing st stIR with
  | nil => exact hagree
  | cons i is ih =>
    unfold lowerInsnsPTX evalInsns
    rcases hno31 i (.head _) with ⟨hd, hu⟩
    have hstep := lowerTier1InsnPTX_sound i st stIR hd hu hagree
    intro q hq
    rw [execPTXInsns_append]
    exact ih (execPTXInsns (lowerInsnPTX i) st) (evalInsn i stIR) (fun pi hpi => hno31 pi (.tail _ hpi)) hstep q hq

/-- **THEOREM (Tier-1 End-to-End `HoloIR -> RegAlloc -> PTX` Soundness)**:
    Verified zero-spill compilation from extended Tier-1 `HoloProg VReg` to `PTXState`
    preserves exact bit-level semantics (`0` `Classical.choice`, `0` `sorry`). -/
theorem compileTier1ToPTX_end_to_end_sound (prog : HoloProg VReg) (m : AllocMap) (args : List UInt32)
    (hvalid : checkValidAlloc prog m = true) :
    ∃ physProg,
      m.spillCount = 0 ∧
      applyAlloc prog m = some physProg ∧
      evalPTXProg physProg args = evalProg prog args := by
  have hbudget : checkBudget m.maxRegs m.physOf = true := by
    unfold checkValidAlloc at hvalid
    simp only [Bool.and_eq_true] at hvalid
    exact hvalid.1.1.1.1.2
  rcases checkValidAlloc_sound prog m args hvalid with ⟨physProg, hspill, happ, heval⟩
  refine ⟨physProg, hspill, happ, ?_⟩
  have happ' := happ
  unfold applyAlloc at happ'
  cases hpP : applyAllocParams m prog.params <;> cases hpB : applyAllocInsns m prog.body <;>
    cases hpR : m.lookup prog.retReg <;> rw [hpP, hpB, hpR] at happ' <;> try contradiction
  rename_i pParams pBody pRet
  injection happ' with hphys
  have hbody_no31 := applyAllocInsns_noScratch hbudget hpB
  have hret_no31 := checkBudget_lookup_ne_scratch hbudget prog.retReg pRet hpR
  rw [← hphys] at heval ⊢
  change (execPTXInsns (lowerInsnsPTX pBody) { regs := bindParams pParams args, p0 := false }).regs pRet =
    evalProg prog args
  rw [lowerInsnsPTX_sound pBody { regs := bindParams pParams args, p0 := false }
        (bindParams pParams args) hbody_no31 (fun _ _ => rfl) pRet hret_no31]
  exact heval

/-! ### Certified Tier-1 Reference Kernels & Exact-Cliff Compilation Theorems -/

/-- Tier-1 `HoloIR` kernel: exact clamped affine quantization `clamp((x * mult + bias) >> sh, lo, hi)`.
    Parameters: `v0 = x, v1 = mult, v2 = bias, v3 = lo, v4 = hi`; immediate shift `sh`. -/
def quantScaleShiftIR (sh : UInt32) : HoloProg VReg where
  params := [0, 1, 2, 3, 4]
  body := [
    .mulLoS32 5 0 1,      -- v5 := x * mult
    .addS32   6 5 2,      -- v6 := v5 + bias
    .shrS32Imm 7 6 sh,    -- v7 := v6 >>>s sh
    .maxS32   8 7 3,      -- v8 := max(v7, lo)
    .minS32   9 8 4       -- v9 := min(v8, hi)
  ]
  retReg := 9

/-- Zero-spill 6-register physical allocation for `quantScaleShiftIR` (`%r0..%r5`, `0` spills!). -/
def quantScaleShiftAlloc : AllocMap where
  physOf := [
    (0, ⟨0, by decide⟩),
    (1, ⟨1, by decide⟩),
    (2, ⟨2, by decide⟩),
    (3, ⟨3, by decide⟩),
    (4, ⟨4, by decide⟩),
    (5, ⟨5, by decide⟩),
    (6, ⟨5, by decide⟩),
    (7, ⟨5, by decide⟩),
    (8, ⟨5, by decide⟩),
    (9, ⟨5, by decide⟩)
  ]
  spillCount := 0
  maxRegs := 6

/-- Physical compiled `quantScaleShift` kernel (`sh` immediate). -/
def quantScaleShiftPhys (sh : UInt32) : HoloProg PReg where
  params := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]
  body := [
    .mulLoS32 ⟨5, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩,
    .addS32   ⟨5, by decide⟩ ⟨5, by decide⟩ ⟨2, by decide⟩,
    .shrS32Imm ⟨5, by decide⟩ ⟨5, by decide⟩ sh,
    .maxS32   ⟨5, by decide⟩ ⟨5, by decide⟩ ⟨3, by decide⟩,
    .minS32   ⟨5, by decide⟩ ⟨5, by decide⟩ ⟨4, by decide⟩
  ]
  retReg := ⟨5, by decide⟩

/-- Backward-compatibility witness: original `Moissanite-Labs/holoemit` `a16FoldedParityIR` kernel. -/
def a16FoldedParityIR : HoloProg VReg where
  params := [0]
  body := [
    .shrImm   1 0 1,
    .shrImm   2 0 2,
    .shrImm   3 0 3,
    .lop3 0x96 4 1 2 3,
    .constU32 5 1,
    .and32    6 4 5
  ]
  retReg := 6

def a16FoldedParityAlloc : AllocMap where
  physOf := [
    (0, ⟨0, by decide⟩), (1, ⟨1, by decide⟩), (2, ⟨2, by decide⟩),
    (3, ⟨3, by decide⟩), (4, ⟨1, by decide⟩), (5, ⟨2, by decide⟩), (6, ⟨1, by decide⟩)
  ]
  spillCount := 0
  maxRegs := 4

/-- Physical compiled `a16FoldedParity` kernel (certified via `a16FoldedParity_applyAlloc` + `a16FoldedParity_PTX_exact`). -/
def a16FoldedParityPhys : HoloProg PReg where
  params := [⟨0, by decide⟩]
  body := [
    .shrImm ⟨1, by decide⟩ ⟨0, by decide⟩ 1,
    .shrImm ⟨2, by decide⟩ ⟨0, by decide⟩ 2,
    .shrImm ⟨3, by decide⟩ ⟨0, by decide⟩ 3,
    .lop3 0x96 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩,
    .constU32 ⟨2, by decide⟩ 1,
    .and32 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
  ]
  retReg := ⟨1, by decide⟩

/-- Exact mathematical folded upper-3-bit parity specification matching `A_16` SECDED parity. -/
def foldedUpperParitySpec (w : UInt32) : UInt32 :=
  ((w >>> 1) ^^^ (w >>> 2) ^^^ (w >>> 3)) &&& 1

/-- Exact Tier-1 emitted prologue/epilogue execution model starting from ARBITRARY uninitialized
    hardware register state `initRegs` and predicate `initP0`:
    1. Zero-initialize all non-param `%r0..%r30` (`mov.u32 %rK, 0;`),
    2. Load parameters in order (`ld.param.u32 %rP_i, [param_i];`),
    3. Execute `lowerInsnsPTX prog.body`,
    4. Store `prog.retReg` to `[out_ptr]`. -/
def tier1ZeroInitRegs (params : List PReg) : List PReg :=
  ((List.range 31).filter (fun k => !params.any (fun p => Nat.beq p.val k))).filterMap fun k =>
    if hk : k < 32 then some ⟨k, hk⟩ else none

def tier1ZeroInitInsns (params : List PReg) : List PTXInsn :=
  (tier1ZeroInitRegs params).map fun k => .movU32Imm k 0

def tier1ParamLoadInsns : List PReg → List UInt32 → List PTXInsn
  | [], _ => []
  | p :: ps, [] => .movU32Imm p 0 :: tier1ParamLoadInsns ps []
  | p :: ps, v :: vs => .movU32Imm p v :: tier1ParamLoadInsns ps vs

def execTier1KernelWrapper (prog : HoloProg PReg) (args : List UInt32)
    (initRegs : PReg → UInt32) (initP0 : Bool) : UInt32 :=
  let st0 : PTXState := { regs := initRegs, p0 := initP0 }
  let st1 := execPTXInsns (tier1ZeroInitInsns prog.params) st0
  let st2 := execPTXInsns (tier1ParamLoadInsns prog.params args) st1
  let stF := execPTXInsns (lowerInsnsPTX prog.body) st2
  stF.regs prog.retReg

theorem quantScaleShiftAlloc_valid (sh : UInt32) :
    checkValidAlloc (quantScaleShiftIR sh) quantScaleShiftAlloc = true := by
  dsimp [quantScaleShiftIR, quantScaleShiftAlloc, checkValidAlloc, checkBodyStepsFast,
         applyAllocInsn, AllocMap.lookup, lookupPhysPairs, checkNonInterfere,
         liveBeforeInsn, insertManyLive, insertLive, eraseLive, containsVReg,
         Insn.usedRegs, Insn.defReg, checkBudget, checkAllMapped, checkParamInjective]
  decide

theorem quantScaleShift_applyAlloc (sh : UInt32) :
    applyAlloc (quantScaleShiftIR sh) quantScaleShiftAlloc = some (quantScaleShiftPhys sh) := by
  dsimp only [quantScaleShiftIR, quantScaleShiftAlloc, quantScaleShiftPhys, applyAlloc,
              applyAllocParams, applyAllocInsns, applyAllocInsn, AllocMap.lookup, lookupPhysPairs]
  rfl

theorem eval_quantScaleShiftIR_eq_hw (sh x mult bias lo hi : UInt32) :
    evalProg (quantScaleShiftIR sh) [x, mult, bias, lo, hi] =
      quantScaleShiftHW x mult bias sh lo hi := by
  dsimp only [evalProg, quantScaleShiftIR, quantScaleShiftHW, clampS32, evalInsns, evalInsn,
              evalInsnRhs, Insn.defReg, bindParams, writeReg]
  rfl

/-- **Tier-1 End-to-End Exact Quant Scale-Shift PTX Soundness Theorem**:
    For ANY shift `sh` (with true PTX clamp-to-32 semantics) and ANY inputs `(x, mult, bias, lo, hi)`
    satisfying the exact-cliff no-overflow preconditions, executing the zero-spill compiled PTX
    program `quantScaleShiftPhys sh` produces the exact mathematical clamped affine quantization! -/
theorem quantScaleShift_PTX_end_to_end_exact (sh x mult bias lo hi : UInt32)
    (hmul : inS32 (toS32 x * toS32 mult))
    (hadd : inS32 (toS32 x * toS32 mult + toS32 bias)) :
    toS32 (evalPTXProg (quantScaleShiftPhys sh) [x, mult, bias, lo, hi]) =
      quantScaleShiftInt (toS32 x) (toS32 mult) (toS32 bias) sh.toNat (toS32 lo) (toS32 hi) := by
  rcases compileTier1ToPTX_end_to_end_sound (quantScaleShiftIR sh) quantScaleShiftAlloc
      [x, mult, bias, lo, hi] (quantScaleShiftAlloc_valid sh) with ⟨phys, _, happ, heval⟩
  rw [quantScaleShift_applyAlloc sh] at happ
  injection happ with hphys
  rw [← hphys] at heval
  rw [heval, eval_quantScaleShiftIR_eq_hw]
  exact quantScaleShiftHW_exact x mult bias sh lo hi hmul hadd

/-- Concrete INT8 quantization output bound on compiled PTX (`lo = -128`, `hi = 127`). -/
theorem quantScaleShift_PTX_int8_bounds (sh x mult bias : UInt32)
    (hmul : inS32 (toS32 x * toS32 mult))
    (hadd : inS32 (toS32 x * toS32 mult + toS32 bias)) :
    (-128 : Int) ≤ toS32 (evalPTXProg (quantScaleShiftPhys sh) [x, mult, bias, ofS32 (-128), ofS32 127]) ∧
    toS32 (evalPTXProg (quantScaleShiftPhys sh) [x, mult, bias, ofS32 (-128), ofS32 127]) ≤ 127 := by
  rw [quantScaleShift_PTX_end_to_end_exact sh x mult bias (ofS32 (-128)) (ofS32 127) hmul hadd]
  have hlo : toS32 (ofS32 (-128)) = -128 := toS32_ofS32_exact (-128) ⟨by decide, by decide⟩
  have hhi : toS32 (ofS32 127) = 127 := toS32_ofS32_exact 127 ⟨by decide, by decide⟩
  rw [hlo, hhi]
  exact clampInt_bounds _ (-128) 127 (by decide)

/-- Exact 3-way XOR equivalence for `lop3.b32` with LUT immediate `0x96 = 150`. -/
theorem evalLop3_0x96_eq_xor3 (a b c : UInt32) :
    evalLop3 0x96 a b c = a ^^^ b ^^^ c := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold evalLop3 mintermMask u8Eq
  change (((0#32 &&& ~~~a.toBitVec &&& ~~~b.toBitVec &&& ~~~c.toBitVec) |||
    (0xFFFFFFFF#32 &&& ~~~a.toBitVec &&& ~~~b.toBitVec &&& c.toBitVec) |||
    (0xFFFFFFFF#32 &&& ~~~a.toBitVec &&& b.toBitVec &&& ~~~c.toBitVec) |||
    (0#32 &&& ~~~a.toBitVec &&& b.toBitVec &&& c.toBitVec) |||
    (0xFFFFFFFF#32 &&& a.toBitVec &&& ~~~b.toBitVec &&& ~~~c.toBitVec) |||
    (0#32 &&& a.toBitVec &&& ~~~b.toBitVec &&& c.toBitVec) |||
    (0#32 &&& a.toBitVec &&& b.toBitVec &&& ~~~c.toBitVec) |||
    (0xFFFFFFFF#32 &&& a.toBitVec &&& b.toBitVec &&& c.toBitVec)).getLsbD i =
    (a.toBitVec ^^^ b.toBitVec ^^^ c.toBitVec).getLsbD i)
  have hzero : (0#32).getLsbD i = false := by
    simp [BitVec.getLsbD]
  have hall : (0xFFFFFFFF#32).getLsbD i = true := by
    simp only [BitVec.getLsbD]
    match i, hi with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
    | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
    | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl
    | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl | 15, _ => rfl
    | 16, _ => rfl | 17, _ => rfl | 18, _ => rfl | 19, _ => rfl
    | 20, _ => rfl | 21, _ => rfl | 22, _ => rfl | 23, _ => rfl
    | 24, _ => rfl | 25, _ => rfl | 26, _ => rfl | 27, _ => rfl
    | 28, _ => rfl | 29, _ => rfl | 30, _ => rfl | 31, _ => rfl
    | _ + 32, h => omega
  have hnot : ∀ x : BitVec 32, (~~~x).getLsbD i = !(x.getLsbD i) := by
    intro x
    have h1 : ~~~x = 0xFFFFFFFF#32 ^^^ x := rfl
    rw [h1, BitVec.getLsbD_xor, hall]
    cases x.getLsbD i <;> rfl
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, hnot, hzero, hall]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> rfl

/-- Backward-compatibility theorem: original `a16FoldedParityIR` compiles soundly with 0 spills in Tier-1! -/
theorem a16FoldedParity_tier1_compat_valid :
    checkValidAlloc a16FoldedParityIR a16FoldedParityAlloc = true := by
  decide

/-- Certified register-allocation witness tying `a16FoldedParityIR` to emitted `a16FoldedParityPhys`. -/
theorem a16FoldedParity_applyAlloc :
    applyAlloc a16FoldedParityIR a16FoldedParityAlloc = some a16FoldedParityPhys := by
  dsimp only [a16FoldedParityIR, a16FoldedParityAlloc, a16FoldedParityPhys, applyAlloc,
              applyAllocParams, applyAllocInsns, applyAllocInsn, AllocMap.lookup, lookupPhysPairs]
  rfl

/-- **Tier-1 End-to-End `a16FoldedParityPhys` PTX Soundness Theorem**:
    For ANY 32-bit word `w`, executing compiled `a16FoldedParityPhys` computes exact `foldedUpperParitySpec w`. -/
theorem a16FoldedParity_PTX_exact (w : UInt32) :
    evalPTXProg a16FoldedParityPhys [w] = foldedUpperParitySpec w := by
  rcases compileTier1ToPTX_end_to_end_sound a16FoldedParityIR a16FoldedParityAlloc
      [w] a16FoldedParity_tier1_compat_valid with ⟨phys, _, happ, heval⟩
  rw [a16FoldedParity_applyAlloc] at happ
  injection happ with hphys
  rw [← hphys] at heval
  rw [heval]
  dsimp only [evalProg, a16FoldedParityIR, evalInsns, evalInsn, evalInsnRhs, Insn.defReg,
              bindParams, writeReg, shrU32, foldedUpperParitySpec]
  have h1 : (1 : UInt32).toNat < 32 := by decide
  have h2 : (2 : UInt32).toNat < 32 := by decide
  have h3 : (3 : UInt32).toNat < 32 := by decide
  simp only [h1, h2, h3, ↓reduceIte]
  rw [evalLop3_0x96_eq_xor3]
  rfl

private def containsPReg (r : PReg) : List PReg → Bool
  | [] => false
  | x :: xs => Nat.beq r.val x.val || containsPReg r xs

private theorem execPTXInsns_movZeros (ks : List PReg) (st : PTXState) (r : PReg) :
    (execPTXInsns (ks.map fun k => PTXInsn.movU32Imm k 0) st).regs r =
      if containsPReg r ks then 0 else st.regs r := by
  induction ks generalizing st with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, execPTXInsns, execPTXInsn, ih, containsPReg]
    if hc : containsPReg r ks = true then
      simp [hc]
    else
      have hcf : containsPReg r ks = false := by
        cases h : containsPReg r ks with
        | false => rfl
        | true => exact absurd h hc
      simp only [hcf, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      dsimp only [writeReg]
      if hrk : r = k then
        have hbeq : Nat.beq k.val k.val = true := Nat.beq_refl _
        simp only [hrk, hbeq, ↓reduceIte]
      else
        have hbeq : Nat.beq r.val k.val = false := by
          cases hb : Nat.beq r.val k.val with
          | false => rfl
          | true => exact absurd (Fin.ext (Nat.eq_of_beq_eq_true hb)) hrk
        simp only [hrk, hbeq, Bool.false_eq_true, ↓reduceIte]

private theorem eval_wrapper_of_prologue_eq (prog : HoloProg PReg) (args : List UInt32)
    (initRegs : PReg → UInt32) (initP0 : Bool)
    (hno31 : ∀ pi ∈ prog.body, pi.defReg ≠ ptxScratchReg ∧ ∀ u ∈ pi.usedRegs, u ≠ ptxScratchReg)
    (hret : prog.retReg ≠ ptxScratchReg)
    (hpro : ∀ r : PReg, r ≠ ptxScratchReg →
      (execPTXInsns (tier1ParamLoadInsns prog.params args)
        (execPTXInsns (tier1ZeroInitInsns prog.params) { regs := initRegs, p0 := initP0 })).regs r =
      bindParams prog.params args r) :
    execTier1KernelWrapper prog args initRegs initP0 = evalPTXProg prog args := by
  unfold execTier1KernelWrapper evalPTXProg
  have h1 := lowerInsnsPTX_sound prog.body
    (execPTXInsns (tier1ParamLoadInsns prog.params args)
      (execPTXInsns (tier1ZeroInitInsns prog.params) { regs := initRegs, p0 := initP0 }))
    (bindParams prog.params args) hno31 hpro prog.retReg hret
  have h2 := lowerInsnsPTX_sound prog.body
    { regs := bindParams prog.params args, p0 := false }
    (bindParams prog.params args) hno31 (fun _ _ => rfl) prog.retReg hret
  rw [h1, h2]

private theorem mem_quant_zeroRegs :
    ∀ r : Fin 32, (5 ≤ r.val ∧ r.val < 31) →
      containsPReg r (tier1ZeroInitRegs [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]) = true := by
  decide

private theorem mem_a16_zeroRegs :
    ∀ r : Fin 32, (1 ≤ r.val ∧ r.val < 31) →
      containsPReg r (tier1ZeroInitRegs [⟨0, by decide⟩]) = true := by
  decide

/-- **Tier-1 Prologue/Epilogue Wrapper Soundness (`quantScaleShiftPhys`)**:
    Starting from ANY arbitrary uninitialized register file `initRegs` and predicate `initP0`,
    the emitted zero-init + param-load prologue + lowered body + store epilogue equals `evalPTXProg`! -/
theorem tier1_wrapper_sound_quantScaleShift (sh x mult bias lo hi : UInt32)
    (initRegs : PReg → UInt32) (initP0 : Bool) :
    execTier1KernelWrapper (quantScaleShiftPhys sh) [x, mult, bias, lo, hi] initRegs initP0 =
      evalPTXProg (quantScaleShiftPhys sh) [x, mult, bias, lo, hi] := by
  apply eval_wrapper_of_prologue_eq
  · intro pi hpi
    simp only [quantScaleShiftPhys, List.mem_cons, List.not_mem_nil, or_false] at hpi
    rcases hpi with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, fun u hu => ?_⟩
      simp only [Insn.usedRegs, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> decide
    · refine ⟨by decide, fun u hu => ?_⟩
      simp only [Insn.usedRegs, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> decide
    · refine ⟨by dsimp only [Insn.defReg]; decide, fun u hu => ?_⟩
      simp only [Insn.usedRegs, List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu; decide
    · refine ⟨by decide, fun u hu => ?_⟩
      simp only [Insn.usedRegs, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> decide
    · refine ⟨by decide, fun u hu => ?_⟩
      simp only [Insn.usedRegs, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> decide
  · dsimp only [quantScaleShiftPhys]; decide
  · intro r hr31
    dsimp only [quantScaleShiftPhys, tier1ParamLoadInsns, tier1ZeroInitInsns, execPTXInsns, execPTXInsn,
                bindParams, writeReg]
    if h4 : r = ⟨4, by decide⟩ then simp [h4]
    else if h3 : r = ⟨3, by decide⟩ then simp [h3]
    else if h2 : r = ⟨2, by decide⟩ then simp [h2]
    else if h1 : r = ⟨1, by decide⟩ then simp [h1]
    else if h0 : r = ⟨0, by decide⟩ then simp [h0]
    else
      simp only [h4, h3, h2, h1, h0, ↓reduceIte]
      rw [execPTXInsns_movZeros]
      have hne0 : r.val ≠ 0 := fun h => h0 (Fin.ext h)
      have hne1 : r.val ≠ 1 := fun h => h1 (Fin.ext h)
      have hne2 : r.val ≠ 2 := fun h => h2 (Fin.ext h)
      have hne3 : r.val ≠ 3 := fun h => h3 (Fin.ext h)
      have hne4 : r.val ≠ 4 := fun h => h4 (Fin.ext h)
      have hne31 : r.val ≠ 31 := fun h => hr31 (Fin.ext h)
      have hlt32 : r.val < 32 := r.isLt
      have hmem := mem_quant_zeroRegs r ⟨by omega, by omega⟩
      simp only [hmem, ↓reduceIte]

/-- **Tier-1 Prologue/Epilogue Wrapper Soundness (`a16FoldedParityPhys`)**:
    Starting from ANY arbitrary uninitialized register file `initRegs` and predicate `initP0`,
    the emitted prologue + lowered body + store epilogue computes exact `foldedUpperParitySpec w`! -/
theorem tier1_wrapper_sound_a16FoldedParity (w : UInt32)
    (initRegs : PReg → UInt32) (initP0 : Bool) :
    execTier1KernelWrapper a16FoldedParityPhys [w] initRegs initP0 = foldedUpperParitySpec w := by
  have hwrap : execTier1KernelWrapper a16FoldedParityPhys [w] initRegs initP0 =
      evalPTXProg a16FoldedParityPhys [w] := by
    apply eval_wrapper_of_prologue_eq
    · intro pi hpi
      simp only [a16FoldedParityPhys, List.mem_cons, List.not_mem_nil, or_false] at hpi
      rcases hpi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨by decide, fun u hu => ?_⟩
      · simp only [Insn.usedRegs, List.mem_cons, List.not_mem_nil, or_false] at hu; subst hu; decide
      · simp only [Insn.usedRegs, List.mem_cons, List.not_mem_nil, or_false] at hu; subst hu; decide
      · simp only [Insn.usedRegs, List.mem_cons, List.not_mem_nil, or_false] at hu; subst hu; decide
      · simp only [Insn.usedRegs, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl <;> decide
      · simp only [Insn.usedRegs, List.not_mem_nil] at hu
      · simp only [Insn.usedRegs, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> decide
    · decide
    · intro r hr31
      dsimp only [a16FoldedParityPhys, tier1ParamLoadInsns, tier1ZeroInitInsns, execPTXInsns, execPTXInsn,
                  bindParams, writeReg]
      if h0 : r = ⟨0, by decide⟩ then
        simp [h0]
      else
        simp only [h0, ↓reduceIte]
        rw [execPTXInsns_movZeros]
        have hne0 : r.val ≠ 0 := fun h => h0 (Fin.ext h)
        have hne31 : r.val ≠ 31 := fun h => hr31 (Fin.ext h)
        have hlt32 : r.val < 32 := r.isLt
        have hmem := mem_a16_zeroRegs r ⟨by omega, by omega⟩
        simp only [hmem, ↓reduceIte]
  rw [hwrap]
  exact a16FoldedParity_PTX_exact w

end HoloEmitLift
