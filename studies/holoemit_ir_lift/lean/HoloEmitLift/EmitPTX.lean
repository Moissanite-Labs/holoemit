/-
  HoloEmitLift/EmitPTX.lean

  Real NVIDIA PTX 8.5/8.7 (`sm_90` Hopper / `sm_120` Blackwell) Text Emitter &
  Universal Zero-Axiom Token-Stream Printer-Parser Roundtrip for ALL Tier-1
  (`21` `PTXInsn` constructors) and Tier-2 (`10` `WarpPTXInsn` constructors)
  instructions.

  Volta+/Hopper/Blackwell Hardware-Sound Emission:
  - Inductive `PTXTarget` enum (`sm90` -> PTX `8.5`, `sm120` -> PTX `8.7`),
    ensuring 100% of constants across `HoloEmitLift.*` have `0` `Classical.choice`.
  - Exact `.reqntid` on every `.entry` (`1, 1, 1` for Tier-1 scalar kernels;
    `32, 1, 1` for 1-warp `H_4..H_32`; `64, 1, 1` for 2-warp `U_64`).
  - Explicit `membermask` emitted from `WarpPTXInsn.shflSyncBflyB32` (`0xffffffff`
    over full 32-lane active warps) paired with `%p1 = (%tid.x < 2^k)` guards on
    both `@%p1 ld.global.u32` and `@%p1 st.global.u32` (zero OOB global accesses).

  Pure-Init Lean 4.36.0: zero Mathlib, zero `Std`, zero `Classical.choice`, zero `sorry`.
-/

import HoloEmitLift.WarpPTX

namespace HoloEmitLift

/-- Typed NVIDIA PTX target architecture (`0`-choice inductive enum). -/
inductive PTXTarget where
  | sm90
  | sm120
  deriving Repr, DecidableEq

/-- Canonical `.target` directive string for `PTXTarget`. -/
def PTXTarget.archStr : PTXTarget → String
  | .sm90  => "sm_90"
  | .sm120 => "sm_120"

/-- Minimum PTX ISA version supporting `target` (`8.5` for Hopper `sm_90`, `8.7` for Blackwell `sm_120`). -/
def PTXTarget.ptxVersion : PTXTarget → String
  | .sm90  => "8.5"
  | .sm120 => "8.7"

private def ptxReg (r : PReg) : String :=
  s!"%r{r.val}"

private def hexDigit (n : Nat) : String :=
  match n with
  | 0  => "0" | 1  => "1" | 2  => "2" | 3  => "3"
  | 4  => "4" | 5  => "5" | 6  => "6" | 7  => "7"
  | 8  => "8" | 9  => "9" | 10 => "a" | 11 => "b"
  | 12 => "c" | 13 => "d" | 14 => "e" | _  => "f"

private def hexU32 (v : UInt32) : String :=
  let n := v.toNat
  "0x" ++
  hexDigit ((n / 268435456) % 16) ++
  hexDigit ((n / 16777216) % 16) ++
  hexDigit ((n / 1048576) % 16) ++
  hexDigit ((n / 65536) % 16) ++
  hexDigit ((n / 4096) % 16) ++
  hexDigit ((n / 256) % 16) ++
  hexDigit ((n / 16) % 16) ++
  hexDigit (n % 16)

/-- Typed PTX instruction token stream mediating structured emission and parsing. -/
inductive PTXTok where
  | op      (mnemonic : String)
  | reg     (r : PReg)
  | imm32   (v : UInt32)
  | imm8    (v : UInt8)
  | pred0
  | tidX
  | smemSym
  deriving Repr, DecidableEq

/-- Canonical token encoding of every Tier-1 scalar `PTXInsn` (`21` constructors). -/
def emitTier1PTXToks : PTXInsn → List PTXTok
  | .movU32Imm d imm     => [.op "mov.u32.imm", .reg d, .imm32 imm]
  | .movU32 d s          => [.op "mov.u32", .reg d, .reg s]
  | .andB32 d l r        => [.op "and.b32", .reg d, .reg l, .reg r]
  | .orB32 d l r         => [.op "or.b32", .reg d, .reg l, .reg r]
  | .xorB32 d l r        => [.op "xor.b32", .reg d, .reg l, .reg r]
  | .shlB32Imm d s sh    => [.op "shl.b32.imm", .reg d, .reg s, .imm32 sh]
  | .shrU32Imm d s sh    => [.op "shr.u32.imm", .reg d, .reg s, .imm32 sh]
  | .shlB32Reg d l r     => [.op "shl.b32.reg", .reg d, .reg l, .reg r]
  | .lop3B32 imm d a b c => [.op "lop3.b32", .reg d, .reg a, .reg b, .reg c, .imm8 imm]
  | .popcB32 d s         => [.op "popc.b32", .reg d, .reg s]
  | .setpEqU32 l r       => [.op "setp.eq.u32", .pred0, .reg l, .reg r]
  | .setpNeU32 s imm     => [.op "setp.ne.u32", .pred0, .reg s, .imm32 imm]
  | .setpLtS32 l r       => [.op "setp.lt.s32", .pred0, .reg l, .reg r]
  | .selpB32 d t f       => [.op "selp.b32", .reg d, .reg t, .reg f, .pred0]
  | .selpB32Imm d t f    => [.op "selp.b32.imm", .reg d, .imm32 t, .imm32 f, .pred0]
  | .addS32 d l r        => [.op "add.s32", .reg d, .reg l, .reg r]
  | .subS32 d l r        => [.op "sub.s32", .reg d, .reg l, .reg r]
  | .mulLoS32 d l r      => [.op "mul.lo.s32", .reg d, .reg l, .reg r]
  | .shrS32Imm d s sh    => [.op "shr.s32", .reg d, .reg s, .imm32 sh]
  | .minS32 d l r        => [.op "min.s32", .reg d, .reg l, .reg r]
  | .maxS32 d l r        => [.op "max.s32", .reg d, .reg l, .reg r]

/-- Exact inverse parser on Tier-1 PTX token streams. -/
def parseTier1PTXToks : List PTXTok → Option PTXInsn
  | [.op "mov.u32.imm", .reg d, .imm32 imm]                     => some (.movU32Imm d imm)
  | [.op "mov.u32", .reg d, .reg s]                             => some (.movU32 d s)
  | [.op "and.b32", .reg d, .reg l, .reg r]                     => some (.andB32 d l r)
  | [.op "or.b32", .reg d, .reg l, .reg r]                      => some (.orB32 d l r)
  | [.op "xor.b32", .reg d, .reg l, .reg r]                     => some (.xorB32 d l r)
  | [.op "shl.b32.imm", .reg d, .reg s, .imm32 sh]              => some (.shlB32Imm d s sh)
  | [.op "shr.u32.imm", .reg d, .reg s, .imm32 sh]              => some (.shrU32Imm d s sh)
  | [.op "shl.b32.reg", .reg d, .reg l, .reg r]                 => some (.shlB32Reg d l r)
  | [.op "lop3.b32", .reg d, .reg a, .reg b, .reg c, .imm8 imm] => some (.lop3B32 imm d a b c)
  | [.op "popc.b32", .reg d, .reg s]                            => some (.popcB32 d s)
  | [.op "setp.eq.u32", .pred0, .reg l, .reg r]                 => some (.setpEqU32 l r)
  | [.op "setp.ne.u32", .pred0, .reg s, .imm32 imm]             => some (.setpNeU32 s imm)
  | [.op "setp.lt.s32", .pred0, .reg l, .reg r]                 => some (.setpLtS32 l r)
  | [.op "selp.b32", .reg d, .reg t, .reg f, .pred0]            => some (.selpB32 d t f)
  | [.op "selp.b32.imm", .reg d, .imm32 t, .imm32 f, .pred0]    => some (.selpB32Imm d t f)
  | [.op "add.s32", .reg d, .reg l, .reg r]                     => some (.addS32 d l r)
  | [.op "sub.s32", .reg d, .reg l, .reg r]                     => some (.subS32 d l r)
  | [.op "mul.lo.s32", .reg d, .reg l, .reg r]                  => some (.mulLoS32 d l r)
  | [.op "shr.s32", .reg d, .reg s, .imm32 sh]                  => some (.shrS32Imm d s sh)
  | [.op "min.s32", .reg d, .reg l, .reg r]                     => some (.minS32 d l r)
  | [.op "max.s32", .reg d, .reg l, .reg r]                     => some (.maxS32 d l r)
  | _                                                           => none

/-- Format a Tier-1 scalar `PTXInsn` into exact NVIDIA PTX 8.5/8.7 assembly syntax. -/
def formatTier1PTXInsn : PTXInsn → String
  | .movU32Imm d imm     => s!"  mov.u32 {ptxReg d}, {imm.toNat};"
  | .movU32 d s          => s!"  mov.u32 {ptxReg d}, {ptxReg s};"
  | .andB32 d l r        => s!"  and.b32 {ptxReg d}, {ptxReg l}, {ptxReg r};"
  | .orB32 d l r         => s!"  or.b32 {ptxReg d}, {ptxReg l}, {ptxReg r};"
  | .xorB32 d l r        => s!"  xor.b32 {ptxReg d}, {ptxReg l}, {ptxReg r};"
  | .shlB32Imm d s sh    => s!"  shl.b32 {ptxReg d}, {ptxReg s}, {sh.toNat};"
  | .shrU32Imm d s sh    => s!"  shr.u32 {ptxReg d}, {ptxReg s}, {sh.toNat};"
  | .shlB32Reg d l r     => s!"  and.b32 %r31, {ptxReg r}, 31;\n  shl.b32 {ptxReg d}, {ptxReg l}, %r31;"
  | .lop3B32 imm d a b c => s!"  lop3.b32 {ptxReg d}, {ptxReg a}, {ptxReg b}, {ptxReg c}, {imm.toNat};"
  | .popcB32 d s         => s!"  popc.b32 {ptxReg d}, {ptxReg s};"
  | .setpEqU32 l r       => s!"  setp.eq.u32 %p0, {ptxReg l}, {ptxReg r};"
  | .setpNeU32 s imm     => s!"  setp.ne.u32 %p0, {ptxReg s}, {imm.toNat};"
  | .setpLtS32 l r       => s!"  setp.lt.s32 %p0, {ptxReg l}, {ptxReg r};"
  | .selpB32 d t f       => s!"  selp.b32 {ptxReg d}, {ptxReg t}, {ptxReg f}, %p0;"
  | .selpB32Imm d t f    => s!"  selp.b32 {ptxReg d}, {t.toNat}, {f.toNat}, %p0;"
  | .addS32 d l r        => s!"  add.s32 {ptxReg d}, {ptxReg l}, {ptxReg r};"
  | .subS32 d l r        => s!"  sub.s32 {ptxReg d}, {ptxReg l}, {ptxReg r};"
  | .mulLoS32 d l r      => s!"  mul.lo.s32 {ptxReg d}, {ptxReg l}, {ptxReg r};"
  | .shrS32Imm d s sh    => s!"  shr.s32 {ptxReg d}, {ptxReg s}, {sh.toNat};"
  | .minS32 d l r        => s!"  min.s32 {ptxReg d}, {ptxReg l}, {ptxReg r};"
  | .maxS32 d l r        => s!"  max.s32 {ptxReg d}, {ptxReg l}, {ptxReg r};"

private def renderParamDecl : Nat → List PReg → List String
  | _, [] => []
  | idx, _ :: ps => s!".param .b32 param_{idx}" :: renderParamDecl (idx + 1) ps

private def renderParamLoads : Nat → List PReg → List String
  | _, [] => []
  | idx, p :: ps => s!"  ld.param.u32 {ptxReg p}, [param_{idx}];" :: renderParamLoads (idx + 1) ps

/-- Render a standalone Tier-1 `.visible .entry` PTX function directly assemblable by `ptxas`,
    with `.reqntid 1, 1, 1` preventing multi-thread output store races. -/
def renderTier1PTXFunction (fnName : String) (prog : HoloProg PReg) : String :=
  let extraParams := renderParamDecl 0 prog.params
  let allDecls := String.intercalate ", " (".param .u64 out_ptr" :: extraParams)
  let zeroInits :=
    ((List.range 31).filter (fun k => !prog.params.any (fun p => Nat.beq p.val k))).map
      fun k => s!"  mov.u32 %r{k}, 0;"
  let paramLoads := renderParamLoads 0 prog.params
  let bodyLines := (lowerInsnsPTX prog.body).map formatTier1PTXInsn
  let allLines :=
    [ s!".visible .entry {fnName}({allDecls})"
    , ".reqntid 1, 1, 1"
    , "{"
    , "  .reg .b32 %r<32>;"
    , "  .reg .b64 %rd<1>;"
    , "  .reg .pred %p<1>;"
    , "  ld.param.u64 %rd0, [out_ptr];"
    ] ++ zeroInits ++ paramLoads ++ bodyLines ++
    [ s!"  st.global.u32 [%rd0], {ptxReg prog.retReg};"
    , "  ret;"
    , "}"
    ]
  String.intercalate "\n" allLines

/-- Render a complete PTX 8.5/8.7 module for Tier-1 kernels (`target` = `.sm90` or `.sm120`). -/
def renderTier1PTXModule (target : PTXTarget) (funcs : List (String × HoloProg PReg)) : String :=
  let ver := target.ptxVersion
  let arch := target.archStr
  let hdr := s!".version {ver}\n.target {arch}\n.address_size 64\n\n"
  hdr ++ String.intercalate "\n\n" (funcs.map fun (nm, prg) => renderTier1PTXFunction nm prg) ++ "\n"

/-- Canonical token encoding of every Tier-2 warp/CTA `WarpPTXInsn` (`10` constructors). -/
def emitWarpPTXToks : WarpPTXInsn → List PTXTok
  | .movTidX d                       => [.op "mov.u32.tid", .reg d, .tidX]
  | .shflSyncBflyB32 d s mask mmask  => [.op "shfl.sync.bfly.b32", .reg d, .reg s, .imm32 mask, .imm32 mmask]
  | .stSharedTidU32 s tidR           => [.op "st.shared.u32", .smemSym, .reg s, .reg tidR]
  | .barSync0                        => [.op "bar.sync.0"]
  | .ldSharedXorU32 d tidR m         => [.op "ld.shared.u32", .smemSym, .reg d, .reg tidR, .imm32 m]
  | .addS32 d l r                    => [.op "add.s32", .reg d, .reg l, .reg r]
  | .subS32 d l r                    => [.op "sub.s32", .reg d, .reg l, .reg r]
  | .andB32Imm d s imm               => [.op "and.b32.imm", .reg d, .reg s, .imm32 imm]
  | .setpEqU32Imm s imm              => [.op "setp.eq.u32.imm", .pred0, .reg s, .imm32 imm]
  | .selpB32 d t f                   => [.op "selp.b32", .reg d, .reg t, .reg f, .pred0]

/-- Exact inverse parser on Tier-2 warp/CTA PTX token streams. -/
def parseWarpPTXToks : List PTXTok → Option WarpPTXInsn
  | [.op "mov.u32.tid", .reg d, .tidX]                                      => some (.movTidX d)
  | [.op "shfl.sync.bfly.b32", .reg d, .reg s, .imm32 mask, .imm32 mmask]   => some (.shflSyncBflyB32 d s mask mmask)
  | [.op "st.shared.u32", .smemSym, .reg s, .reg tidR]                      => some (.stSharedTidU32 s tidR)
  | [.op "bar.sync.0"]                                                      => some .barSync0
  | [.op "ld.shared.u32", .smemSym, .reg d, .reg tidR, .imm32 m]            => some (.ldSharedXorU32 d tidR m)
  | [.op "add.s32", .reg d, .reg l, .reg r]                                 => some (.addS32 d l r)
  | [.op "sub.s32", .reg d, .reg l, .reg r]                                 => some (.subS32 d l r)
  | [.op "and.b32.imm", .reg d, .reg s, .imm32 imm]                         => some (.andB32Imm d s imm)
  | [.op "setp.eq.u32.imm", .pred0, .reg s, .imm32 imm]                     => some (.setpEqU32Imm s imm)
  | [.op "selp.b32", .reg d, .reg t, .reg f, .pred0]                        => some (.selpB32 d t f)
  | _                                                                       => none

/-- Format a Tier-2 warp/CTA `WarpPTXInsn` into exact NVIDIA PTX 8.5/8.7 assembly syntax. -/
def formatWarpPTXInsn : WarpPTXInsn → String
  | .movTidX d =>
    s!"  mov.u32 {ptxReg d}, %tid.x;"
  | .shflSyncBflyB32 d s mask membermask =>
    s!"  shfl.sync.bfly.b32 {ptxReg d}, {ptxReg s}, {mask.toNat}, 31, {hexU32 membermask};"
  | .stSharedTidU32 s tidR =>
    String.intercalate "\n" [
      "  mov.u64 %rd4, smem;",
      s!"  mul.wide.u32 %rd5, {ptxReg tidR}, 4;",
      "  add.u64 %rd6, %rd4, %rd5;",
      s!"  st.shared.u32 [%rd6], {ptxReg s};"
    ]
  | .barSync0 =>
    "  bar.sync 0;"
  | .ldSharedXorU32 d tidR mask =>
    String.intercalate "\n" [
      s!"  xor.b32 %r6, {ptxReg tidR}, {mask.toNat};",
      "  mov.u64 %rd4, smem;",
      "  mul.wide.u32 %rd5, %r6, 4;",
      "  add.u64 %rd6, %rd4, %rd5;",
      s!"  ld.shared.u32 {ptxReg d}, [%rd6];"
    ]
  | .addS32 d l r =>
    s!"  add.s32 {ptxReg d}, {ptxReg l}, {ptxReg r};"
  | .subS32 d l r =>
    s!"  sub.s32 {ptxReg d}, {ptxReg l}, {ptxReg r};"
  | .andB32Imm d s imm =>
    s!"  and.b32 {ptxReg d}, {ptxReg s}, {imm.toNat};"
  | .setpEqU32Imm s imm =>
    s!"  setp.eq.u32 %p0, {ptxReg s}, {imm.toNat};"
  | .selpB32 d t f =>
    s!"  selp.b32 {ptxReg d}, {ptxReg t}, {ptxReg f}, %p0;"

/-- Predicate checking whether a compiled `WarpPTXInsn` sequence touches CTA shared memory or barriers. -/
def insnUsesShared : WarpPTXInsn → Bool
  | .stSharedTidU32 _ _   => true
  | .barSync0             => true
  | .ldSharedXorU32 _ _ _ => true
  | _                     => false

def usesSharedMem (insns : List WarpPTXInsn) : Bool :=
  insns.any insnUsesShared

/-- Render a complete standalone PTX 8.5/8.7 `.visible .entry` kernel for Walsh-Hadamard `H_{2^k}`
    with Volta+/Hopper/Blackwell-sound `.reqntid` (`32, 1, 1` for 1-warp `H_4..H_32`;
    `64, 1, 1` for 2-warp `U_64`), uniform full-warp `membermask = 0xffffffff`, and
    `%p1 = (%tid.x < 2^k)` bounds guards around both `ld.global.u32` and `st.global.u32`. -/
def renderWHTPTXKernel (target : PTXTarget) (fnName : String) (k : Nat) : String :=
  let stages := compileWHTStages k
  let needsSmem := usesSharedMem stages
  let ctaN := ctaThreads k
  let elemN := 2 ^ k
  let smemDecl : List String :=
    if needsSmem then ["  .shared .align 4 .b32 smem[64];"] else []
  let regDecls : List String :=
    if needsSmem then
      [ "  .reg .b32 %r<8>;"
      , "  .reg .b64 %rd<7>;"
      , "  .reg .pred %p<2>;"
      ]
    else
      [ "  .reg .b32 %r<8>;"
      , "  .reg .b64 %rd<4>;"
      , "  .reg .pred %p<2>;"
      ]
  let bodyLines := stages.map formatWarpPTXInsn
  let ver := target.ptxVersion
  let arch := target.archStr
  let allLines :=
    [ s!".version {ver}"
    , s!".target {arch}"
    , ".address_size 64"
    , ""
    , s!".visible .entry {fnName}(.param .u64 in_ptr, .param .u64 out_ptr)"
    , s!".reqntid {ctaN}, 1, 1"
    , "{"
    ] ++ smemDecl ++ regDecls ++
    [ "  ld.param.u64 %rd0, [in_ptr];"
    , "  ld.param.u64 %rd1, [out_ptr];"
    , formatWarpPTXInsn (.movTidX regTid)
    , "  mov.u32 %r0, 0;"
    , s!"  setp.lt.u32 %p1, %r5, {elemN};"
    , "  mul.wide.u32 %rd2, %r5, 4;"
    , "  add.u64 %rd3, %rd0, %rd2;"
    , "  @%p1 ld.global.u32 %r0, [%rd3];"
    ] ++ bodyLines ++
    [ "  add.u64 %rd3, %rd1, %rd2;"
    , "  @%p1 st.global.u32 [%rd3], %r0;"
    , "  ret;"
    , "}"
    ]
  String.intercalate "\n" allLines ++ "\n"

/-! ### Universal Zero-Axiom Roundtrip & Structural Theorems -/

/-- **Universal Tier-1 Printer-Parser Roundtrip** (`0` axioms): holds for ALL `21` `PTXInsn` constructors! -/
theorem parseTier1PTXToks_roundtrip (insn : PTXInsn) :
    parseTier1PTXToks (emitTier1PTXToks insn) = some insn := by
  cases insn <;> rfl

/-- **Universal Tier-2 Printer-Parser Roundtrip** (`0` axioms): holds for ALL `10` `WarpPTXInsn` constructors! -/
theorem parseWarpPTXToks_roundtrip (insn : WarpPTXInsn) :
    parseWarpPTXToks (emitWarpPTXToks insn) = some insn := by
  cases insn <;> rfl

theorem compileWHT_H2_len : (compileWHT_PTX 1).length = 7 := by decide
theorem compileWHT_H4_len : (compileWHT_PTX 2).length = 13 := by decide
theorem compileWHT_H8_len : (compileWHT_PTX 3).length = 19 := by decide
theorem compileWHT_H16_len : (compileWHT_PTX 4).length = 25 := by decide
theorem compileWHT_H32_len : (compileWHT_PTX 5).length = 31 := by decide
theorem compileWHT_U64_len : (compileWHT_PTX 6).length = 39 := by decide

/-- Intra-warp WHT kernels `H_2..H_32` (`k ≤ 5`) use ZERO shared memory and ZERO barriers. -/
theorem compileWHT_le5_zero_smem :
    usesSharedMem (compileWHT_PTX 1) = false ∧
    usesSharedMem (compileWHT_PTX 2) = false ∧
    usesSharedMem (compileWHT_PTX 3) = false ∧
    usesSharedMem (compileWHT_PTX 4) = false ∧
    usesSharedMem (compileWHT_PTX 5) = false := by
  decide

/-- 2-warp `U_64 = H_64` uses shared memory + `bar.sync 0` specifically for its stage-5 cross-warp combine. -/
theorem compileWHT_U64_uses_smem_and_bar :
    usesSharedMem (compileWHT_PTX 6) = true ∧
    (compileWHT_PTX 6).any (fun i => decide (i = .barSync0)) = true := by
  decide

end HoloEmitLift
