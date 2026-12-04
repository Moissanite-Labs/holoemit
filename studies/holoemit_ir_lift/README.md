# Tier-1 + Tier-2 Certified IR-to-PTX Lift (`studies/holoemit_ir_lift/`)

- **Baseline Target:** `Moissanite-Labs/holoemit` (`main @ e0e843e3a118`), extended additively with zero modifications to existing `[16, 11, 4]` `A_16` SECDED or `AVX-512` proofs.
- **Toolchain & Kernel Axioms:** Pure-`Init` Lean `4.36.0` (`leanprover/lean4:v4.36.0`, `lake-manifest.json` `"packages": []`, `lakefile.toml` strictly whitelisted), **`107/107` public theorems** (`12` literal `[]` / `15` `[propext]` / `80` `[propext, Quot.sound]`) with **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `bv_decide`, `0` `grind`, `0` `partial def`**. Verified by `lake build -R`, `-DwarningAsError=true`, `lake env leanchecker --fresh HoloEmitLift`, and `8/8` `holoemit-lift-dump` byte-exact parity against `emitted_ptx/*.ptx`.
- **Offline `ptxas` Verification (`0` GPU execution):** All `8/8` emitted NVIDIA PTX 8.5/8.7 kernels (`sm_90` Hopper / `sm_120` Blackwell) assemble cleanly via CPU `ptxas` (`CUDA 13.4`) with **`0` bytes stack frame, `0` spill stores, `0` spill loads**.

## Overview

The baseline `HoloIR` certifies `12` scalar bitwise/predicated `UInt32` instructions (`constU32..selp`). This package extends `HoloIR` and `EmitPTX` across two verified tiers:

1. **Tier-1 — Exact Two's-Complement `.s32` Arithmetic, PTX Clamp-to-32 Shifts & Guarded Quant Scale-Shift (`Int32Semantics.lean`, `Tier1IR.lean`):**
   - Extends `HoloIR` from `12` to **`19` scalar ops** (`addS32`, `subS32`, `mulLoS32`, `shrS32Imm`, `minS32`, `maxS32`, `cmpLtS32`) lowered to `21` `PTXInsn` constructors (`21/21` parsed and simulated fail-closed in `oracle.py` with `.reg` budget validation).
   - Models exact NVIDIA PTX ISA clamp-to-32 shift semantics (`shiftAmt32 sh = min sh.toNat 32`; `sh >= 32 -> 0` for `shl.b32`/`shr.u32` and `0 / -1` sign-fill for `shr.s32`, proved in `shlB32_clamp_ge_32`, `shrU32_clamp_ge_32`, `shrS32_clamp_ge_32`).
   - Proves exact two's-complement wraparound equivalences (`addS32_eq_u32_add`, `subS32_eq_u32_sub`, `mulLoS32_eq_u32_mul`, `shlB32_eq_ofS32_mul`), unconditional no-overflow for `shr.s32` (`toS32_shrS32_exact`), exact no-overflow homomorphisms, and wraparound necessity (`s32_add_overflow_wrap_witness`: `S32_MAX + 1 -> S32_MIN`).
   - Proves `compileTier1ToPTX_end_to_end_sound`, `quantScaleShift_PTX_end_to_end_exact`, `quantScaleShift_PTX_int8_bounds`, backward compatibility (`evalLop3_0x96_eq_xor3`, `a16FoldedParity_applyAlloc`, `a16FoldedParity_PTX_exact`), and arbitrary-register-init prologue/epilogue wrapper soundness (`tier1_wrapper_sound_quantScaleShift`, `tier1_wrapper_sound_a16FoldedParity`) with `.reqntid 1, 1, 1`.
   - Proves sharp quantization arithmetic cliffs: `INT8` dot-product accumulation (`K = 133144` safe / `K = 133145` overflow), `W_max = 64` block scale-shift (`266,371,072 <= 2^31 - 1`), `BF16` scale-256 contrast (`256 + 1 + 1 = 258` exact in `.s32`), and `INT8` `WHT_8` peak `156` clearance.

2. **Tier-2 — Volta+/Hopper/Blackwell-Safe Warp-Synchronous `shfl.sync.bfly.b32` & Certified `H_2..U_64` Walsh-Hadamard PTX (`WHTAlgebra.lean`, `WarpPTX.lean`, `EmitPTX.lean`):**
   - Proves arbitrary-size (`N = 2^k`, all `k : Nat`) Sylvester Walsh-Hadamard equivalence with `(-1)^{popcount(i & j)}` (`hadMat_eq_bitParitySign`), `k`-stage XOR-butterfly equivalence (`runButterflies_eq_whtMatVec`), exact Parseval conservation (`wht_parseval`: `||H_N x||^2 = N ||x||^2`), exact involution (`wht_involution`: `H_N (H_N x) = N x`), and per-stage 32-bit no-overflow bounds (`wht_stage_no_overflow`).
   - Enforces full Volta+ (`sm_70+`, `sm_90`, `sm_120`) `shfl.sync` active-lane `membermask` and memory-bounds soundness: emits exact full-warp `.reqntid` (`32, 1, 1` for 1-warp `H_4..H_32`, `64, 1, 1` for 2-warp `U_64`), explicit uniform `membermask = 0xffffffff` across all 32 active warp lanes, and `%p1 = (%tid.x < 2^k)` guards on both `@%p1 ld.global.u32` and `@%p1 st.global.u32` (with necessity theorems `shflMembermask_partialWarp_invalid`, `shflMembermask_submask_fullWarp_invalid`, `unguarded_H4_H8_H16_memFault`, and `execWHTKernel_guarded_sound`).
   - Formalizes operationally active `bar.sync 0` (`smemPending -> smemVisible`, `smemDirty`) and direct `tidReg`-indexed `st.shared.u32` with necessity witness `barSync0_necessary_for_U64`, hardware warp-boundary impossibility `shfl_cannot_cross_warp`, and `%r6` scratch-register disjointness `compileWHT_PTX_scratch_disjoint`.
   - Proves `compileWHT_to_PTX_end_to_end_sound` and `compileWHT_to_PTX_involution_sound` across `H_2..U_64`, all `20` single-pass and two-pass INT8/INT16 overflow clearances (`wht_int8_int16_overflow_free_bounds`), universal zero-axiom token-stream roundtrips (`parseTier1PTXToks_roundtrip`, `parseWarpPTXToks_roundtrip`), and `0`-`Classical.choice` inductive `PTXTarget` emission.
   - Note on `U_64`: the 6-stage kernel implements the exact involutive 64-point Sylvester Walsh-Hadamard transform `U_64_WHT = H_64 = H_2 (x) H_32` (`H_64^2 = 64 I_64`), which shares the `64 * B` infinity-norm bound (`64 * 127 = 8128 << 2^31`) with non-involutive Kronecker rotations `(1/8)(H_4 (x) Had_16)`.

## Layout

| Path | Role |
|---|---|
| `lean/HoloEmitLift/Int32Semantics.lean` | Exact two's-complement `.s32` semantics, PTX clamp-to-32 shifts, quantization cliffs (`34` theorems) |
| `lean/HoloEmitLift/Tier1IR.lean` | Extended `19`-op `HoloIR`, zero-spill allocator check, Tier-1 PTX lowering & wrapper soundness (`14` theorems) |
| `lean/HoloEmitLift/WHTAlgebra.lean` | Arbitrary-size Sylvester WHT algebra, Parseval, involution, butterfly equivalence (`27` theorems) |
| `lean/HoloEmitLift/WarpPTX.lean` | Volta+/Hopper/Blackwell `shfl.sync` `membermask`, `bar.sync 0`, `%p1` memory guards, `H_2..U_64` soundness (`22` theorems) |
| `lean/HoloEmitLift/EmitPTX.lean` | Inductive `PTXTarget` (`sm_90` / `sm_120`) PTX 8.5/8.7 emitter & token-stream roundtrips (`10` theorems) |
| `lean/HoloEmitLiftDump.lean` | CLI dumper emitting all `8` PTX modules (`tier1_sm90..wht_u64_sm120`) |
| `lean/VerifyAxioms.lean` | Exhaustive `#print axioms` verification over all `107/107` public theorems |
| `emitted_ptx/*.ptx` | Committed emitted PTX 8.5/8.7 kernels verified byte-for-byte against `holoemit-lift-dump` |
| `oracle.py` | Pure-stdlib exact-`int`/`Fraction` oracle, PTX parser/simulator, Lean static/live verifier, and `ptxas` runner |
| `test_holoemit_lift.py` | Unit, boundary, PTX simulator, Lean lexer, lakefile whitelist, and `16/16` negative-control test suite |
| `VERDICT.json`, `REPORT.md`, `SHA256SUMS` | Canonical live verification receipt, summary report, and SHA-256 manifest |

## Reproduction (CPU-Only, `0` GPU)

```bash
cd studies/holoemit_ir_lift

# 1. Run isolated exact-Z/exact-Q oracle parity + 16/16 negative controls across 3 Python modes
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  CUDA_VISIBLE_DEVICES="" python3 $flags test_holoemit_lift.py
  CUDA_VISIBLE_DEVICES="" python3 $flags oracle.py --test > /tmp/nc.json
  CUDA_VISIBLE_DEVICES="" python3 $flags oracle.py > /tmp/static.json
done

# 2. Run cold Lean 4.36.0 replay (lake build -R, -DwarningAsError, VerifyAxioms, leanchecker --fresh,
#    8/8 holoemit-lift-dump byte parity) + offline CPU ptxas zero-spill check + disk receipt parity
CUDA_VISIBLE_DEVICES="" python3 -I -B oracle.py --live-lean --live-ptxas --check

# 3. Verify SHA-256 manifest
sha256sum -c SHA256SUMS
```

## License

Licensed under the [Apache License, Version 2.0](../../LICENSE).
