# Verification Report — `Moissanite-Labs/holoemit` Tier-1 + Tier-2 IR Lift

- **Schema:** `holoemit_ir_lift.verdict.v2`
- **Verification Mode:** `live_lean_verified`
- **Static Pass (`GATE1..GATE4`):** `True`
- **Overall Pass (`GATE1..GATE6`):** `True`
- **Payload SHA-256:** `4c3fdc23204d8948ab394cf97fba9ff1900f787788c3a1cb499012c6c574ef3c`
- **Lean 4.36.0 Static Pure-Init:** `107` public theorems, `packages = []`, `lakefile.toml` whitelisted, `0` forbidden tokens (`GATE4 = True`)
- **Lean 4.36.0 Live Kernel Replay:** PASS (`lake build -R RC=0`, `-DwarningAsError RC=0`, `VerifyAxioms.lean` `107/107` [`12` `[]` / `15` `[propext]` / `80` `[propext, Quot.sound]`, `0` forbidden axioms], `lake env leanchecker --fresh HoloEmitLift RC=0`, `holoemit-lift-dump` byte-parity `8/8`)
- **Offline `ptxas` Zero-Spill Assembly (0 GPU):** PASS (`8/8` `.ptx` files assembled offline on CPU for `sm_90`/`sm_120`, `0` stack, `0` spill)
- **Negative Falsification Controls:** `16/16` caught (`0` survivors)

## Tier-1 — Exact Signed Int32 Arithmetic & Quant Scale-Shift

- Extended `HoloIR`: `12` original bitwise/predicated ops + `7` exact `.s32` arith/clamp ops = `19` total scalar ops.
- Exact PTX clamp-to-32 shift semantics (`sh >= 32 -> 0 / sign-extend`), certified `a16FoldedParityPhys`, and arbitrary-init prologue/epilogue wrapper soundness.
- Wraparound necessity witness: `S32_MAX + 1 -> -2147483648`.
- BF16 scale-256 contrast: `(256 + 1) + 1 = 258` exact in `.s32`.
- `INT8` dot-product sharp cliff (`K=133144` safe / `K=133145` overflow): peak `2147479576 <= 2^31 - 1`.
- `W_max = 64` block scale-shift worst-case peak: `266371072 <= 2^31 - 1`.

## Tier-2 — Volta+/Hopper/Blackwell-Safe Warp-Synchronous `H_4..U_64` PTX

- Full-warp `.reqntid` (`32,1,1` for `H_4..H_32`, `64,1,1` for `U_64`), uniform `0xffffffff` `membermask`, `%p1 = (%tid.x < N)` global `ld`/`st` bounds guards, and operationally active `bar.sync 0`.
- INT8 single-pass peaks (`|x_i| <= 127`): `H_4=508`, `H_8=1016`, `H_16=2032`, `H_32=4064`, `U_64=8128`.
- INT16 `U_64 = H_64` two-pass involution peak (`|x_i| <= 32767`): `134213632 <= 2^31 - 1`.

## Emitted Real NVIDIA PTX Kernels (`emitted_ptx/`)

| Kernel File | Target (`PTX ISA`) | Tier & Spec | SHA-256 Prefix |
|---|---|---|---|
| `tier1_sm90.ptx` | `sm_90` (`PTX 8.5`) | Tier-1 `quantScaleShift` + `a16FoldedParity` (`.reqntid 1,1,1`) | `7a4ce32b6e4d4e87...` |
| `tier1_sm120.ptx` | `sm_120` (`PTX 8.7`) | Tier-1 `quantScaleShift` + `a16FoldedParity` (`.reqntid 1,1,1`) | `0c10981b5e0564af...` |
| `wht_h4_sm90.ptx` | `sm_90` (`PTX 8.5`) | Tier-2 `H_4` (`.reqntid 32,1,1`, `23` insns, smem=`False`) | `e85cba0bb589493d...` |
| `wht_h8_sm90.ptx` | `sm_90` (`PTX 8.5`) | Tier-2 `H_8` (`.reqntid 32,1,1`, `29` insns, smem=`False`) | `564eebc33b758daa...` |
| `wht_h16_sm90.ptx` | `sm_90` (`PTX 8.5`) | Tier-2 `H_16` (`.reqntid 32,1,1`, `35` insns, smem=`False`) | `544140fe8a56e704...` |
| `wht_h32_sm90.ptx` | `sm_90` (`PTX 8.5`) | Tier-2 `H_32` (`.reqntid 32,1,1`, `41` insns, smem=`False`) | `386885344406d79d...` |
| `wht_u64_sm90.ptx` | `sm_90` (`PTX 8.5`) | Tier-2 `H_64` (`.reqntid 64,1,1`, `56` insns, smem=`True`) | `013af676ffbbc15a...` |
| `wht_u64_sm120.ptx` | `sm_120` (`PTX 8.7`) | Tier-2 `H_64` (`.reqntid 64,1,1`, `56` insns, smem=`True`) | `1ccdda55903c9e4f...` |
