#!/usr/bin/env python3
"""Comprehensive exact-Z / exact-Q unit, boundary, PTX simulator, Lean lexer,
lakefile whitelist, and negative-control test suite for oracle.py.

Zero bare `assert` statements, zero `float` literals, zero `ast.Div` (`/`),
zero disk-parity coupling in unit tests, LF-only UTF-8, deterministic across
`-I -B`, `-I -O -B`, and `-I -B -W error`.
"""

from __future__ import annotations

import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import oracle  # noqa: E402


class TestHoloEmitIRLiftOracle(unittest.TestCase):
    def _assert_err(self, code: str, fn: object) -> None:
        with self.assertRaises(oracle.LiftError) as ctx:
            fn()  # type: ignore[operator]
        self.assertEqual(ctx.exception.code, code)

    def test_01_strict_int_json_io_and_eq(self) -> None:
        max_ok = (1 << oracle.MAX_INT_BITS) - 1
        self.assertEqual(oracle.require_strict_int(max_ok, "ok"), max_ok)
        self._assert_err("INT_BIT_LIMIT", lambda: oracle.require_strict_int(1 << oracle.MAX_INT_BITS, "big"))
        self._assert_err("TYPE_NOT_INT", lambda: oracle.require_strict_int(True, "bool"))
        self._assert_err("TYPE_NOT_INT", lambda: oracle.require_strict_int("3", "str"))

        parsed = oracle.load_strict_json(b'{"a":-42,"b":[true,false,null]}')
        self.assertEqual(parsed, {"a": -42, "b": [True, False, None]})
        self._assert_err("CRLF_FORBIDDEN", lambda: oracle.load_strict_json(b'{"a":1}\r\n'))
        self._assert_err("UTF8_INVALID", lambda: oracle.load_strict_json(b"\xff\xfe"))
        self._assert_err("DUP_JSON_KEY", lambda: oracle.load_strict_json(b'{"a":1,"a":2}'))
        self._assert_err("FLOAT_FORBIDDEN", lambda: oracle.load_strict_json(b'{"a":1.0}'))
        self._assert_err("NONFINITE_JSON", lambda: oracle.load_strict_json(b'{"a":NaN}'))
        self._assert_err("JSON_DECODE_ERROR", lambda: oracle.load_strict_json(b"{bad"))
        tok_1000 = b'{"a":1' + (b"0" * 999) + b"}"
        self.assertEqual(oracle.load_strict_json(tok_1000)["a"], 10 ** 999)
        self._assert_err("INT_DIGIT_LIMIT", lambda: oracle.load_strict_json(b'{"a":1' + (b"0" * 1000) + b"}"))
        self._assert_err("INT_BIT_LIMIT", lambda: oracle.load_strict_json(b'{"a":' + (b"9" * 1000) + b"}"))

        self.assertTrue(oracle.strict_json_eq({"k": [1, True, None]}, {"k": [1, True, None]}))
        self.assertFalse(oracle.strict_json_eq(True, 1))
        self.assertFalse(oracle.strict_json_eq({"a": 1}, {"a": 1, "b": 2}))
        self.assertFalse(oracle.strict_json_eq({"a": 1}, {"b": 1}))
        self.assertFalse(oracle.strict_json_eq({"a": 1}, {"a": 2}))
        self.assertFalse(oracle.strict_json_eq([1, 2], [1]))
        self.assertFalse(oracle.strict_json_eq([1, 2], [1, 3]))

        with tempfile.TemporaryDirectory() as tmp:
            tpath = Path(tmp)
            missing = tpath.joinpath("missing.bin")
            self._assert_err("IO_READ_ERROR", lambda: oracle.read_bytes_checked(missing))
            bad_utf = tpath.joinpath("bad.bin")
            oracle.write_bytes_checked(bad_utf, b"\xff\xfe")
            self._assert_err("UTF8_INVALID", lambda: oracle.read_text_checked(bad_utf))
            crlf_f = tpath.joinpath("crlf.txt")
            oracle.write_bytes_checked(crlf_f, b"a\r\n")
            self._assert_err("CRLF_FORBIDDEN", lambda: oracle.read_text_checked(crlf_f))
            self._assert_err("IO_WRITE_ERROR", lambda: oracle.write_bytes_checked(tpath, b"x"))

    def test_02_tier1_int32_ptx_clamp_shifts_and_cliffs(self) -> None:
        self.assertTrue(oracle.in_s32(oracle.S32_MIN))
        self.assertTrue(oracle.in_s32(oracle.S32_MAX))
        self.assertFalse(oracle.in_s32(oracle.S32_MIN - 1))
        self.assertFalse(oracle.in_s32(oracle.S32_MAX + 1))

        self.assertEqual(oracle.to_s32(oracle.SIGN32 - 1), oracle.S32_MAX)
        self.assertEqual(oracle.to_s32(oracle.SIGN32), oracle.S32_MIN)
        self.assertEqual(oracle.to_s32(oracle.of_s32(-1)), -1)
        self.assertEqual(oracle.to_s32(oracle.add_s32(oracle.of_s32(oracle.S32_MAX), 1)), oracle.S32_MIN)
        self.assertEqual(oracle.to_s32(oracle.sub_s32(oracle.of_s32(oracle.S32_MIN), 1)), oracle.S32_MAX)

        # Exact NVIDIA PTX clamp-to-32 shift semantics (sh >= 32 -> 0 or sign-extend)
        self.assertEqual(oracle.to_s32(oracle.shr_s32(oracle.of_s32(-5), 2)), -2)
        self.assertEqual(oracle.to_s32(oracle.shr_s32(oracle.of_s32(-5), 31)), -1)
        self.assertEqual(oracle.to_s32(oracle.shr_s32(oracle.of_s32(-5), 32)), -1)
        self.assertEqual(oracle.to_s32(oracle.shr_s32(oracle.of_s32(oracle.S32_MIN), 32)), -1)
        self.assertEqual(oracle.to_s32(oracle.shr_s32(oracle.of_s32(oracle.S32_MAX), 31)), 0)
        self.assertEqual(oracle.to_s32(oracle.shr_s32(oracle.of_s32(oracle.S32_MAX), 32)), 0)
        self.assertEqual(oracle.shr_u32(0xFFFFFFFF, 31), 1)
        self.assertEqual(oracle.shr_u32(0xFFFFFFFF, 32), 0)
        self.assertEqual(oracle.to_s32(oracle.shl_b32(1, 31)), oracle.S32_MIN)
        self.assertEqual(oracle.shl_b32(1, 32), 0)
        self.assertEqual(oracle.shl_b32(0xFFFFFFFF, 63), 0)

        self.assertEqual(oracle.to_s32(oracle.min_s32(oracle.of_s32(-5), oracle.of_s32(3))), -5)
        self.assertEqual(oracle.to_s32(oracle.min_s32(oracle.of_s32(3), oracle.of_s32(-5))), -5)
        self.assertEqual(oracle.to_s32(oracle.min_s32(oracle.of_s32(3), oracle.of_s32(3))), 3)
        self.assertEqual(oracle.to_s32(oracle.max_s32(oracle.of_s32(-5), oracle.of_s32(3))), 3)
        self.assertEqual(oracle.to_s32(oracle.max_s32(oracle.of_s32(3), oracle.of_s32(-5))), 3)

        self.assertEqual(oracle.clamp_int(-10, -5, 5), -5)
        self.assertEqual(oracle.clamp_int(-5, -5, 5), -5)
        self.assertEqual(oracle.clamp_int(0, -5, 5), 0)
        self.assertEqual(oracle.clamp_int(5, -5, 5), 5)
        self.assertEqual(oracle.clamp_int(10, -5, 5), 5)
        self.assertEqual(oracle.clamp_int(5, 5, 5), 5)
        self._assert_err("TIER1_INVALID_CLAMP_BOUNDS", lambda: oracle.clamp_int(0, 6, 5))

        self.assertEqual(oracle.quant_scale_shift_checked(127, 256, 0, 8, -128, 127), 127)
        self.assertEqual(oracle.quant_scale_shift_checked(-128, 256, 0, 8, -128, 127), -128)
        self.assertEqual(oracle.quant_scale_shift_checked(100, 1, 0, 0, -128, 127), 100)
        self.assertEqual(oracle.quant_scale_shift_checked(100, 1, 0, 31, -128, 127), 0)
        self.assertEqual(oracle.quant_scale_shift_checked(5, 1, 0, 0, 5, 5), 5)
        self._assert_err("TIER1_BAD_SHIFT", lambda: oracle.quant_scale_shift_checked(1, 1, 0, -1, -128, 127))
        self._assert_err("TIER1_BAD_SHIFT", lambda: oracle.quant_scale_shift_checked(1, 1, 0, 32, -128, 127))
        self._assert_err("TIER1_INPUT_OUT_OF_S32", lambda: oracle.quant_scale_shift_checked(oracle.S32_MAX + 1, 1, 0, 0, -1, 1))
        self._assert_err("TIER1_INPUT_OUT_OF_S32", lambda: oracle.quant_scale_shift_checked(1, oracle.S32_MIN - 1, 0, 0, -1, 1))
        self._assert_err("TIER1_INPUT_OUT_OF_S32", lambda: oracle.quant_scale_shift_checked(1, 1, oracle.S32_MAX + 1, 0, -1, 1))
        self._assert_err("TIER1_INVALID_CLAMP_BOUNDS", lambda: oracle.quant_scale_shift_checked(1, 1, 0, 0, oracle.S32_MIN - 1, 1))
        self._assert_err("TIER1_INVALID_CLAMP_BOUNDS", lambda: oracle.quant_scale_shift_checked(1, 1, 0, 0, -1, oracle.S32_MAX + 1))
        self._assert_err("TIER1_INVALID_CLAMP_BOUNDS", lambda: oracle.quant_scale_shift_checked(1, 1, 0, 0, 5, 4))
        self._assert_err("TIER1_MUL_OVERFLOW", lambda: oracle.quant_scale_shift_checked(100000, 30000, 0, 8, -128, 127))
        self._assert_err("TIER1_ADD_OVERFLOW", lambda: oracle.quant_scale_shift_checked(oracle.S32_MAX, 1, 1, 8, -128, 127))

        self.assertEqual(oracle.check_int8_dot_acc_cliff(0), 0)
        self.assertEqual(oracle.check_int8_dot_acc_cliff(133144), 133144 * 127 * 127)
        self._assert_err("TIER1_NEGATIVE_K", lambda: oracle.check_int8_dot_acc_cliff(-1))
        self._assert_err("TIER1_INT8_DOT_OVERFLOW", lambda: oracle.check_int8_dot_acc_cliff(133145))

        self.assertEqual(oracle.eval_lop3_u32(0x96, 0xF0, 0xCC, 0xAA), 0xF0 ^ 0xCC ^ 0xAA)
        self.assertEqual(oracle.folded_upper_parity_spec(0b1110), 1)
        self.assertEqual(oracle.folded_upper_parity_spec(0b1100), 0)

    def test_03_tier2_wht_algebra_and_invariants(self) -> None:
        self.assertEqual(oracle.wht_matvec_exact(1, [3, -1]), [2, 4])
        self.assertEqual(oracle.wht_matvec_exact(2, [1, 2, 3, 4]), [10, -2, -4, 0])
        self._assert_err("WHT_BAD_K", lambda: oracle.wht_matvec_exact(0, [1]))
        self._assert_err("WHT_BAD_K", lambda: oracle.wht_matvec_exact(7, [0] * 128))
        self._assert_err("WHT_BAD_LEN", lambda: oracle.wht_matvec_exact(2, [1, 2, 3]))
        self._assert_err("TYPE_NOT_INT", lambda: oracle.wht_matvec_exact(1, [1, True]))

        self.assertEqual(oracle.check_wht_no_overflow_bound(1, 0), 0)
        self.assertEqual(oracle.check_wht_no_overflow_bound(6, 33554431), 64 * 33554431)
        self._assert_err("WHT_BAD_K", lambda: oracle.check_wht_no_overflow_bound(0, 1))
        self._assert_err("WHT_BAD_K", lambda: oracle.check_wht_no_overflow_bound(7, 1))
        self._assert_err("WHT_NEGATIVE_BOUND", lambda: oracle.check_wht_no_overflow_bound(2, -1))
        self._assert_err("WHT_OVERFLOW_BOUND", lambda: oracle.check_wht_no_overflow_bound(6, 33554432))

        self.assertEqual(oracle.check_wht_invariants(1, [3, 3], [6, 0], [6, 6]), 6)
        self.assertEqual(oracle.check_wht_invariants(1, [0, 0], [0, 0], None), 0)
        self._assert_err("WHT_PEAK_EXCEEDED", lambda: oracle.check_wht_invariants(1, [3, 1], [7, 0], None))
        self._assert_err("WHT_PARSEVAL_MISMATCH", lambda: oracle.check_wht_invariants(1, [3, 1], [3, 1], [6, 2]))
        self._assert_err("WHT_INVOLUTION_MISMATCH", lambda: oracle.check_wht_invariants(1, [3, 1], [4, 2], [6, 1]))

    def test_04_ptx_parser_all_21_ops_reg_budgets_and_volta_safety(self) -> None:
        study_dir = Path(__file__).resolve().parent
        h4_text = oracle.read_text_checked(study_dir.joinpath("emitted_ptx", "wht_h4_sm90.ptx"))
        u64_text = oracle.read_text_checked(study_dir.joinpath("emitted_ptx", "wht_u64_sm90.ptx"))
        t1_text = oracle.read_text_checked(study_dir.joinpath("emitted_ptx", "tier1_sm90.ptx"))

        self.assertEqual(oracle._check_lane_idx(0, 4, "PTX_OOB_MEM"), 0)
        self.assertEqual(oracle._check_lane_idx(3, 4, "PTX_OOB_MEM"), 3)
        self._assert_err("PTX_OOB_MEM", lambda: oracle._check_lane_idx(-1, 4, "PTX_OOB_MEM"))
        self._assert_err("PTX_OOB_MEM", lambda: oracle._check_lane_idx(4, 4, "PTX_OOB_MEM"))

        # Header, .reqntid, .reg budget, and syntax boundaries
        self._assert_err("CRLF_FORBIDDEN", lambda: oracle.parse_ptx_module(h4_text.replace("\n", "\r\n")))
        self._assert_err("PTX_TOO_SHORT", lambda: oracle.parse_ptx_module(".version 8.5\n.target sm_90\n"))
        self._assert_err("PTX_BAD_HEADER", lambda: oracle.parse_ptx_module(h4_text.replace(".version 8.5", ".ver 8.5")))
        self._assert_err("PTX_BAD_HEADER", lambda: oracle.parse_ptx_module(h4_text.replace(".target sm_90", ".tgt sm_90")))
        self._assert_err("PTX_BAD_HEADER", lambda: oracle.parse_ptx_module(h4_text.replace(".address_size 64", ".address_size 32")))
        self._assert_err("PTX_UNSUPPORTED_TARGET", lambda: oracle.parse_ptx_module(h4_text.replace(".target sm_90", ".target sm_80")))
        self._assert_err("PTX_TARGET_VERSION_MISMATCH", lambda: oracle.parse_ptx_module(h4_text.replace(".target sm_90", ".target sm_120")))
        self._assert_err("PTX_TARGET_VERSION_MISMATCH", lambda: oracle.parse_ptx_module(h4_text.replace(".version 8.5", ".version 8.7")))
        self._assert_err("PTX_BAD_ENTRY", lambda: oracle.parse_ptx_module(h4_text.replace(".visible .entry", ".func")))
        self._assert_err("PTX_BAD_ENTRY", lambda: oracle.parse_ptx_module(h4_text.replace("\n{\n", "\n[\n", 1)))
        self._assert_err("PTX_DUP_ENTRY", lambda: oracle.parse_ptx_module(h4_text + "\n" + h4_text.split("\n\n", 1)[1]))
        self._assert_err("PTX_MISSING_REQNTID", lambda: oracle.parse_ptx_module(h4_text.replace(".reqntid 32, 1, 1\n", "", 1)))
        self._assert_err("PTX_MISSING_REQNTID", lambda: oracle.parse_ptx_module(".version 8.5\n.target sm_90\n.address_size 64\n.visible .entry f(.param .u64 out_ptr)\n"))
        self._assert_err("PTX_BAD_REQNTID", lambda: oracle.parse_ptx_module(h4_text.replace(".reqntid 32, 1, 1", ".reqntid 0, 1, 1")))
        self._assert_err("PTX_BAD_SMEM_DECL", lambda: oracle.parse_ptx_module(u64_text.replace("smem[64];", "smem[32];")))
        self._assert_err("PTX_BAD_REG_DECL", lambda: oracle.parse_ptx_module(h4_text.replace(".reg .b32 %r<8>;", ".reg .b32 %rd<8>;")))
        self._assert_err("PTX_BAD_REG_DECL", lambda: oracle.parse_ptx_module(h4_text.replace(".reg .b32 %r<8>;", ".reg .b32 %r<33>;")))
        self._assert_err("PTX_BAD_REG_DECL", lambda: oracle.parse_ptx_module(h4_text.replace(".reg .b32 %r<8>;", ".reg .b32 %r<0>;")))
        self._assert_err("PTX_BAD_REG_DECL", lambda: oracle.parse_ptx_module(h4_text.replace(".reg .b32 %r<8>;", ".reg .f32 %f<4>;")))
        self._assert_err("PTX_DUP_REG_DECL", lambda: oracle.parse_ptx_module(h4_text.replace(".reg .b32 %r<8>;", ".reg .b32 %r<8>;\n  .reg .b32 %r<8>;")))
        self._assert_err("PTX_REG_UNDECLARED", lambda: oracle.parse_ptx_module(h4_text.replace("%r5, %tid.x;", "%r8, %tid.x;")))
        self._assert_err("PTX_REG_UNDECLARED", lambda: oracle.parse_ptx_module(h4_text.replace("%rd0, [in_ptr];", "%rd4, [in_ptr];")))
        self._assert_err("PTX_REG_UNDECLARED", lambda: oracle.parse_ptx_module(h4_text.replace("@%p1 ld.global.u32", "@%p2 ld.global.u32")))
        self._assert_err("PTX_MISSING_SEMI", lambda: oracle.parse_ptx_module(h4_text.replace("ret;", "ret")))
        self._assert_err("PTX_BAD_REG", lambda: oracle.parse_ptx_module(h4_text.replace("%r5, %tid.x;", "badreg, %tid.x;")))
        self._assert_err("PTX_BAD_REG64", lambda: oracle.parse_ptx_module(h4_text.replace("%rd0, [in_ptr];", "%r0, [in_ptr];")))
        self._assert_err("PTX_BAD_ADDR", lambda: oracle.parse_ptx_module(h4_text.replace("[%rd3];", "%rd3;")))
        self._assert_err("PTX_BAD_IMM", lambda: oracle.parse_ptx_module(h4_text.replace("and.b32 %r4, %r5, 1;", "and.b32 %r4, %r5, bad;")))
        self._assert_err("PTX_BAD_IMM", lambda: oracle.parse_ptx_module(h4_text.replace("and.b32 %r4, %r5, 1;", "and.b32 %r4, %r5, 4294967296;")))
        self._assert_err("PTX_BAD_IMM", lambda: oracle.parse_ptx_module(h4_text.replace("0xffffffff;", "0xZZ;")))
        self._assert_err("PTX_BAD_BARRIER", lambda: oracle.parse_ptx_module(u64_text.replace("bar.sync 0;", "bar.sync 1;")))
        self._assert_err("PTX_BAD_SHFL_CLAMP", lambda: oracle.parse_ptx_module(h4_text.replace("31, 0xffffffff;", "15, 0xffffffff;")))
        self._assert_err("PTX_SHFL_MASK_OUT_OF_WARP", lambda: oracle.parse_ptx_module(h4_text.replace("1, 31, 0xffffffff;", "0, 31, 0xffffffff;")))
        self._assert_err("PTX_SHFL_MASK_OUT_OF_WARP", lambda: oracle.parse_ptx_module(h4_text.replace("1, 31, 0xffffffff;", "32, 31, 0xffffffff;")))
        self._assert_err("PTX_BAD_IMM8", lambda: oracle.parse_ptx_module(t1_text.replace("150;", "256;")))
        self._assert_err("PTX_BAD_OPCODE", lambda: oracle.parse_ptx_module(h4_text.replace("ret;", "fadd.bogus %r0, %r1, %r2;\n  ret;")))
        self._assert_err("PTX_BAD_OPCODE", lambda: oracle.parse_ptx_module(h4_text.replace("ret;", "@%p1;\n  ret;")))
        self._assert_err("PTX_UNEXPECTED_GUARD", lambda: oracle.parse_ptx_module(h4_text.replace("ret;", "@%p1 ret;")))
        self._assert_err("PTX_UNCLOSED_ENTRY", lambda: oracle.parse_ptx_module(h4_text.rstrip()[:-1]))
        self._assert_err("PTX_NO_ENTRIES", lambda: oracle.parse_ptx_module(".version 8.5\n.target sm_90\n.address_size 64\n"))
        self._assert_err("PTX_BAD_ARITY", lambda: oracle.parse_ptx_module(h4_text.replace("ret;", "ret %r0;")))
        self._assert_err("PTX_BAD_PARAM", lambda: oracle.parse_ptx_module(t1_text.replace("[param_0];", "[param_9];", 1)))
        self._assert_err("PTX_BAD_PARAM", lambda: oracle.parse_ptx_module(h4_text.replace("[in_ptr];", "[bad_ptr];", 1)))
        self._assert_err("PTX_BAD_SYM", lambda: oracle.parse_ptx_module(u64_text.replace("mov.u64 %rd4, smem;", "mov.u64 %rd4, other;")))
        self._assert_err("PTX_BAD_STRIDE", lambda: oracle.parse_ptx_module(h4_text.replace("mul.wide.u32 %rd2, %r5, 4;", "mul.wide.u32 %rd2, %r5, 8;")))
        self._assert_err("PTX_UNDECLARED_SMEM", lambda: oracle.parse_ptx_module(h4_text.replace("ret;", "st.shared.u32 [%rd3], %r0;\n  ret;")))
        self._assert_err("PTX_UNDECLARED_SMEM", lambda: oracle.parse_ptx_module(h4_text.replace("ret;", "ld.shared.u32 %r0, [%rd3];\n  ret;")))
        self._assert_err("PTX_BAD_PRED", lambda: oracle.parse_ptx_module(h4_text.replace("setp.eq.u32 %p0,", "setp.eq.u32 badp,")))
        self._assert_err("PTX_BAD_PRED", lambda: oracle.parse_ptx_module(h4_text.replace(", %p0;", ", badp;")))

        # Volta+ membermask, .reqntid, OOB bounds guard, and non-silent WHT simulator checks
        submask_h4 = oracle.parse_ptx_module(h4_text.replace("0xffffffff;", "0x0000000f;"))["entries"]["holo_wht_h4_bfly"]
        self._assert_err("PTX_INVALID_MEMBERMASK", lambda: oracle.simulate_wht_entry(submask_h4, 2, [1, 2, 3, 4]))

        unguarded_st = oracle.parse_ptx_module(h4_text.replace("@%p1 st.global.u32", "st.global.u32"))["entries"]["holo_wht_h4_bfly"]
        self._assert_err("PTX_OOB_MEM", lambda: oracle.simulate_wht_entry(unguarded_st, 2, [1, 2, 3, 4]))

        bad_req_wht = oracle.parse_ptx_module(h4_text.replace(".reqntid 32, 1, 1", ".reqntid 32, 2, 1"))["entries"]["holo_wht_h4_bfly"]
        self._assert_err("PTX_BAD_REQNTID", lambda: oracle.simulate_wht_entry(bad_req_wht, 2, [1, 2, 3, 4]))

        unhandled_wht = oracle.parse_ptx_module(h4_text.replace("  ret;", "  popc.b32 %r6, %r0;\n  ret;"))["entries"]["holo_wht_h4_bfly"]
        self._assert_err("PTX_SIM_UNHANDLED", lambda: oracle.simulate_wht_entry(unhandled_wht, 2, [1, 2, 3, 4]))

        # Full 21/21 Tier-1 PTX op coverage (incl. mov.u32 reg, or.b32, xor.b32, shl.b32 imm/reg,
        # popc.b32, setp.eq.u32 reg, setp.ne.u32 imm, setp.lt.s32 reg, selp.b32 reg/imm, sub.s32)
        all21_ptx = (
            ".version 8.5\n.target sm_90\n.address_size 64\n\n"
            ".visible .entry test_all_tier1(.param .u64 out_ptr, .param .b32 param_0, .param .b32 param_1)\n"
            ".reqntid 1, 1, 1\n{\n"
            "  .reg .b32 %r<32>;\n  .reg .b64 %rd<1>;\n  .reg .pred %p<1>;\n"
            "  ld.param.u64 %rd0, [out_ptr];\n"
            "  ld.param.u32 %r0, [param_0];\n"
            "  ld.param.u32 %r1, [param_1];\n"
            "  mov.u32 %r2, %r0;\n"
            "  or.b32 %r3, %r2, %r1;\n"
            "  xor.b32 %r4, %r3, %r0;\n"
            "  shl.b32 %r5, %r4, 1;\n"
            "  and.b32 %r31, %r1, 31;\n"
            "  shl.b32 %r6, %r5, %r31;\n"
            "  popc.b32 %r7, %r6;\n"
            "  sub.s32 %r8, %r7, %r0;\n"
            "  setp.lt.s32 %p0, %r8, %r1;\n"
            "  selp.b32 %r9, 100, 200, %p0;\n"
            "  setp.eq.u32 %p0, %r0, %r1;\n"
            "  selp.b32 %r10, 10, 20, %p0;\n"
            "  setp.ne.u32 %p0, %r10, 0;\n"
            "  selp.b32 %r11, %r9, %r10, %p0;\n"
            "  st.global.u32 [%rd0], %r11;\n"
            "  ret;\n}\n"
        )
        all21_entry = oracle.parse_ptx_module(all21_ptx)["entries"]["test_all_tier1"]
        # param_0 = -5, param_1 = 2: r3=-5|2=-5, r4=-5^-5=0, r5=0, r6=0, r7=0, r8=0-(-5)=5,
        # 5 < 2 is False -> r9=200; -5 == 2 False -> r10=20; 20 != 0 True -> r11=200
        self.assertEqual(oracle.simulate_tier1_entry(all21_entry, [oracle.of_s32(-5), 2]), 200)
        # param_0 = 10, param_1 = 2: r8 = popc(((10|2)^10)<<3) - 10 = 0 - 10 = -10 < 2 True -> r9=100
        self.assertEqual(oracle.simulate_tier1_entry(all21_entry, [10, 2]), 100)
        # Check selp.b32 false branch & setp.eq true branch when param_0 == param_1 == 0
        all21_false_ptx = all21_ptx.replace("setp.ne.u32 %p0, %r10, 0;", "setp.ne.u32 %p0, %r10, 10;")
        all21_false_entry = oracle.parse_ptx_module(all21_false_ptx)["entries"]["test_all_tier1"]
        self.assertEqual(oracle.simulate_tier1_entry(all21_false_entry, [0, 0]), 10)

        # Tier-1 kernel checks: bad reqntid, missing store, wrong quant shift, wrong parity imm8, meta/entry mismatch
        bad_t1_req = oracle.parse_ptx_module(t1_text.replace(".reqntid 1, 1, 1", ".reqntid 2, 1, 1", 1))["entries"]["holo_tier1_quant_scale_shift_s8"]
        self._assert_err("PTX_BAD_REQNTID", lambda: oracle.simulate_tier1_entry(bad_t1_req, [1, 2, 3, -128, 127]))

        no_st_t1 = t1_text.replace("  st.global.u32 [%rd0], %r5;\n", "", 1)
        no_st_entry = oracle.parse_ptx_module(no_st_t1)["entries"]["holo_tier1_quant_scale_shift_s8"]
        self._assert_err("PTX_NO_OUTPUT", lambda: oracle.simulate_tier1_entry(no_st_entry, [1, 2, 3, -128, 127]))

        bad_q_mod = oracle.parse_ptx_module(t1_text.replace("shr.s32 %r5, %r5, 8;", "shr.s32 %r5, %r5, 7;", 1))
        self._assert_err("TIER1_PTX_SIM_MISMATCH", lambda: oracle.check_tier1_ptx_module(bad_q_mod, ((50, 256, 0, -128, 127),), (0,)))
        bad_p_mod = oracle.parse_ptx_module(t1_text.replace("150;", "151;", 1))
        self._assert_err("TIER1_PARITY_MISMATCH", lambda: oracle.check_tier1_ptx_module(bad_p_mod, ((0, 1, 0, -128, 127),), (0,)))

        t1_mod = oracle.parse_ptx_module(t1_text)
        t1_names = ("holo_tier1_quant_scale_shift_s8", "holo_a16_folded_parity_compat")
        oracle.check_ptx_meta(t1_mod, "sm_90", "8.5", t1_names)
        self._assert_err("PTX_META_MISMATCH", lambda: oracle.check_ptx_meta(t1_mod, "sm_120", "8.7", t1_names))
        self._assert_err("PTX_ENTRY_NAME_MISMATCH", lambda: oracle.check_ptx_meta(t1_mod, "sm_90", "8.5", ("wrong_entry",)))

        # WHT simulator: zero vector + high-bound single-pass + bad reqntid gate
        h4_entry = oracle.parse_ptx_module(h4_text)["entries"]["holo_wht_h4_bfly"]
        stats = oracle.verify_wht_ptx_kernel(h4_entry, 2, [[0, 0, 0, 0], [200000000, 0, 0, 0]], (32, 1, 1))
        self.assertEqual(stats["n"], 4)
        self.assertEqual(stats["reqntid"], [32, 1, 1])
        self.assertEqual(stats["vectors_checked"], 2)
        self._assert_err("PTX_BAD_REQNTID", lambda: oracle.verify_wht_ptx_kernel(h4_entry, 2, [[0, 0, 0, 0]], (64, 1, 1)))
        self._assert_err("WHT_BAD_LEN", lambda: oracle.simulate_wht_entry(h4_entry, 2, [1, 2, 3]))

    def test_05_lean_lexer_lakefile_parsers_and_static_audit(self) -> None:
        # Nested comments, line comments, strings, char literals, raw strings, and interpolated strings
        nested = (
            "theorem ok' /- outer /- inner sorry -/ still -/ -- sorry\n"
            "\"sorry \\\"q\\\"\" 'a' '\\'' r\"sorry\" r#\"sorry\nsorry\"# "
            "s!\"sorry { { ok_code } } sorry\" := rfl"
        )
        cleaned = oracle.strip_lean_comments(nested)
        self.assertNotIn("sorry", cleaned)
        self.assertIn("theorem ok'", cleaned)
        self.assertIn("ok_code", cleaned)

        # Executable code inside s!"{sorry}", m!"{sorry}", r!"{sorry}" MUST remain visible!
        for prefix in ("s", "m", "r"):
            interp_evil = f'def bad : String := {prefix}!"ok {{sorry}} ok"'
            self.assertIn("sorry", oracle.strip_lean_comments(interp_evil))
            self.assertIsNotNone(oracle._FORBIDDEN_LEAN_RE.search(oracle.strip_lean_comments(interp_evil)))
        self.assertIn("sorry", oracle.strip_lean_comments('def bad : String := custom_dbg!"{sorry}"'))
        self.assertIsNotNone(oracle._FORBIDDEN_LEAN_RE.search("set_option maxHeartbeats 0"))
        self.assertIsNotNone(oracle._FORBIDDEN_LEAN_RE.search("Lean.ofReduceBool"))
        self.assertIsNotNone(oracle._FORBIDDEN_LEAN_RE.search("sorryAx"))

        # Identifier starting with r (not raw string) & multiline string/comment
        self.assertIn("regVal", oracle.strip_lean_comments("def regVal := 0"))
        self.assertEqual(oracle.strip_lean_comments("a \"x\ny\" b").count("\n"), 1)
        self.assertEqual(oracle.strip_lean_comments("a s!\"x\ny\" b").count("\n"), 1)
        self.assertEqual(oracle.strip_lean_comments("a s!\"x\\\"y\" b").count('"'), 2)

        self._assert_err("LEAN_UNCLOSED_LEX", lambda: oracle.strip_lean_comments("/- unclosed"))
        self._assert_err("LEAN_UNCLOSED_LEX", lambda: oracle.strip_lean_comments('"unclosed'))
        self._assert_err("LEAN_UNCLOSED_RAW_STR", lambda: oracle.strip_lean_comments('r#"unclosed'))
        self._assert_err("LEAN_UNCLOSED_LEX", lambda: oracle.strip_lean_comments("s!\"unclosed"))
        self._assert_err("LEAN_UNCLOSED_LEX", lambda: oracle.strip_lean_comments("s!\"{unclosed"))
        self._assert_err("LEAN_UNCLOSED_LEX", lambda: oracle.strip_lean_comments("'"))
        self._assert_err("LEAN_UNCLOSED_LEX", lambda: oracle.strip_lean_comments("'ab'"))

        # lakefile.toml parser & whitelist
        study_dir = Path(__file__).resolve().parent
        lf_ok = oracle.read_text_checked(study_dir.joinpath("lean", "lakefile.toml"))
        self.assertEqual(oracle.parse_and_validate_lakefile_toml(lf_ok)["name"], "HoloEmitLift")
        self._assert_err("LEAN_LAKEFILE_PARSE_ERROR", lambda: oracle.parse_and_validate_lakefile_toml("[broken"))
        self._assert_err("LEAN_LAKEFILE_FORBIDDEN_KEY", lambda: oracle.parse_and_validate_lakefile_toml(lf_ok + '\nmoreLeanArgs = ["-Dfoo=1"]\n'))
        self._assert_err("LEAN_LAKEFILE_BAD_CONFIG", lambda: oracle.parse_and_validate_lakefile_toml(lf_ok.replace('"HoloEmitLift"', '"Other"', 1)))
        self._assert_err("LEAN_LAKEFILE_BAD_CONFIG", lambda: oracle.parse_and_validate_lakefile_toml(lf_ok.replace('"holoemit-lift-dump"', '"other"', 1)))
        self._assert_err(
            "LEAN_LAKEFILE_BAD_CONFIG",
            lambda: oracle.parse_and_validate_lakefile_toml(
                'name = "HoloEmitLift"\nversion = "0.1.0"\ndefaultTargets = ["HoloEmitLift", "holoemit-lift-dump"]\n'
                'lean_lib = []\n[[lean_exe]]\nname = "holoemit-lift-dump"\nroot = "HoloEmitLiftDump"\n'
            ),
        )
        self._assert_err(
            "LEAN_LAKEFILE_BAD_CONFIG",
            lambda: oracle.parse_and_validate_lakefile_toml(
                'name = "HoloEmitLift"\nversion = "0.1.0"\ndefaultTargets = ["HoloEmitLift", "holoemit-lift-dump"]\n'
                'lean_exe = []\n[[lean_lib]]\nname = "HoloEmitLift"\n'
            ),
        )
        self._assert_err(
            "LEAN_LAKEFILE_FORBIDDEN_KEY",
            lambda: oracle.parse_and_validate_lakefile_toml(lf_ok.replace('name = "HoloEmitLift"\n\n[[lean_exe]]', 'name = "HoloEmitLift"\nmoreLeanArgs = []\n\n[[lean_exe]]')),
        )
        self._assert_err(
            "LEAN_LAKEFILE_FORBIDDEN_KEY",
            lambda: oracle.parse_and_validate_lakefile_toml(lf_ok + 'moreLeanArgs = []\n'),
        )
        self._assert_err(
            "LEAN_LAKEFILE_FORBIDDEN_KEY",
            lambda: oracle.parse_and_validate_lakefile_toml(lf_ok + '\n[lean_lib.leanOptions]\nautoImplicit = true\n'),
        )

        # Emitter-to-disk byte-parity helper
        oracle.verify_emitter_ptx_parity(".version 8.5\n", b".version 8.5\n", "ok.ptx")
        self._assert_err("PTX_EMITTER_PARITY_MISMATCH", lambda: oracle.verify_emitter_ptx_parity(".version 8.5\n", b".version 8.7\n", "bad.ptx"))

        # VerifyAxioms stdout parser, ptxas output parser, and checked cmd runner (incl. error wrapping)
        ax_ok = (
            "'HoloEmitLift.a' does not depend on any axioms\n"
            "'HoloEmitLift.b' depends on axioms: [propext]\n"
            "'HoloEmitLift.c' depends on axioms: [propext, Quot.sound]\n"
        )
        counts = oracle.parse_verify_axioms_stdout(ax_ok, 3)
        self.assertEqual(counts, {"zero_axiom_count": 1, "propext_only_count": 1, "propext_quot_count": 1, "forbidden_axiom_count": 0})
        self._assert_err("LEAN_AXIOM_LINE_COUNT", lambda: oracle.parse_verify_axioms_stdout(ax_ok, 2))
        self._assert_err("LEAN_AXIOM_PARSE_FAIL", lambda: oracle.parse_verify_axioms_stdout("garbage line\n", 1))
        self._assert_err(
            "LEAN_FORBIDDEN_AXIOM",
            lambda: oracle.parse_verify_axioms_stdout("'HoloEmitLift.x' depends on axioms: [propext, Classical.choice]\n", 1),
        )

        ptxas_ok = (
            "ptxas info : Function properties for k1\n"
            "    0 bytes stack frame, 0 bytes spill stores, 0 bytes spill loads\n"
            "ptxas info : Used 48 registers, used 1 barriers, 256 bytes smem\n"
        )
        pm = oracle.parse_ptxas_output(ptxas_ok, "k1.ptx")
        self.assertEqual(pm["k1"]["registers"], 48)
        self.assertEqual(pm["k1"]["smem_bytes"], 256)
        self._assert_err("PTXAS_PARSE_FAIL", lambda: oracle.parse_ptxas_output("empty\n", "k1.ptx"))
        self._assert_err("PTXAS_NONZERO_SPILL", lambda: oracle.parse_ptxas_output(ptxas_ok.replace("0 bytes stack", "4 bytes stack"), "k1.ptx"))
        self._assert_err("PTXAS_REG_BUDGET", lambda: oracle.parse_ptxas_output(ptxas_ok.replace("48 registers", "49 registers"), "k1.ptx"))

        oracle._run_checked_cmd([sys.executable, "-I", "-B", "-c", "raise SystemExit(0)"], None, dict(os.environ), "CMD_FAIL")
        self._assert_err(
            "CMD_FAIL",
            lambda: oracle._run_checked_cmd([sys.executable, "-I", "-B", "-c", "raise SystemExit(1)"], None, dict(os.environ), "CMD_FAIL"),
        )
        self._assert_err(
            "CMD_FAIL",
            lambda: oracle._run_checked_cmd(["__nonexistent_binary_holoemit__"], None, dict(os.environ), "CMD_FAIL"),
        )

        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp).joinpath("study")
            shutil.copytree(study_dir.joinpath("lean"), tdir.joinpath("lean"), ignore=shutil.ignore_patterns(".lake"))
            ok_static = oracle.audit_lean_static(tdir)
            self.assertEqual(ok_static["public_theorem_count"], oracle.EXPECTED_LEAN_THEOREM_COUNT)
            self.assertIn("lean/lakefile.toml", ok_static["file_shas"])

            tc = tdir.joinpath("lean", "lean-toolchain")
            orig_tc = tc.read_text(encoding="utf-8")
            tc.write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
            self._assert_err("LEAN_TOOLCHAIN_MISMATCH", lambda: oracle.audit_lean_static(tdir))
            tc.write_text(orig_tc, encoding="utf-8")

            mf = tdir.joinpath("lean", "lake-manifest.json")
            orig_mf = mf.read_bytes()
            mf.write_bytes(b'{"version":"1.1.0","packages":[{"name":"mathlib"}]}\n')
            self._assert_err("LEAN_NONEMPTY_PACKAGES", lambda: oracle.audit_lean_static(tdir))
            mf.write_bytes(orig_mf)

            emit_f = tdir.joinpath("lean", "HoloEmitLift", "EmitPTX.lean")
            orig_emit = emit_f.read_bytes()
            emit_f.write_bytes(orig_emit + b"\naxiom bad_ax : False\n")
            self._assert_err("LEAN_FORBIDDEN_TOKEN", lambda: oracle.audit_lean_static(tdir))
            emit_f.write_bytes(orig_emit + b"\r\n")
            self._assert_err("CRLF_FORBIDDEN", lambda: oracle.audit_lean_static(tdir))
            emit_f.write_bytes(orig_emit + b"\ntheorem extra_unlisted : True := trivial\n")
            self._assert_err("LEAN_THM_COUNT_MISMATCH", lambda: oracle.audit_lean_static(tdir))
            emit_f.write_bytes(orig_emit)

            va = tdir.joinpath("lean", "VerifyAxioms.lean")
            orig_va = va.read_text(encoding="utf-8")
            va.write_text(orig_va.replace("compileWHT_U64_len", "compileWHT_H4_len"), encoding="utf-8")
            self._assert_err("LEAN_VERIFY_AXIOMS_MISMATCH", lambda: oracle.audit_lean_static(tdir))
            va.write_text(orig_va, encoding="utf-8")

    def test_06_neg_controls_verdict_static_vs_overall_and_parity(self) -> None:
        study_dir = Path(__file__).resolve().parent
        neg = oracle.run_neg_controls(study_dir)
        self.assertEqual(neg["passed"], oracle.EXPECTED_NEG_CONTROL_COUNT)
        self.assertEqual(neg["total"], oracle.EXPECTED_NEG_CONTROL_COUNT)

        self._assert_err("NC_CONTROL_SURVIVED", lambda: oracle._expect_lift_error("X", lambda: None))
        self._assert_err(
            "NC_WRONG_ERROR_CODE",
            lambda: oracle._expect_lift_error("X", lambda: oracle.require_ok(False, "Y", "mismatch")),
        )

        # Static mode: static_pass=True, overall_pass=False (GATE5/GATE6 not run!)
        verdict = oracle.build_verdict(study_dir, run_live_lean=False, run_live_ptxas=False)
        self.assertTrue(verdict["payload"]["static_pass"])
        self.assertFalse(verdict["payload"]["overall_pass"])
        self.assertFalse(verdict["payload"]["live_lean_verified"])
        self.assertFalse(verdict["payload"]["ptxas_verified"])
        self.assertEqual(verdict["payload"]["axiom_verification_mode"], "static_lean_only")
        vb = oracle.canonical_json_bytes(verdict)
        rb = oracle.render_report(verdict).encode("utf-8")
        self.assertIn(b"NOT RUN IN STATIC MODE", rb)
        oracle.validate_verdict_and_disk_parity(verdict, vb, rb, vb, rb, require_overall=False)
        self._assert_err("OVERALL_GATE_FAIL", lambda: oracle.validate_verdict_and_disk_parity(verdict, vb, rb, require_overall=True))
        self._assert_err("VERDICT_DISK_MISMATCH", lambda: oracle.validate_verdict_and_disk_parity(verdict, vb, rb, b"{}\n", rb, require_overall=False))
        self._assert_err("REPORT_DISK_MISMATCH", lambda: oracle.validate_verdict_and_disk_parity(verdict, vb, rb, vb, b"wrong\n", require_overall=False))

        bad_static = {"payload": {"static_pass": False, "overall_pass": False}, "payload_sha256": "0" * 64}
        self._assert_err("STATIC_GATE_FAIL", lambda: oracle.validate_verdict_and_disk_parity(bad_static, b"{}\n", b"", require_overall=False))


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestHoloEmitIRLiftOracle)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)
