#!/usr/bin/env python3
"""Zero-shared-code exact-Z / exact-Q oracle and real PTX parser/simulator for
Moissanite-Labs/holoemit Tier-1 + Tier-2 IR Lift.

Pure Python 3 standard library (`int`, `fractions.Fraction`, `tomllib`).
Zero `float` literals or float arithmetic, zero `ast.Div` (`/`) anywhere,
zero bare `assert`s, zero host path literals, LF-only UTF-8, deterministic
across `-I -B`, `-I -O -B`, and `-I -B -W error`.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from typing import Any

MAX_INT_BITS = 3321
MAX_JSON_INT_DIGITS = 1000
MOD32 = 1 << 32
SIGN32 = 1 << 31
MASK32 = MOD32 - 1
S32_MIN = -SIGN32
S32_MAX = SIGN32 - 1
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
EXPECTED_LEAN_THEOREM_COUNT = 107
EXPECTED_NEG_CONTROL_COUNT = 16
ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound"})
ALLOWED_LAKEFILE_TOP_KEYS = frozenset({"name", "version", "defaultTargets", "lean_lib", "lean_exe"})
EXPECTED_PTX_FILES = (
    (
        "tier1_sm90.ptx",
        "sm_90",
        "8.5",
        "tier1",
        0,
        "tier1_sm90",
        ("holo_tier1_quant_scale_shift_s8", "holo_a16_folded_parity_compat"),
        (1, 1, 1),
    ),
    (
        "tier1_sm120.ptx",
        "sm_120",
        "8.7",
        "tier1",
        0,
        "tier1_sm120",
        ("holo_tier1_quant_scale_shift_s8", "holo_a16_folded_parity_compat"),
        (1, 1, 1),
    ),
    ("wht_h4_sm90.ptx", "sm_90", "8.5", "wht", 2, "wht_h4_sm90", ("holo_wht_h4_bfly",), (32, 1, 1)),
    ("wht_h8_sm90.ptx", "sm_90", "8.5", "wht", 3, "wht_h8_sm90", ("holo_wht_h8_bfly",), (32, 1, 1)),
    ("wht_h16_sm90.ptx", "sm_90", "8.5", "wht", 4, "wht_h16_sm90", ("holo_wht_h16_bfly",), (32, 1, 1)),
    ("wht_h32_sm90.ptx", "sm_90", "8.5", "wht", 5, "wht_h32_sm90", ("holo_wht_h32_bfly",), (32, 1, 1)),
    ("wht_u64_sm90.ptx", "sm_90", "8.5", "wht", 6, "wht_u64_sm90", ("holo_wht_u64_tiled",), (64, 1, 1)),
    ("wht_u64_sm120.ptx", "sm_120", "8.7", "wht", 6, "wht_u64_sm120", ("holo_wht_u64_tiled",), (64, 1, 1)),
)
LEAN_SOURCE_FILES = (
    "lean/HoloEmitLift.lean",
    "lean/HoloEmitLift/Int32Semantics.lean",
    "lean/HoloEmitLift/Tier1IR.lean",
    "lean/HoloEmitLift/WHTAlgebra.lean",
    "lean/HoloEmitLift/WarpPTX.lean",
    "lean/HoloEmitLift/EmitPTX.lean",
    "lean/HoloEmitLiftDump.lean",
    "lean/VerifyAxioms.lean",
)
_PTX_ARITY: dict[str, int] = {
    "ld.param.u64": 3,
    "ld.param.u32": 3,
    "mov.u32": 3,
    "mov.u64": 3,
    "mul.wide.u32": 4,
    "add.u64": 4,
    "ld.global.u32": 3,
    "st.global.u32": 3,
    "st.shared.u32": 3,
    "ld.shared.u32": 3,
    "bar.sync": 2,
    "shfl.sync.bfly.b32": 6,
    "add.s32": 4,
    "sub.s32": 4,
    "mul.lo.s32": 4,
    "min.s32": 4,
    "max.s32": 4,
    "shr.s32": 4,
    "shr.u32": 4,
    "shl.b32": 4,
    "and.b32": 4,
    "or.b32": 4,
    "xor.b32": 4,
    "lop3.b32": 6,
    "popc.b32": 3,
    "setp.eq.u32": 4,
    "setp.ne.u32": 4,
    "setp.lt.s32": 4,
    "setp.lt.u32": 4,
    "selp.b32": 5,
    "ret": 1,
}
_REG_MAX_LIMITS: dict[str, tuple[str, int]] = {
    "b32": ("r", 32),
    "b64": ("rd", 16),
    "pred": ("p", 8),
}

_FORBIDDEN_LEAN_RE = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|native_decide|bv_decide|bv_normalize|grind|by_cases|by_contra|"
    r"Classical\.|unsafe|opaque|set_option|ofReduceBool|reduceBool|Lean\.ofReduceBool|run_cmd|elab|syntax)\b"
    r"|^[ \t]*partial[ \t]+(?:def|instance|abbrev)\b"
    r"|^[ \t]*import[ \t]+(?:Mathlib|Std|Lean)\b",
    flags=re.MULTILINE,
)
_PUB_THM_RE = re.compile(r"^[ \t]*theorem[ \t]+([A-Za-z0-9_']+)", flags=re.MULTILINE)
_PRINT_AX_RE = re.compile(r"^[ \t]*#print[ \t]+axioms[ \t]+HoloEmitLift\.([A-Za-z0-9_']+)", flags=re.MULTILINE)
_AX_LINE_RE = re.compile(
    r"^'HoloEmitLift\.([A-Za-z0-9_']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$"
)
_REG32_RE = re.compile(r"^%r([0-9]+)$")
_REG64_RE = re.compile(r"^%rd([0-9]+)$")
_PRED_RE = re.compile(r"^%p([0-9]+)$")
_REG_DECL_RE = re.compile(r"^\.reg \.(b32|b64|pred) %(r|rd|p)<([0-9]+)>;$")
_ENTRY_HDR_RE = re.compile(r"^\.visible \.entry ([A-Za-z0-9_]+)\(([^)]*)\)$")
_REQNTID_RE = re.compile(r"^\.reqntid ([0-9]+),\s*([0-9]+),\s*([0-9]+)$")
_PTXAS_FN_RE = re.compile(r"Function properties for ([A-Za-z0-9_]+)")
_PTXAS_SPILL_RE = re.compile(r"(\d+) bytes stack frame, (\d+) bytes spill stores, (\d+) bytes spill loads")
_PTXAS_REGS_RE = re.compile(r"Used (\d+) registers, used (\d+) barriers(?:, (\d+) bytes smem)?")


class LiftError(ValueError):
    """Fail-closed exact verification error with structured semantic code."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        super().__init__(f"{code}: {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise LiftError(code, message)


def require_strict_int(val: Any, label: str) -> int:
    require_ok(type(val) is int, "TYPE_NOT_INT", f"{label} must be exact int")
    require_ok(val.bit_length() <= MAX_INT_BITS, "INT_BIT_LIMIT", f"{label} exceeds {MAX_INT_BITS} bits")
    return val


def read_bytes_checked(path: Path) -> bytes:
    try:
        return path.read_bytes()
    except OSError as exc:
        raise LiftError("IO_READ_ERROR", f"failed reading {path.name}: {exc}") from exc


def read_text_checked(path: Path) -> str:
    raw = read_bytes_checked(path)
    require_ok(b"\r" not in raw, "CRLF_FORBIDDEN", f"CR byte forbidden in {path.name}")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise LiftError("UTF8_INVALID", f"invalid UTF-8 in {path.name}: {exc}") from exc


def write_bytes_checked(path: Path, data: bytes) -> None:
    try:
        path.write_bytes(data)
    except OSError as exc:
        raise LiftError("IO_WRITE_ERROR", f"failed writing {path.name}: {exc}") from exc


def load_strict_json(raw: bytes) -> Any:
    require_ok(b"\r" not in raw, "CRLF_FORBIDDEN", "CR bytes forbidden in JSON")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise LiftError("UTF8_INVALID", str(exc)) from exc

    def _reject_float(tok: str) -> Any:
        raise LiftError("FLOAT_FORBIDDEN", f"float token forbidden: {tok}")

    def _reject_const(tok: str) -> Any:
        raise LiftError("NONFINITE_JSON", f"non-finite JSON constant forbidden: {tok}")

    def _parse_int(tok: str) -> int:
        digits = tok[1:] if tok.startswith("-") else tok
        require_ok(len(digits) <= MAX_JSON_INT_DIGITS, "INT_DIGIT_LIMIT", "integer token exceeds digit bound")
        return require_strict_int(int(tok), "json_int")

    def _pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            require_ok(k not in out, "DUP_JSON_KEY", f"duplicate JSON key: {k}")
            out[k] = v
        return out

    try:
        return json.loads(
            text,
            object_pairs_hook=_pairs,
            parse_float=_reject_float,
            parse_constant=_reject_const,
            parse_int=_parse_int,
        )
    except LiftError:
        raise
    except json.JSONDecodeError as exc:
        raise LiftError("JSON_DECODE_ERROR", str(exc)) from exc


def canonical_json_bytes(obj: Any) -> bytes:
    text = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False, ensure_ascii=True)
    return (text + "\n").encode("utf-8")


def strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if type(a) is dict:
        if len(a) != len(b):
            return False
        for k, v in a.items():
            if k not in b or not strict_json_eq(v, b[k]):
                return False
        return True
    if type(a) is list:
        if len(a) != len(b):
            return False
        return all(strict_json_eq(x, y) for x, y in zip(a, b))
    return bool(a == b)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# =============================================================================
# Tier-1 Exact Two's-Complement 32-Bit Signed Arithmetic & PTX Clamp-to-32 Shifts
# =============================================================================


def in_s32(z: int) -> bool:
    require_strict_int(z, "z")
    return S32_MIN <= z <= S32_MAX


def to_s32(w: int) -> int:
    require_strict_int(w, "w")
    u = w & MASK32
    return u if u < SIGN32 else u - MOD32


def of_s32(z: int) -> int:
    require_strict_int(z, "z")
    return z & MASK32


def add_s32(a: int, b: int) -> int:
    return of_s32(to_s32(a) + to_s32(b))


def sub_s32(a: int, b: int) -> int:
    return of_s32(to_s32(a) - to_s32(b))


def mul_lo_s32(a: int, b: int) -> int:
    return of_s32(to_s32(a) * to_s32(b))


def shr_s32(a: int, sh: int) -> int:
    """Exact PTX `shr.s32` clamp-to-32 arithmetic right shift (`sh >= 32 -> 0 / -1`)."""
    u_sh = require_strict_int(sh, "sh") & MASK32
    c = u_sh if u_sh < 32 else 32
    return of_s32(to_s32(a) >> c)


def shr_u32(a: int, sh: int) -> int:
    """Exact PTX `shr.u32` clamp-to-32 logical right shift (`sh >= 32 -> 0`)."""
    u_sh = require_strict_int(sh, "sh") & MASK32
    return 0 if u_sh >= 32 else ((require_strict_int(a, "a") & MASK32) >> u_sh)


def shl_b32(a: int, sh: int) -> int:
    """Exact PTX `shl.b32` clamp-to-32 shift-left (`sh >= 32 -> 0`)."""
    u_sh = require_strict_int(sh, "sh") & MASK32
    return 0 if u_sh >= 32 else (((require_strict_int(a, "a") & MASK32) << u_sh) & MASK32)


def min_s32(a: int, b: int) -> int:
    return a & MASK32 if to_s32(a) <= to_s32(b) else b & MASK32


def max_s32(a: int, b: int) -> int:
    return b & MASK32 if to_s32(a) <= to_s32(b) else a & MASK32


def clamp_int(x: int, lo: int, hi: int) -> int:
    require_ok(lo <= hi, "TIER1_INVALID_CLAMP_BOUNDS", "lo must be <= hi")
    v = lo if x <= lo else x
    return v if v <= hi else hi


def quant_scale_shift_checked(x: int, mult: int, bias: int, shift_bits: int, lo: int, hi: int) -> int:
    for nm, val in (("x", x), ("mult", mult), ("bias", bias), ("shift_bits", shift_bits), ("lo", lo), ("hi", hi)):
        require_strict_int(val, nm)
    require_ok(0 <= shift_bits < 32, "TIER1_BAD_SHIFT", "shift_bits must be in 0..31")
    require_ok(in_s32(x) and in_s32(mult) and in_s32(bias), "TIER1_INPUT_OUT_OF_S32", "inputs must fit s32")
    require_ok(in_s32(lo) and in_s32(hi) and lo <= hi, "TIER1_INVALID_CLAMP_BOUNDS", "clamp bounds invalid")
    prod = x * mult
    require_ok(in_s32(prod), "TIER1_MUL_OVERFLOW", "x * mult overflows signed 32-bit")
    acc = prod + bias
    require_ok(in_s32(acc), "TIER1_ADD_OVERFLOW", "x * mult + bias overflows signed 32-bit")
    hw = min_s32(
        max_s32(
            shr_s32(add_s32(mul_lo_s32(of_s32(x), of_s32(mult)), of_s32(bias)), shift_bits),
            of_s32(lo),
        ),
        of_s32(hi),
    )
    return to_s32(hw)


def check_int8_dot_acc_cliff(k_len: int) -> int:
    require_strict_int(k_len, "k_len")
    require_ok(k_len >= 0, "TIER1_NEGATIVE_K", "dot length must be non-negative")
    peak = k_len * 127 * 127
    require_ok(in_s32(peak) and in_s32(-peak), "TIER1_INT8_DOT_OVERFLOW", "INT8 dot accumulation overflows s32")
    return peak


def eval_lop3_u32(imm8: int, a: int, b: int, c: int) -> int:
    ua = a & MASK32
    ub = b & MASK32
    uc = c & MASK32
    na = (~ua) & MASK32
    nb = (~ub) & MASK32
    nc = (~uc) & MASK32
    terms = (
        na & nb & nc,
        na & nb & uc,
        na & ub & nc,
        na & ub & uc,
        ua & nb & nc,
        ua & nb & uc,
        ua & ub & nc,
        ua & ub & uc,
    )
    out = 0
    for idx, term in enumerate(terms):
        if ((imm8 >> idx) & 1) == 1:
            out |= term
    return out & MASK32


def folded_upper_parity_spec(w: int) -> int:
    u = w & MASK32
    return ((u >> 1) ^ (u >> 2) ^ (u >> 3)) & 1


# =============================================================================
# Tier-2 Independent Sylvester Walsh-Hadamard Algebra
# =============================================================================


def wht_matvec_exact(k: int, vec: list[int]) -> list[int]:
    require_strict_int(k, "k")
    require_ok(1 <= k <= 6, "WHT_BAD_K", "k must be in 1..6")
    n = 1 << k
    require_ok(len(vec) == n, "WHT_BAD_LEN", f"expected vector of length {n}")
    for x in vec:
        require_strict_int(x, "vec_elem")
    out: list[int] = []
    for i in range(n):
        acc = 0
        for j in range(n):
            sign = 1 if ((i & j).bit_count() & 1) == 0 else -1
            acc += sign * vec[j]
        out.append(acc)
    return out


def check_wht_no_overflow_bound(k: int, bound: int) -> int:
    require_strict_int(k, "k")
    require_strict_int(bound, "bound")
    require_ok(1 <= k <= 6, "WHT_BAD_K", "k must be in 1..6")
    require_ok(bound >= 0, "WHT_NEGATIVE_BOUND", "bound must be non-negative")
    peak = (1 << k) * bound
    require_ok(peak < SIGN32, "WHT_OVERFLOW_BOUND", f"2^{k} * {bound} reaches or exceeds 2^31")
    return peak


def check_wht_invariants(k: int, vec: list[int], y_out: list[int], y_inv: list[int] | None) -> int:
    """Independent algebraic gate on WHT output: unconditional exact-Q Parseval, infinity-norm peak, involution."""
    n = 1 << k
    bound = max((abs(v) for v in vec), default=0)
    y_peak = max((abs(v) for v in y_out), default=0)
    require_ok(y_peak <= n * bound, "WHT_PEAK_EXCEEDED", "peak exceeded N * B")
    norm_x = sum(v * v for v in vec)
    norm_y = sum(v * v for v in y_out)
    require_ok(Fraction(norm_y, n) == Fraction(norm_x, 1), "WHT_PARSEVAL_MISMATCH", "exact Q Parseval mismatch")
    if y_inv is not None:
        require_ok(y_inv == [n * v for v in vec], "WHT_INVOLUTION_MISMATCH", "two-pass PTX involution mismatch")
    return y_peak


# =============================================================================
# Independent Real PTX Grammar Parser & Lockstep Warp/CTA Simulator
# =============================================================================


def _parse_reg_checked(tok: str, pattern: re.Pattern[str], bank: str, budgets: dict[str, int], bad_code: str) -> int:
    m = pattern.match(tok)
    require_ok(m is not None, bad_code, f"invalid {bank} register: {tok}")
    idx = int(m.group(1))
    budget = budgets.get(bank, 0)
    require_ok(0 <= idx < budget, "PTX_REG_UNDECLARED", f"register {tok} outside declared {bank} budget {budget}")
    return idx


def _parse_bracket_reg64(tok: str, budgets: dict[str, int]) -> int:
    require_ok(tok.startswith("[") and tok.endswith("]"), "PTX_BAD_ADDR", f"expected bracketed addr: {tok}")
    return _parse_reg_checked(tok[1:-1], _REG64_RE, "rd", budgets, "PTX_BAD_REG64")


def _parse_uint(tok: str) -> int:
    if tok.startswith("0x"):
        hex_digits = tok[2:]
        require_ok(len(hex_digits) > 0 and all(c in "0123456789abcdefABCDEF" for c in hex_digits), "PTX_BAD_IMM", tok)
        val = int(hex_digits, 16)
    else:
        require_ok(tok.isdigit(), "PTX_BAD_IMM", f"invalid unsigned immediate: {tok}")
        val = int(tok, 10)
    require_ok(0 <= val < MOD32, "PTX_BAD_IMM", f"immediate out of u32 range: {tok}")
    return val


def _check_lane_idx(idx: int, n: int, code: str) -> int:
    require_ok(0 <= idx < n, code, f"lane/memory index {idx} out of 0..{n - 1}")
    return idx


def parse_ptx_module(text: str) -> dict[str, Any]:
    require_ok("\r" not in text, "CRLF_FORBIDDEN", "PTX text must be LF-only")
    lines = [ln.strip() for ln in text.splitlines() if ln.strip() != ""]
    require_ok(len(lines) >= 3, "PTX_TOO_SHORT", "PTX module too short")
    require_ok(lines[0].startswith(".version "), "PTX_BAD_HEADER", "missing .version")
    require_ok(lines[1].startswith(".target "), "PTX_BAD_HEADER", "missing .target")
    require_ok(lines[2] == ".address_size 64", "PTX_BAD_HEADER", "missing .address_size 64")
    version = lines[0].split()[1]
    target = lines[1].split()[1]
    require_ok(target in ("sm_90", "sm_120"), "PTX_UNSUPPORTED_TARGET", f"unsupported target: {target}")
    expected_ver = "8.7" if target == "sm_120" else "8.5"
    require_ok(version == expected_ver, "PTX_TARGET_VERSION_MISMATCH", f"{target} requires PTX {expected_ver}, got {version}")

    entries: dict[str, dict[str, Any]] = {}
    i = 3
    while i < len(lines):
        m_hdr = _ENTRY_HDR_RE.match(lines[i])
        require_ok(m_hdr is not None, "PTX_BAD_ENTRY", f"expected .visible .entry header at: {lines[i]}")
        fn_name = m_hdr.group(1)
        require_ok(fn_name not in entries, "PTX_DUP_ENTRY", f"duplicate entry: {fn_name}")
        params = [p.strip() for p in m_hdr.group(2).split(",") if p.strip() != ""]
        param_names = {p.split()[-1] for p in params}
        i += 1
        require_ok(i < len(lines), "PTX_MISSING_REQNTID", f"missing .reqntid for {fn_name}")
        m_req = _REQNTID_RE.match(lines[i])
        require_ok(m_req is not None, "PTX_MISSING_REQNTID", f"expected .reqntid after entry header: {lines[i]}")
        reqntid = (int(m_req.group(1)), int(m_req.group(2)), int(m_req.group(3)))
        require_ok(reqntid[0] >= 1 and reqntid[1] >= 1 and reqntid[2] >= 1, "PTX_BAD_REQNTID", lines[i])
        i += 1
        require_ok(i < len(lines) and lines[i] == "{", "PTX_BAD_ENTRY", f"expected '{{' for {fn_name}")
        i += 1

        has_smem = False
        budgets: dict[str, int] = {}
        insns: list[tuple[Any, ...]] = []
        closed = False
        while i < len(lines):
            ln = lines[i]
            i += 1
            if ln == "}":
                closed = True
                break
            if ln.startswith(".shared "):
                require_ok(ln == ".shared .align 4 .b32 smem[64];", "PTX_BAD_SMEM_DECL", f"unexpected smem decl: {ln}")
                has_smem = True
                continue
            if ln.startswith(".reg "):
                m_reg = _REG_DECL_RE.match(ln)
                require_ok(m_reg is not None, "PTX_BAD_REG_DECL", ln)
                ty, bank, cnt_str = m_reg.group(1), m_reg.group(2), m_reg.group(3)
                expected_bank, max_cnt = _REG_MAX_LIMITS[ty]
                cnt = int(cnt_str)
                require_ok(bank == expected_bank and 1 <= cnt <= max_cnt, "PTX_BAD_REG_DECL", ln)
                require_ok(bank not in budgets, "PTX_DUP_REG_DECL", ln)
                budgets[bank] = cnt
                continue
            require_ok(ln.endswith(";"), "PTX_MISSING_SEMI", f"missing semicolon: {ln}")
            toks = [t for t in ln[:-1].replace(",", " ").split() if t != ""]
            guard_pred: int | None = None
            if len(toks) > 0 and toks[0].startswith("@"):
                guard_pred = _parse_reg_checked(toks[0][1:], _PRED_RE, "p", budgets, "PTX_BAD_PRED")
                toks = toks[1:]
            require_ok(len(toks) > 0, "PTX_BAD_OPCODE", ln)
            op = toks[0]
            require_ok(op in _PTX_ARITY, "PTX_BAD_OPCODE", f"unsupported PTX opcode: {op}")
            require_ok(len(toks) == _PTX_ARITY[op], "PTX_BAD_ARITY", ln)
            if guard_pred is not None:
                require_ok(op in ("ld.global.u32", "st.global.u32"), "PTX_UNEXPECTED_GUARD", ln)
            if op == "ld.param.u64":
                require_ok(toks[2].startswith("[") and toks[2].endswith("]") and toks[2][1:-1] in param_names, "PTX_BAD_PARAM", ln)
                insns.append(("ld.param.u64", _parse_reg_checked(toks[1], _REG64_RE, "rd", budgets, "PTX_BAD_REG64"), toks[2]))
            elif op == "ld.param.u32":
                require_ok(toks[2].startswith("[param_") and toks[2].endswith("]") and toks[2][1:-1] in param_names, "PTX_BAD_PARAM", ln)
                insns.append(("ld.param.u32", _parse_reg_checked(toks[1], _REG32_RE, "r", budgets, "PTX_BAD_REG"), int(toks[2][7:-1])))
            elif op == "mov.u32":
                dst = _parse_reg_checked(toks[1], _REG32_RE, "r", budgets, "PTX_BAD_REG")
                if toks[2] == "%tid.x":
                    insns.append(("mov.tid.x", dst))
                elif toks[2].startswith("%r"):
                    insns.append(("mov.u32.reg", dst, _parse_reg_checked(toks[2], _REG32_RE, "r", budgets, "PTX_BAD_REG")))
                else:
                    insns.append(("mov.u32.imm", dst, _parse_uint(toks[2])))
            elif op == "mov.u64":
                require_ok(toks[2] == "smem", "PTX_BAD_SYM", ln)
                insns.append(("mov.u64.smem", _parse_reg_checked(toks[1], _REG64_RE, "rd", budgets, "PTX_BAD_REG64")))
            elif op == "mul.wide.u32":
                require_ok(toks[3] == "4", "PTX_BAD_STRIDE", ln)
                insns.append((
                    "mul.wide.u32",
                    _parse_reg_checked(toks[1], _REG64_RE, "rd", budgets, "PTX_BAD_REG64"),
                    _parse_reg_checked(toks[2], _REG32_RE, "r", budgets, "PTX_BAD_REG"),
                    4,
                ))
            elif op == "add.u64":
                insns.append((
                    "add.u64",
                    _parse_reg_checked(toks[1], _REG64_RE, "rd", budgets, "PTX_BAD_REG64"),
                    _parse_reg_checked(toks[2], _REG64_RE, "rd", budgets, "PTX_BAD_REG64"),
                    _parse_reg_checked(toks[3], _REG64_RE, "rd", budgets, "PTX_BAD_REG64"),
                ))
            elif op == "ld.global.u32":
                insns.append((
                    "ld.global.u32",
                    _parse_reg_checked(toks[1], _REG32_RE, "r", budgets, "PTX_BAD_REG"),
                    _parse_bracket_reg64(toks[2], budgets),
                    guard_pred,
                ))
            elif op == "st.global.u32":
                insns.append((
                    "st.global.u32",
                    _parse_bracket_reg64(toks[1], budgets),
                    _parse_reg_checked(toks[2], _REG32_RE, "r", budgets, "PTX_BAD_REG"),
                    guard_pred,
                ))
            elif op == "st.shared.u32":
                require_ok(has_smem, "PTX_UNDECLARED_SMEM", ln)
                insns.append((
                    "st.shared.u32",
                    _parse_bracket_reg64(toks[1], budgets),
                    _parse_reg_checked(toks[2], _REG32_RE, "r", budgets, "PTX_BAD_REG"),
                ))
            elif op == "ld.shared.u32":
                require_ok(has_smem, "PTX_UNDECLARED_SMEM", ln)
                insns.append((
                    "ld.shared.u32",
                    _parse_reg_checked(toks[1], _REG32_RE, "r", budgets, "PTX_BAD_REG"),
                    _parse_bracket_reg64(toks[2], budgets),
                ))
            elif op == "bar.sync":
                require_ok(toks[1] == "0", "PTX_BAD_BARRIER", ln)
                insns.append(("bar.sync", 0))
            elif op == "shfl.sync.bfly.b32":
                dst = _parse_reg_checked(toks[1], _REG32_RE, "r", budgets, "PTX_BAD_REG")
                src = _parse_reg_checked(toks[2], _REG32_RE, "r", budgets, "PTX_BAD_REG")
                mask = _parse_uint(toks[3])
                clamp = _parse_uint(toks[4])
                membermask = _parse_uint(toks[5])
                require_ok(clamp == 31, "PTX_BAD_SHFL_CLAMP", ln)
                require_ok(1 <= mask < 32, "PTX_SHFL_MASK_OUT_OF_WARP", f"shfl mask {mask} cannot cross 32-lane warp")
                insns.append(("shfl.sync.bfly.b32", dst, src, mask, membermask))
            elif op in ("add.s32", "sub.s32", "mul.lo.s32", "min.s32", "max.s32"):
                insns.append((
                    op,
                    _parse_reg_checked(toks[1], _REG32_RE, "r", budgets, "PTX_BAD_REG"),
                    _parse_reg_checked(toks[2], _REG32_RE, "r", budgets, "PTX_BAD_REG"),
                    _parse_reg_checked(toks[3], _REG32_RE, "r", budgets, "PTX_BAD_REG"),
                ))
            elif op in ("shr.s32", "shr.u32"):
                insns.append((
                    op,
                    _parse_reg_checked(toks[1], _REG32_RE, "r", budgets, "PTX_BAD_REG"),
                    _parse_reg_checked(toks[2], _REG32_RE, "r", budgets, "PTX_BAD_REG"),
                    _parse_uint(toks[3]),
                ))
            elif op in ("and.b32", "or.b32", "xor.b32", "shl.b32"):
                dst = _parse_reg_checked(toks[1], _REG32_RE, "r", budgets, "PTX_BAD_REG")
                lhs = _parse_reg_checked(toks[2], _REG32_RE, "r", budgets, "PTX_BAD_REG")
                if toks[3].startswith("%r"):
                    insns.append((op + ".reg", dst, lhs, _parse_reg_checked(toks[3], _REG32_RE, "r", budgets, "PTX_BAD_REG")))
                else:
                    insns.append((op + ".imm", dst, lhs, _parse_uint(toks[3])))
            elif op == "lop3.b32":
                imm8 = _parse_uint(toks[5])
                require_ok(imm8 < 256, "PTX_BAD_IMM8", ln)
                insns.append((
                    "lop3.b32",
                    _parse_reg_checked(toks[1], _REG32_RE, "r", budgets, "PTX_BAD_REG"),
                    _parse_reg_checked(toks[2], _REG32_RE, "r", budgets, "PTX_BAD_REG"),
                    _parse_reg_checked(toks[3], _REG32_RE, "r", budgets, "PTX_BAD_REG"),
                    _parse_reg_checked(toks[4], _REG32_RE, "r", budgets, "PTX_BAD_REG"),
                    imm8,
                ))
            elif op == "popc.b32":
                insns.append((
                    "popc.b32",
                    _parse_reg_checked(toks[1], _REG32_RE, "r", budgets, "PTX_BAD_REG"),
                    _parse_reg_checked(toks[2], _REG32_RE, "r", budgets, "PTX_BAD_REG"),
                ))
            elif op in ("setp.eq.u32", "setp.ne.u32", "setp.lt.s32", "setp.lt.u32"):
                pd = _parse_reg_checked(toks[1], _PRED_RE, "p", budgets, "PTX_BAD_PRED")
                lhs = _parse_reg_checked(toks[2], _REG32_RE, "r", budgets, "PTX_BAD_REG")
                if toks[3].startswith("%r"):
                    insns.append((op + ".reg", pd, lhs, _parse_reg_checked(toks[3], _REG32_RE, "r", budgets, "PTX_BAD_REG")))
                else:
                    insns.append((op + ".imm", pd, lhs, _parse_uint(toks[3])))
            elif op == "selp.b32":
                dst = _parse_reg_checked(toks[1], _REG32_RE, "r", budgets, "PTX_BAD_REG")
                ps = _parse_reg_checked(toks[4], _PRED_RE, "p", budgets, "PTX_BAD_PRED")
                if toks[2].startswith("%r"):
                    insns.append((
                        "selp.b32.reg",
                        dst,
                        _parse_reg_checked(toks[2], _REG32_RE, "r", budgets, "PTX_BAD_REG"),
                        _parse_reg_checked(toks[3], _REG32_RE, "r", budgets, "PTX_BAD_REG"),
                        ps,
                    ))
                else:
                    insns.append(("selp.b32.imm", dst, _parse_uint(toks[2]), _parse_uint(toks[3]), ps))
            else:
                insns.append(("ret",))
        require_ok(closed, "PTX_UNCLOSED_ENTRY", f"unclosed entry {fn_name}")
        entries[fn_name] = {
            "params": params,
            "reqntid": reqntid,
            "reg_budgets": budgets,
            "has_smem": has_smem,
            "insns": insns,
        }
    require_ok(len(entries) > 0, "PTX_NO_ENTRIES", "no entry functions found")
    return {"version": version, "target": target, "entries": entries}


def simulate_tier1_entry(entry: dict[str, Any], param_u32s: list[int]) -> int:
    require_ok(entry["reqntid"] == (1, 1, 1), "PTX_BAD_REQNTID", "Tier-1 kernel requires .reqntid 1, 1, 1")
    regs = [0] * entry["reg_budgets"].get("r", 0)
    preds = [False] * entry["reg_budgets"].get("p", 0)
    out_val: int | None = None
    for insn in entry["insns"]:
        op = insn[0]
        if op == "ld.param.u64":
            continue
        if op == "ld.param.u32":
            regs[insn[1]] = param_u32s[insn[2]] & MASK32
        elif op == "mov.u32.imm":
            regs[insn[1]] = insn[2] & MASK32
        elif op == "mov.u32.reg":
            regs[insn[1]] = regs[insn[2]] & MASK32
        elif op == "and.b32.reg":
            regs[insn[1]] = regs[insn[2]] & regs[insn[3]]
        elif op == "and.b32.imm":
            regs[insn[1]] = regs[insn[2]] & insn[3]
        elif op == "or.b32.reg":
            regs[insn[1]] = regs[insn[2]] | regs[insn[3]]
        elif op == "xor.b32.reg":
            regs[insn[1]] = regs[insn[2]] ^ regs[insn[3]]
        elif op == "shl.b32.imm":
            regs[insn[1]] = shl_b32(regs[insn[2]], insn[3])
        elif op == "shl.b32.reg":
            regs[insn[1]] = shl_b32(regs[insn[2]], regs[insn[3]])
        elif op == "shr.u32":
            regs[insn[1]] = shr_u32(regs[insn[2]], insn[3])
        elif op == "shr.s32":
            regs[insn[1]] = shr_s32(regs[insn[2]], insn[3])
        elif op == "lop3.b32":
            regs[insn[1]] = eval_lop3_u32(insn[5], regs[insn[2]], regs[insn[3]], regs[insn[4]])
        elif op == "popc.b32":
            regs[insn[1]] = (regs[insn[2]] & MASK32).bit_count()
        elif op == "setp.eq.u32.reg":
            preds[insn[1]] = (regs[insn[2]] & MASK32) == (regs[insn[3]] & MASK32)
        elif op == "setp.ne.u32.imm":
            preds[insn[1]] = (regs[insn[2]] & MASK32) != (insn[3] & MASK32)
        elif op == "setp.lt.s32.reg":
            preds[insn[1]] = to_s32(regs[insn[2]]) < to_s32(regs[insn[3]])
        elif op == "selp.b32.reg":
            regs[insn[1]] = regs[insn[2]] if preds[insn[4]] else regs[insn[3]]
        elif op == "selp.b32.imm":
            regs[insn[1]] = insn[2] if preds[insn[4]] else insn[3]
        elif op == "add.s32":
            regs[insn[1]] = add_s32(regs[insn[2]], regs[insn[3]])
        elif op == "sub.s32":
            regs[insn[1]] = sub_s32(regs[insn[2]], regs[insn[3]])
        elif op == "mul.lo.s32":
            regs[insn[1]] = mul_lo_s32(regs[insn[2]], regs[insn[3]])
        elif op == "min.s32":
            regs[insn[1]] = min_s32(regs[insn[2]], regs[insn[3]])
        elif op == "max.s32":
            regs[insn[1]] = max_s32(regs[insn[2]], regs[insn[3]])
        elif op == "st.global.u32":
            out_val = regs[insn[2]] & MASK32
        elif op == "ret":
            break
        else:
            raise LiftError("PTX_SIM_UNHANDLED", f"unhandled Tier-1 simulator op: {op}")
    require_ok(out_val is not None, "PTX_NO_OUTPUT", "Tier-1 kernel did not store output")
    return out_val


def simulate_wht_entry(entry: dict[str, Any], k: int, x_vec: list[int]) -> list[int]:
    n = 1 << k
    require_ok(len(x_vec) == n, "WHT_BAD_LEN", f"expected {n} inputs")
    cta_threads, req_y, req_z = entry["reqntid"]
    require_ok(req_y == 1 and req_z == 1 and cta_threads >= n, "PTX_BAD_REQNTID", f"invalid WHT .reqntid {entry['reqntid']}")

    in_base = 0x10000
    out_base = 0x20000
    smem_base = 0x30000
    in_mem = [of_s32(v) for v in x_vec]
    out_mem = [0] * n
    smem_pending = [0] * cta_threads
    smem_visible = [0] * cta_threads
    smem_dirty = False

    r32_n = entry["reg_budgets"].get("r", 0)
    r64_n = entry["reg_budgets"].get("rd", 0)
    p_n = entry["reg_budgets"].get("p", 0)
    r32 = [[0] * r32_n for _ in range(cta_threads)]
    r64 = [[0] * r64_n for _ in range(cta_threads)]
    preds = [[False] * p_n for _ in range(cta_threads)]

    for insn in entry["insns"]:
        op = insn[0]
        if op == "ld.param.u64":
            val = in_base if insn[2] == "[in_ptr]" else out_base
            for t in range(cta_threads):
                r64[t][insn[1]] = val
        elif op == "mov.tid.x":
            for t in range(cta_threads):
                r32[t][insn[1]] = t
        elif op == "mov.u32.imm":
            for t in range(cta_threads):
                r32[t][insn[1]] = insn[2] & MASK32
        elif op == "mov.u64.smem":
            for t in range(cta_threads):
                r64[t][insn[1]] = smem_base
        elif op == "mul.wide.u32":
            for t in range(cta_threads):
                r64[t][insn[1]] = r32[t][insn[2]] * insn[3]
        elif op == "add.u64":
            for t in range(cta_threads):
                r64[t][insn[1]] = r64[t][insn[2]] + r64[t][insn[3]]
        elif op == "setp.lt.u32.imm":
            for t in range(cta_threads):
                preds[t][insn[1]] = (r32[t][insn[2]] & MASK32) < (insn[3] & MASK32)
        elif op == "ld.global.u32":
            guard = insn[3]
            for t in range(cta_threads):
                if guard is None or preds[t][guard]:
                    off = _check_lane_idx((r64[t][insn[2]] - in_base) >> 2, n, "PTX_OOB_MEM")
                    r32[t][insn[1]] = in_mem[off]
        elif op == "st.global.u32":
            guard = insn[3]
            for t in range(cta_threads):
                if guard is None or preds[t][guard]:
                    off = _check_lane_idx((r64[t][insn[1]] - out_base) >> 2, n, "PTX_OOB_MEM")
                    out_mem[off] = r32[t][insn[2]]
        elif op == "shfl.sync.bfly.b32":
            dst, src, mask, membermask = insn[1], insn[2], insn[3], insn[4]
            num_warps = (cta_threads + 31) >> 5
            for w in range(num_warps):
                warp_lanes = min(32, cta_threads - (w << 5))
                active_mask = (1 << warp_lanes) - 1
                require_ok(
                    membermask == active_mask,
                    "PTX_INVALID_MEMBERMASK",
                    f"Volta+ membermask {hex(membermask)} != warp active mask {hex(active_mask)}",
                )
            snap = [r32[t][src] for t in range(cta_threads)]
            for t in range(cta_threads):
                partner = _check_lane_idx(((t >> 5) << 5) + ((t & 31) ^ (mask & 31)), cta_threads, "PTX_OOB_MEM")
                r32[t][dst] = snap[partner]
        elif op == "st.shared.u32":
            for t in range(cta_threads):
                off = _check_lane_idx((r64[t][insn[1]] - smem_base) >> 2, cta_threads, "PTX_OOB_MEM")
                smem_pending[off] = r32[t][insn[2]]
            smem_dirty = True
        elif op == "bar.sync":
            smem_visible = list(smem_pending)
            smem_dirty = False
        elif op == "ld.shared.u32":
            require_ok(not smem_dirty, "PTX_MISSING_BARRIER", "ld.shared after st.shared without bar.sync 0")
            for t in range(cta_threads):
                off = _check_lane_idx((r64[t][insn[2]] - smem_base) >> 2, cta_threads, "PTX_OOB_MEM")
                r32[t][insn[1]] = smem_visible[off]
        elif op == "add.s32":
            for t in range(cta_threads):
                r32[t][insn[1]] = add_s32(r32[t][insn[2]], r32[t][insn[3]])
        elif op == "sub.s32":
            for t in range(cta_threads):
                r32[t][insn[1]] = sub_s32(r32[t][insn[2]], r32[t][insn[3]])
        elif op == "and.b32.imm":
            for t in range(cta_threads):
                r32[t][insn[1]] = r32[t][insn[2]] & insn[3]
        elif op == "xor.b32.imm":
            for t in range(cta_threads):
                r32[t][insn[1]] = r32[t][insn[2]] ^ insn[3]
        elif op == "setp.eq.u32.imm":
            for t in range(cta_threads):
                preds[t][insn[1]] = (r32[t][insn[2]] & MASK32) == (insn[3] & MASK32)
        elif op == "selp.b32.reg":
            for t in range(cta_threads):
                r32[t][insn[1]] = r32[t][insn[2]] if preds[t][insn[4]] else r32[t][insn[3]]
        elif op == "ret":
            break
        else:
            raise LiftError("PTX_SIM_UNHANDLED", f"unhandled WHT simulator op: {op}")
    return [to_s32(w) for w in out_mem]


def verify_wht_ptx_kernel(
    entry: dict[str, Any],
    k: int,
    vectors: list[list[int]],
    expected_reqntid: tuple[int, int, int],
) -> dict[str, Any]:
    n = 1 << k
    require_ok(entry["reqntid"] == expected_reqntid, "PTX_BAD_REQNTID", f"expected .reqntid {expected_reqntid}")
    max_peak = 0
    for vec in vectors:
        bound = max((abs(v) for v in vec), default=0)
        check_wht_no_overflow_bound(k, bound)
        y_ptx = simulate_wht_entry(entry, k, vec)
        y_ref = wht_matvec_exact(k, vec)
        require_ok(y_ptx == y_ref, "WHT_PTX_MATVEC_MISMATCH", f"PTX output differs from exact H_{n} matvec")
        y_inv = simulate_wht_entry(entry, k, y_ptx) if (n * n * bound < SIGN32) else None
        y_peak = check_wht_invariants(k, vec, y_ptx, y_inv)
        if y_peak > max_peak:
            max_peak = y_peak
    return {
        "n": n,
        "reqntid": list(entry["reqntid"]),
        "vectors_checked": len(vectors),
        "max_observed_peak": max_peak,
        "has_smem": entry["has_smem"],
        "insn_count": len(entry["insns"]),
    }


def deterministic_vectors(k: int) -> list[list[int]]:
    n = 1 << k
    v_impulse = [127 if i == 0 else 0 for i in range(n)]
    v_alt = [127 if (i & 1) == 0 else -127 for i in range(n)]
    v_ramp_i8 = [((i * 17 + 11) % 255) - 127 for i in range(n)]
    v_int16 = [32767 if (i % 3) == 0 else (-32767 if (i % 3) == 1 else 12345) for i in range(n)]
    return [v_impulse, v_alt, v_ramp_i8, v_int16]


# =============================================================================
# Lean 4.36.0 Static & Isolated Live Verification + Offline `ptxas` Gate
# =============================================================================


def _is_lean_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch == "_" or ch == "'"


def strip_lean_comments(src: str) -> str:
    """Character-by-character Lean 4 lexer stripping nested block comments (`/- ... -/`),
    line comments (`--`), char literals (`'...'`), raw strings (`r#"..."#`), plain strings,
    and string-text portions of interpolated strings (`s!"...{code}..."`, `m!"...{code}..."`,
    or any `ident!"..."`) while preserving executable code inside `{...}` interpolations."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    in_interp = False
    interp_brace_stack: list[int] = []
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_str = False
                out.append('"')
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_interp:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_interp = False
                out.append('"')
                i += 1
            elif ch == "{":
                in_interp = False
                interp_brace_stack.append(1)
                out.append("{")
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        prev = src[i - 1] if i > 0 else ""
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        elif (ch.isalpha() or ch == "_") and not _is_lean_ident_char(prev):
            if ch == "r" and nxt in ('"', "#"):
                j = i + 1
                while j < n and src[j] == "#":
                    j += 1
                if j < n and src[j] == '"':
                    hashes = j - (i + 1)
                    end_marker = '"' + ("#" * hashes)
                    end_pos = src.find(end_marker, j + 1)
                    require_ok(end_pos != -1, "LEAN_UNCLOSED_RAW_STR", "unclosed Lean raw string literal")
                    newlines = src[j + 1 : end_pos].count("\n")
                    out.append('""' + ("\n" * newlines))
                    i = end_pos + len(end_marker)
                    continue
            k = i
            while k < n and _is_lean_ident_char(src[k]):
                k += 1
            if k + 1 < n and src[k] == "!" and src[k + 1] == '"':
                in_interp = True
                out.append(src[i : k + 2])
                i = k + 2
            else:
                out.append(src[i:k])
                i = k
        elif ch == "'" and not _is_lean_ident_char(prev):
            j = i + 1
            require_ok(j < n, "LEAN_UNCLOSED_LEX", "unclosed Lean char literal")
            if src[j] == "\\":
                j += 2
            else:
                j += 1
            require_ok(j < n and src[j] == "'", "LEAN_UNCLOSED_LEX", "malformed Lean char literal")
            out.append("' '")
            i = j + 1
        elif ch == '"':
            in_str = True
            out.append('"')
            i += 1
        elif ch == "{" and len(interp_brace_stack) > 0:
            interp_brace_stack[-1] += 1
            out.append(ch)
            i += 1
        elif ch == "}" and len(interp_brace_stack) > 0:
            interp_brace_stack[-1] -= 1
            out.append(ch)
            if interp_brace_stack[-1] == 0:
                interp_brace_stack.pop()
                in_interp = True
            i += 1
        else:
            out.append(ch)
            i += 1
    require_ok(
        depth == 0 and not in_str and not in_interp and len(interp_brace_stack) == 0,
        "LEAN_UNCLOSED_LEX",
        "unclosed Lean comment, string, or interpolation",
    )
    return "".join(out)


def parse_and_validate_lakefile_toml(text: str) -> dict[str, Any]:
    try:
        data = tomllib.loads(text)
    except tomllib.TOMLDecodeError as exc:
        raise LiftError("LEAN_LAKEFILE_PARSE_ERROR", str(exc)) from exc
    require_ok(
        set(data.keys()) == ALLOWED_LAKEFILE_TOP_KEYS,
        "LEAN_LAKEFILE_FORBIDDEN_KEY",
        f"unexpected lakefile.toml keys: {sorted(data.keys())}",
    )
    require_ok(data["name"] == "HoloEmitLift", "LEAN_LAKEFILE_BAD_CONFIG", "unexpected package name")
    require_ok(
        data["defaultTargets"] == ["HoloEmitLift", "holoemit-lift-dump"],
        "LEAN_LAKEFILE_BAD_CONFIG",
        "unexpected defaultTargets",
    )
    libs = data["lean_lib"]
    exes = data["lean_exe"]
    require_ok(type(libs) is list and len(libs) == 1 and type(libs[0]) is dict, "LEAN_LAKEFILE_BAD_CONFIG", "bad lean_lib")
    require_ok(set(libs[0].keys()) == {"name"} and libs[0]["name"] == "HoloEmitLift", "LEAN_LAKEFILE_FORBIDDEN_KEY", "bad lean_lib entry")
    require_ok(type(exes) is list and len(exes) == 1 and type(exes[0]) is dict, "LEAN_LAKEFILE_BAD_CONFIG", "bad lean_exe")
    require_ok(
        set(exes[0].keys()) == {"name", "root"}
        and exes[0]["name"] == "holoemit-lift-dump"
        and exes[0]["root"] == "HoloEmitLiftDump",
        "LEAN_LAKEFILE_FORBIDDEN_KEY",
        "bad lean_exe entry",
    )
    return data


def audit_lean_static(study_dir: Path) -> dict[str, Any]:
    tc_path = study_dir.joinpath("lean", "lean-toolchain")
    mf_path = study_dir.joinpath("lean", "lake-manifest.json")
    lf_path = study_dir.joinpath("lean", "lakefile.toml")
    tc_raw = read_bytes_checked(tc_path)
    tc = read_text_checked(tc_path).strip()
    require_ok(tc == EXPECTED_TOOLCHAIN, "LEAN_TOOLCHAIN_MISMATCH", f"expected {EXPECTED_TOOLCHAIN}, got {tc}")
    mf_raw = read_bytes_checked(mf_path)
    mf = load_strict_json(mf_raw)
    require_ok(
        type(mf) is dict and type(mf.get("packages")) is list and len(mf["packages"]) == 0,
        "LEAN_NONEMPTY_PACKAGES",
        "lake-manifest packages must be []",
    )
    lf_raw = read_bytes_checked(lf_path)
    lf_text = read_text_checked(lf_path)
    parse_and_validate_lakefile_toml(lf_text)

    file_shas: dict[str, str] = {
        "lean/lean-toolchain": sha256_bytes(tc_raw),
        "lean/lake-manifest.json": sha256_bytes(mf_raw),
        "lean/lakefile.toml": sha256_bytes(lf_raw),
    }
    declared: list[str] = []
    for rel in LEAN_SOURCE_FILES:
        fpath = study_dir.joinpath(*rel.split("/"))
        raw = read_bytes_checked(fpath)
        text = read_text_checked(fpath)
        cleaned = strip_lean_comments(text)
        require_ok(_FORBIDDEN_LEAN_RE.search(cleaned) is None, "LEAN_FORBIDDEN_TOKEN", f"forbidden Lean token in {rel}")
        file_shas[rel] = sha256_bytes(raw)
        if rel.startswith("lean/HoloEmitLift/"):
            declared.extend(_PUB_THM_RE.findall(cleaned))

    verify_cleaned = strip_lean_comments(read_text_checked(study_dir.joinpath("lean", "VerifyAxioms.lean")))
    audited = _PRINT_AX_RE.findall(verify_cleaned)
    require_ok(len(declared) == EXPECTED_LEAN_THEOREM_COUNT, "LEAN_THM_COUNT_MISMATCH", f"expected {EXPECTED_LEAN_THEOREM_COUNT}, got {len(declared)}")
    require_ok(set(declared) == set(audited) and len(audited) == len(declared), "LEAN_VERIFY_AXIOMS_MISMATCH", "VerifyAxioms coverage mismatch")
    return {
        "toolchain": tc,
        "packages_count": 0,
        "lakefile_whitelisted": True,
        "public_theorem_count": len(declared),
        "verify_axioms_covered": len(audited),
        "file_shas": file_shas,
    }


def _find_tool(name: str, extra_paths: tuple[str, ...]) -> str:
    found = shutil.which(name)
    if found is not None:
        return found
    for p in extra_paths:
        if Path(p).is_file():
            return p
    raise LiftError("TOOL_NOT_FOUND", f"required tool not found: {name}")


def _run_checked_cmd(
    cmd: list[str],
    cwd: Path | None,
    env: dict[str, str],
    err_code: str,
    timeout: int = 180,
) -> subprocess.CompletedProcess[str]:
    try:
        res = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout)
    except (OSError, subprocess.SubprocessError) as exc:
        raise LiftError(err_code, f"command execution failed: {exc}") from exc
    require_ok(res.returncode == 0, err_code, res.stderr[-400:])
    return res


def parse_verify_axioms_stdout(stdout: str, expected_thms: int) -> dict[str, int]:
    ax_lines = [ln.strip() for ln in stdout.splitlines() if ln.strip() != ""]
    require_ok(len(ax_lines) == expected_thms, "LEAN_AXIOM_LINE_COUNT", f"expected {expected_thms}, got {len(ax_lines)}")
    zero_ax = 0
    propext_only = 0
    pq_count = 0
    for ln in ax_lines:
        m = _AX_LINE_RE.match(ln)
        require_ok(m is not None, "LEAN_AXIOM_PARSE_FAIL", ln)
        if m.group(2) is None:
            zero_ax += 1
        else:
            axs = {a.strip() for a in m.group(2).split(",") if a.strip() != ""}
            require_ok(axs.issubset(ALLOWED_AXIOMS), "LEAN_FORBIDDEN_AXIOM", f"forbidden axiom in {ln}")
            if axs == {"propext"}:
                propext_only += 1
            else:
                pq_count += 1
    return {
        "zero_axiom_count": zero_ax,
        "propext_only_count": propext_only,
        "propext_quot_count": pq_count,
        "forbidden_axiom_count": 0,
    }


def parse_ptxas_output(combined: str, fname: str) -> dict[str, Any]:
    fns = _PTXAS_FN_RE.findall(combined)
    spills = _PTXAS_SPILL_RE.findall(combined)
    regs = _PTXAS_REGS_RE.findall(combined)
    require_ok(len(fns) > 0 and len(fns) == len(spills) == len(regs), "PTXAS_PARSE_FAIL", fname)
    fn_map: dict[str, Any] = {}
    for fn_nm, (st_b, sp_st, sp_ld), (nreg, nbar, nsmem) in zip(fns, spills, regs):
        stack_i = int(st_b)
        spill_st_i = int(sp_st)
        spill_ld_i = int(sp_ld)
        reg_i = int(nreg)
        bar_i = int(nbar)
        smem_i = int(nsmem) if nsmem != "" else 0
        require_ok(stack_i == 0 and spill_st_i == 0 and spill_ld_i == 0, "PTXAS_NONZERO_SPILL", f"{fname}:{fn_nm}")
        require_ok(reg_i <= 48, "PTXAS_REG_BUDGET", f"{fname}:{fn_nm} used {reg_i} regs")
        fn_map[fn_nm] = {
            "registers": reg_i,
            "barriers": bar_i,
            "smem_bytes": smem_i,
            "stack_bytes": 0,
            "spill_stores": 0,
            "spill_loads": 0,
        }
    return fn_map


def verify_emitter_ptx_parity(emitted_stdout: str, disk_bytes: bytes, fname: str) -> None:
    require_ok(
        emitted_stdout.encode("utf-8") == disk_bytes,
        "PTX_EMITTER_PARITY_MISMATCH",
        f"emitted_ptx/{fname} differs from holoemit-lift-dump output",
    )


def run_live_lean_audit(study_dir: Path, expected_thms: int) -> dict[str, Any]:
    lake_bin = _find_tool(
        "lake",
        (str(Path.home().joinpath(".local", "bin", "lake")), str(Path.home().joinpath(".elan", "bin", "lake"))),
    )
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    with tempfile.TemporaryDirectory(prefix="holoemit_lift_lean_") as tmp:
        tmp_lean = Path(tmp).joinpath("lean")
        shutil.copytree(study_dir.joinpath("lean"), tmp_lean, ignore=shutil.ignore_patterns(".lake"))
        _run_checked_cmd([lake_bin, "build", "-R"], tmp_lean, env, "LEAN_BUILD_FAIL", 180)
        for rel in LEAN_SOURCE_FILES[:-1]:
            _run_checked_cmd([lake_bin, "env", "lean", "-DwarningAsError=true", rel[5:]], tmp_lean, env, "LEAN_WARN_AS_ERR_FAIL", 120)
        ax_res = _run_checked_cmd([lake_bin, "env", "lean", "VerifyAxioms.lean"], tmp_lean, env, "LEAN_VERIFY_AXIOMS_FAIL", 120)
        ax_counts = parse_verify_axioms_stdout(ax_res.stdout, expected_thms)
        _run_checked_cmd([lake_bin, "env", "leanchecker", "--fresh", "HoloEmitLift"], tmp_lean, env, "LEANCHECKER_FAIL", 180)
        emitter_parity = 0
        for fname, _arch, _ver, _kind, _k, subcmd, _entries, _req in EXPECTED_PTX_FILES:
            dump_res = _run_checked_cmd([lake_bin, "exe", "holoemit-lift-dump", subcmd], tmp_lean, env, "LEAN_DUMP_FAIL", 60)
            disk_bytes = read_bytes_checked(study_dir.joinpath("emitted_ptx", fname))
            verify_emitter_ptx_parity(dump_res.stdout, disk_bytes, fname)
            emitter_parity += 1
        return {
            "lake_build_rc": 0,
            "warning_as_error_rc": 0,
            "verify_axioms_rc": 0,
            "leanchecker_fresh_rc": 0,
            "emitter_ptx_parity_count": emitter_parity,
            **ax_counts,
        }


def run_live_ptxas_audit(study_dir: Path) -> dict[str, Any]:
    ptxas_bin = _find_tool("ptxas", ("/opt/cuda/bin/ptxas", "/usr/local/cuda/bin/ptxas"))
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    results: dict[str, Any] = {}
    for fname, arch, _ver, _kind, _k, _subcmd, _entries, _req in EXPECTED_PTX_FILES:
        fpath = study_dir.joinpath("emitted_ptx", fname)
        res = _run_checked_cmd([ptxas_bin, f"-arch={arch}", "-v", "-o", os.devnull, str(fpath)], None, env, "PTXAS_FAIL", 60)
        fn_map = parse_ptxas_output(res.stdout + "\n" + res.stderr, fname)
        results[fname] = {"arch": arch, "rc": 0, "functions": fn_map}
    return results


# =============================================================================
# Domain-Valid Negative Falsification Controls (16/16 Semantic & Hardware Traps)
# =============================================================================


def _expect_lift_error(code: str, fn: Any) -> dict[str, Any]:
    try:
        fn()
    except LiftError as exc:
        require_ok(exc.code == code, "NC_WRONG_ERROR_CODE", f"expected {code}, got {exc.code}")
        return {"caught": True, "expected_code": code}
    raise LiftError("NC_CONTROL_SURVIVED", f"control failed to raise {code}")


def run_neg_controls(study_dir: Path) -> dict[str, Any]:
    h4_text = read_text_checked(study_dir.joinpath("emitted_ptx", "wht_h4_sm90.ptx"))
    u64_text = read_text_checked(study_dir.joinpath("emitted_ptx", "wht_u64_sm90.ptx"))
    t1_text = read_text_checked(study_dir.joinpath("emitted_ptx", "tier1_sm90.ptx"))
    lf_text = read_text_checked(study_dir.joinpath("lean", "lakefile.toml"))

    bad_mask_ptx = h4_text.replace("shfl.sync.bfly.b32 %r1, %r0, 2, 31, 0xffffffff;", "shfl.sync.bfly.b32 %r1, %r0, 1, 31, 0xffffffff;", 1)
    bad_mask_entry = parse_ptx_module(bad_mask_ptx)["entries"]["holo_wht_h4_bfly"]

    bad_sign_ptx = h4_text.replace("add.s32 %r2, %r1, %r0;\n  sub.s32 %r3, %r1, %r0;", "sub.s32 %r2, %r1, %r0;\n  add.s32 %r3, %r1, %r0;", 1)
    bad_sign_entry = parse_ptx_module(bad_sign_ptx)["entries"]["holo_wht_h4_bfly"]

    bad_shfl32_ptx = u64_text.replace("bar.sync 0;", "shfl.sync.bfly.b32 %r1, %r0, 32, 31, 0xffffffff;", 1)

    no_bar_ptx = u64_text.replace("  bar.sync 0;\n", "", 1)
    no_bar_entry = parse_ptx_module(no_bar_ptx)["entries"]["holo_wht_u64_tiled"]

    bad_op_ptx = h4_text.replace("ret;", "bogus.op.s32 %r0, %r1, %r2;\n  ret;", 1)
    bad_ver_ptx = u64_text.replace(".target sm_90", ".target sm_120", 1)

    partial_warp_ptx = h4_text.replace(".reqntid 32, 1, 1", ".reqntid 4, 1, 1", 1)
    partial_warp_entry = parse_ptx_module(partial_warp_ptx)["entries"]["holo_wht_h4_bfly"]

    unguarded_ld_ptx = h4_text.replace("@%p1 ld.global.u32 %r0, [%rd3];", "ld.global.u32 %r0, [%rd3];", 1)
    unguarded_ld_entry = parse_ptx_module(unguarded_ld_ptx)["entries"]["holo_wht_h4_bfly"]

    unhandled_t1_ptx = t1_text.replace("  ret;", "  bar.sync 0;\n  ret;", 1)
    unhandled_t1_entry = parse_ptx_module(unhandled_t1_ptx)["entries"]["holo_tier1_quant_scale_shift_s8"]

    bad_lakefile = lf_text + '\n[leanOptions]\nautoImplicit = true\n'

    controls: dict[str, dict[str, Any]] = {
        "NC01_CORRUPT_BFLY_LANE_MASK": _expect_lift_error(
            "WHT_PTX_MATVEC_MISMATCH",
            lambda: verify_wht_ptx_kernel(bad_mask_entry, 2, [[1, 2, 3, 4]], (32, 1, 1)),
        ),
        "NC02_WRONG_SIGN_ADD_SUB": _expect_lift_error(
            "WHT_PTX_MATVEC_MISMATCH",
            lambda: verify_wht_ptx_kernel(bad_sign_entry, 2, [[1, 2, 3, 4]], (32, 1, 1)),
        ),
        "NC03_SHFL_CROSS_WARP_MASK32": _expect_lift_error(
            "PTX_SHFL_MASK_OUT_OF_WARP",
            lambda: parse_ptx_module(bad_shfl32_ptx),
        ),
        "NC04_MISSING_BARRIER_U64": _expect_lift_error(
            "PTX_MISSING_BARRIER",
            lambda: simulate_wht_entry(no_bar_entry, 6, [1] * 64),
        ),
        "NC05_BAD_PTX_OPCODE": _expect_lift_error(
            "PTX_BAD_OPCODE",
            lambda: parse_ptx_module(bad_op_ptx),
        ),
        "NC06_TIER1_MUL_OVERFLOW": _expect_lift_error(
            "TIER1_MUL_OVERFLOW",
            lambda: quant_scale_shift_checked(100000, 30000, 0, 8, -128, 127),
        ),
        "NC07_TIER1_ADD_OVERFLOW": _expect_lift_error(
            "TIER1_ADD_OVERFLOW",
            lambda: quant_scale_shift_checked(S32_MAX, 1, 1, 8, -128, 127),
        ),
        "NC08_WHT_BOUND_OVERFLOW": _expect_lift_error(
            "WHT_OVERFLOW_BOUND",
            lambda: check_wht_no_overflow_bound(6, 33554432),
        ),
        "NC09_INT8_DOT_CLIFF_EXCEEDED": _expect_lift_error(
            "TIER1_INT8_DOT_OVERFLOW",
            lambda: check_int8_dot_acc_cliff(133145),
        ),
        "NC10_INVALID_CLAMP_BOUNDS": _expect_lift_error(
            "TIER1_INVALID_CLAMP_BOUNDS",
            lambda: quant_scale_shift_checked(10, 2, 0, 1, 127, -128),
        ),
        "NC11_SM120_BAD_PTX_VERSION": _expect_lift_error(
            "PTX_TARGET_VERSION_MISMATCH",
            lambda: parse_ptx_module(bad_ver_ptx),
        ),
        "NC12_JSON_FLOAT_REJECTED": _expect_lift_error(
            "FLOAT_FORBIDDEN",
            lambda: load_strict_json(b'{"x":1.5}'),
        ),
        "NC13_PARTIAL_WARP_BAD_MEMBERMASK": _expect_lift_error(
            "PTX_INVALID_MEMBERMASK",
            lambda: simulate_wht_entry(partial_warp_entry, 2, [1, 2, 3, 4]),
        ),
        "NC14_MISSING_BOUNDS_GUARD_OOB": _expect_lift_error(
            "PTX_OOB_MEM",
            lambda: simulate_wht_entry(unguarded_ld_entry, 2, [1, 2, 3, 4]),
        ),
        "NC15_UNHANDLED_OP_NO_SILENT_DROP": _expect_lift_error(
            "PTX_SIM_UNHANDLED",
            lambda: simulate_tier1_entry(unhandled_t1_entry, [1, 2, 3, -128, 127]),
        ),
        "NC16_LAKEFILE_LEAN_OPTIONS_REJECTED": _expect_lift_error(
            "LEAN_LAKEFILE_FORBIDDEN_KEY",
            lambda: parse_and_validate_lakefile_toml(bad_lakefile),
        ),
    }
    return {"passed": len(controls), "total": len(controls), "controls": controls}


# =============================================================================
# Full Verdict Builder & Mode-Conditional Report Renderer
# =============================================================================


def check_tier1_ptx_module(
    mod: dict[str, Any],
    test_cases: tuple[tuple[int, int, int, int, int], ...],
    parity_words: tuple[int, ...],
) -> None:
    q_entry = mod["entries"]["holo_tier1_quant_scale_shift_s8"]
    p_entry = mod["entries"]["holo_a16_folded_parity_compat"]
    for x, mult, bias, lo, hi in test_cases:
        expected = quant_scale_shift_checked(x, mult, bias, 8, lo, hi)
        spec_math = clamp_int((x * mult + bias) >> 8, lo, hi)
        sim_u32 = simulate_tier1_entry(q_entry, [of_s32(x), of_s32(mult), of_s32(bias), of_s32(lo), of_s32(hi)])
        require_ok(to_s32(sim_u32) == expected and expected == spec_math, "TIER1_PTX_SIM_MISMATCH", "quant mismatch")
    for w in parity_words:
        sim_p = simulate_tier1_entry(p_entry, [w])
        require_ok(sim_p == folded_upper_parity_spec(w), "TIER1_PARITY_MISMATCH", "parity mismatch")


def check_ptx_meta(
    mod: dict[str, Any],
    expected_target: str,
    expected_ver: str,
    expected_entries: tuple[str, ...],
) -> None:
    require_ok(
        mod["target"] == expected_target and mod["version"] == expected_ver,
        "PTX_META_MISMATCH",
        f"expected {expected_target}/{expected_ver}",
    )
    require_ok(
        tuple(mod["entries"].keys()) == expected_entries,
        "PTX_ENTRY_NAME_MISMATCH",
        f"expected entries {expected_entries}, got {tuple(mod['entries'].keys())}",
    )


def verify_tier1_suite(study_dir: Path) -> dict[str, Any]:
    test_cases = (
        (0, 1, 0, -128, 127),
        (127, 256, 128, -128, 127),
        (-127, 256, -128, -128, 127),
        (8128, 32768, 32768, -128, 127),
        (-8128, 32768, -32768, -128, 127),
        (511, 3, -5, -128, 127),
        (-511, 3, 5, -128, 127),
        (256, 1, 2, -32768, 32767),
    )
    parity_words = (0, 1, 2, 4, 8, 14, 15, 0xA5A5, 0xFFFF)
    ptx_files_checked: dict[str, Any] = {}
    for fname, expected_target, expected_ver, kind, _k, _subcmd, expected_entries, _req in EXPECTED_PTX_FILES:
        if kind != "tier1":
            continue
        fpath = study_dir.joinpath("emitted_ptx", fname)
        raw = read_bytes_checked(fpath)
        mod = parse_ptx_module(read_text_checked(fpath))
        check_ptx_meta(mod, expected_target, expected_ver, expected_entries)
        check_tier1_ptx_module(mod, test_cases, parity_words)
        ptx_files_checked[fname] = {
            "sha256": sha256_bytes(raw),
            "target": mod["target"],
            "version": mod["version"],
            "entries": list(expected_entries),
            "quant_cases": len(test_cases),
            "parity_cases": len(parity_words),
        }

    wrap_witness = to_s32(add_s32(of_s32(S32_MAX), of_s32(1)))
    bf16_exact = to_s32(add_s32(add_s32(of_s32(256), of_s32(1)), of_s32(1)))
    dot_peak = check_int8_dot_acc_cliff(133144)
    wmax64_peak = 8128 * 32768 + 32768
    quant_scale_shift_checked(8128, 32768, 32768, 8, -128, 127)
    return {
        "op_count_extended": 19,
        "op_count_original": 12,
        "op_count_added_tier1": 7,
        "s32_max_plus_1_wrap": wrap_witness,
        "bf16_scale256_s32_sum": bf16_exact,
        "int8_dot_k133144_peak": dot_peak,
        "wmax64_scale_shift_peak": wmax64_peak,
        "ptx_kernels": ptx_files_checked,
    }


def verify_tier2_suite(study_dir: Path) -> dict[str, Any]:
    kernels: dict[str, Any] = {}
    for fname, expected_target, expected_ver, kind, k, _subcmd, expected_entries, expected_req in EXPECTED_PTX_FILES:
        if kind != "wht":
            continue
        fpath = study_dir.joinpath("emitted_ptx", fname)
        raw = read_bytes_checked(fpath)
        mod = parse_ptx_module(read_text_checked(fpath))
        check_ptx_meta(mod, expected_target, expected_ver, expected_entries)
        entry_name = expected_entries[0]
        entry = mod["entries"][entry_name]
        stats = verify_wht_ptx_kernel(entry, k, deterministic_vectors(k), expected_req)
        kernels[fname] = {
            "sha256": sha256_bytes(raw),
            "target": mod["target"],
            "version": mod["version"],
            "entry": entry_name,
            **stats,
        }
    return {
        "int8_peaks": {
            "H4": check_wht_no_overflow_bound(2, 127),
            "H8": check_wht_no_overflow_bound(3, 127),
            "H16": check_wht_no_overflow_bound(4, 127),
            "H32": check_wht_no_overflow_bound(5, 127),
            "U64": check_wht_no_overflow_bound(6, 127),
        },
        "int16_u64_two_pass_peak": check_wht_no_overflow_bound(6, 64 * 32767),
        "ptx_kernels": kernels,
    }


def build_verdict(study_dir: Path, run_live_lean: bool = False, run_live_ptxas: bool = False) -> dict[str, Any]:
    tier1 = verify_tier1_suite(study_dir)
    tier2 = verify_tier2_suite(study_dir)
    neg = run_neg_controls(study_dir)
    lean_static = audit_lean_static(study_dir)
    lean_live = run_live_lean_audit(study_dir, lean_static["public_theorem_count"]) if run_live_lean else None
    ptxas_live = run_live_ptxas_audit(study_dir) if run_live_ptxas else None

    gate1 = len(tier1["ptx_kernels"]) == 2
    gate2 = len(tier2["ptx_kernels"]) == 6
    gate3 = neg["passed"] == EXPECTED_NEG_CONTROL_COUNT and neg["total"] == EXPECTED_NEG_CONTROL_COUNT
    gate4 = (
        lean_static["public_theorem_count"] == EXPECTED_LEAN_THEOREM_COUNT
        and lean_static["packages_count"] == 0
        and lean_static["lakefile_whitelisted"] is True
    )
    gate5 = (
        (lean_live is not None)
        and (lean_live["leanchecker_fresh_rc"] == 0)
        and (lean_live["forbidden_axiom_count"] == 0)
        and (lean_live["emitter_ptx_parity_count"] == len(EXPECTED_PTX_FILES))
    )
    gate6 = (ptxas_live is not None) and (len(ptxas_live) == len(EXPECTED_PTX_FILES))

    static_pass = gate1 and gate2 and gate3 and gate4
    overall_pass = static_pass and gate5 and gate6
    payload: dict[str, Any] = {
        "schema": "holoemit_ir_lift.verdict.v2",
        "axiom_verification_mode": "live_lean_verified" if run_live_lean else "static_lean_only",
        "live_lean_verified": run_live_lean and gate5,
        "ptxas_verified": run_live_ptxas and gate6,
        "static_pass": static_pass,
        "overall_pass": overall_pass,
        "gates": {
            "GATE1_TIER1_INT32_PTX_EXACT": gate1,
            "GATE2_TIER2_WHT_H4_U64_PTX_EXACT": gate2,
            "GATE3_NEG_CONTROLS_16_OF_16": gate3,
            "GATE4_LEAN_STATIC_PURE_INIT": gate4,
            "GATE5_LEAN_LIVE_ZERO_CHOICE": gate5,
            "GATE6_PTXAS_ZERO_SPILL_SM90_SM120": gate6,
        },
        "tier1_int32_quant": tier1,
        "tier2_wht_warp_ptx": tier2,
        "neg_controls": neg,
        "lean_static": lean_static,
        "lean_live": lean_live,
        "ptxas_live": ptxas_live,
    }
    payload_sha = sha256_bytes(canonical_json_bytes(payload))
    return {"payload": payload, "payload_sha256": payload_sha}


def render_report(verdict: dict[str, Any]) -> str:
    p = verdict["payload"]
    live_lean_str = (
        f"PASS (`lake build -R RC=0`, `-DwarningAsError RC=0`, `VerifyAxioms.lean` "
        f"`{p['lean_static']['public_theorem_count']}/{p['lean_static']['public_theorem_count']}` "
        f"[`{p['lean_live']['zero_axiom_count']}` `[]` / `{p['lean_live']['propext_only_count']}` `[propext]` / "
        f"`{p['lean_live']['propext_quot_count']}` `[propext, Quot.sound]`, `0` forbidden axioms], "
        f"`lake env leanchecker --fresh HoloEmitLift RC=0`, "
        f"`holoemit-lift-dump` byte-parity `{p['lean_live']['emitter_ptx_parity_count']}/{len(EXPECTED_PTX_FILES)}`)"
        if p["live_lean_verified"] is True
        else "NOT RUN IN STATIC MODE (run `oracle.py --live-lean --live-ptxas --check`)"
    )
    ptxas_str = (
        f"PASS (`{len(p['ptxas_live'])}/{len(EXPECTED_PTX_FILES)}` `.ptx` files assembled offline on CPU for `sm_90`/`sm_120`, `0` stack, `0` spill)"
        if p["ptxas_verified"] is True
        else "NOT RUN IN STATIC MODE (run `oracle.py --live-lean --live-ptxas --check`)"
    )
    ptx_rows: list[str] = []
    for fname, arch, ver, kind, k, _subcmd, _entries, req in EXPECTED_PTX_FILES:
        if kind == "tier1":
            sha = p["tier1_int32_quant"]["ptx_kernels"][fname]["sha256"][:16]
            detail = f"Tier-1 `quantScaleShift` + `a16FoldedParity` (`.reqntid {req[0]},{req[1]},{req[2]}`)"
        else:
            info = p["tier2_wht_warp_ptx"]["ptx_kernels"][fname]
            sha = info["sha256"][:16]
            detail = (
                f"Tier-2 `H_{1 << k}` (`.reqntid {req[0]},{req[1]},{req[2]}`, "
                f"`{info['insn_count']}` insns, smem=`{info['has_smem']}`)"
            )
        ptx_rows.append(f"| `{fname}` | `{arch}` (`PTX {ver}`) | {detail} | `{sha}...` |")
    ptx_table = "\n".join(ptx_rows)
    return (
        "# Verification Report — `Moissanite-Labs/holoemit` Tier-1 + Tier-2 IR Lift\n\n"
        f"- **Schema:** `{p['schema']}`\n"
        f"- **Verification Mode:** `{p['axiom_verification_mode']}`\n"
        f"- **Static Pass (`GATE1..GATE4`):** `{p['static_pass']}`\n"
        f"- **Overall Pass (`GATE1..GATE6`):** `{p['overall_pass']}`\n"
        f"- **Payload SHA-256:** `{verdict['payload_sha256']}`\n"
        f"- **Lean 4.36.0 Static Pure-Init:** `{p['lean_static']['public_theorem_count']}` public theorems, "
        f"`packages = []`, `lakefile.toml` whitelisted, `0` forbidden tokens (`GATE4 = {p['gates']['GATE4_LEAN_STATIC_PURE_INIT']}`)\n"
        f"- **Lean 4.36.0 Live Kernel Replay:** {live_lean_str}\n"
        f"- **Offline `ptxas` Zero-Spill Assembly (0 GPU):** {ptxas_str}\n"
        f"- **Negative Falsification Controls:** `{p['neg_controls']['passed']}/{p['neg_controls']['total']}` caught (`0` survivors)\n\n"
        "## Tier-1 — Exact Signed Int32 Arithmetic & Quant Scale-Shift\n\n"
        f"- Extended `HoloIR`: `{p['tier1_int32_quant']['op_count_original']}` original bitwise/predicated ops + "
        f"`{p['tier1_int32_quant']['op_count_added_tier1']}` exact `.s32` arith/clamp ops = `{p['tier1_int32_quant']['op_count_extended']}` total scalar ops.\n"
        f"- Exact PTX clamp-to-32 shift semantics (`sh >= 32 -> 0 / sign-extend`), certified `a16FoldedParityPhys`, and arbitrary-init prologue/epilogue wrapper soundness.\n"
        f"- Wraparound necessity witness: `S32_MAX + 1 -> {p['tier1_int32_quant']['s32_max_plus_1_wrap']}`.\n"
        f"- BF16 scale-256 contrast: `(256 + 1) + 1 = {p['tier1_int32_quant']['bf16_scale256_s32_sum']}` exact in `.s32`.\n"
        f"- `INT8` dot-product sharp cliff (`K=133144` safe / `K=133145` overflow): peak `{p['tier1_int32_quant']['int8_dot_k133144_peak']} <= 2^31 - 1`.\n"
        f"- `W_max = 64` block scale-shift worst-case peak: `{p['tier1_int32_quant']['wmax64_scale_shift_peak']} <= 2^31 - 1`.\n\n"
        "## Tier-2 — Volta+/Hopper/Blackwell-Safe Warp-Synchronous `H_4..U_64` PTX\n\n"
        "- Full-warp `.reqntid` (`32,1,1` for `H_4..H_32`, `64,1,1` for `U_64`), uniform `0xffffffff` `membermask`, `%p1 = (%tid.x < N)` global `ld`/`st` bounds guards, and operationally active `bar.sync 0`.\n"
        f"- INT8 single-pass peaks (`|x_i| <= 127`): `H_4={p['tier2_wht_warp_ptx']['int8_peaks']['H4']}`, "
        f"`H_8={p['tier2_wht_warp_ptx']['int8_peaks']['H8']}`, `H_16={p['tier2_wht_warp_ptx']['int8_peaks']['H16']}`, "
        f"`H_32={p['tier2_wht_warp_ptx']['int8_peaks']['H32']}`, `U_64={p['tier2_wht_warp_ptx']['int8_peaks']['U64']}`.\n"
        f"- INT16 `U_64 = H_64` two-pass involution peak (`|x_i| <= 32767`): `{p['tier2_wht_warp_ptx']['int16_u64_two_pass_peak']} <= 2^31 - 1`.\n\n"
        "## Emitted Real NVIDIA PTX Kernels (`emitted_ptx/`)\n\n"
        "| Kernel File | Target (`PTX ISA`) | Tier & Spec | SHA-256 Prefix |\n"
        "|---|---|---|---|\n"
        f"{ptx_table}\n"
    )


def validate_verdict_and_disk_parity(
    verdict: dict[str, Any],
    verdict_bytes: bytes,
    report_bytes: bytes,
    disk_v_raw: bytes | None = None,
    disk_r_raw: bytes | None = None,
    require_overall: bool = True,
) -> None:
    if require_overall:
        require_ok(verdict["payload"]["overall_pass"] is True, "OVERALL_GATE_FAIL", "overall_pass is not True")
    else:
        require_ok(verdict["payload"]["static_pass"] is True, "STATIC_GATE_FAIL", "static_pass is not True")
    if disk_v_raw is not None:
        disk_v = load_strict_json(disk_v_raw)
        require_ok(
            strict_json_eq(verdict, disk_v) and verdict_bytes == disk_v_raw,
            "VERDICT_DISK_MISMATCH",
            "VERDICT.json does not match recomputed canonical verdict",
        )
    if disk_r_raw is not None:
        require_ok(
            report_bytes == disk_r_raw,
            "REPORT_DISK_MISMATCH",
            "REPORT.md does not match rendered canonical report",
        )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="HoloEmit Tier-1 + Tier-2 IR Lift Exact Oracle")
    parser.add_argument("--live-lean", action="store_true", help="Run isolated live Lean build + VerifyAxioms + leanchecker + dump parity")
    parser.add_argument("--live-ptxas", action="store_true", help="Run offline CPU ptxas zero-spill assembly check")
    parser.add_argument("--emit", action="store_true", help="Write VERDICT.json and REPORT.md")
    parser.add_argument("--check", action="store_true", help="Verify exact disk parity against VERDICT.json & REPORT.md")
    parser.add_argument("--test", action="store_true", help="Run embedded 16/16 negative falsification controls")
    args = parser.parse_args(argv)

    study_dir = Path(__file__).resolve().parent
    if args.test:
        neg = run_neg_controls(study_dir)
        sys.stdout.buffer.write(canonical_json_bytes(neg))
        return 0

    verdict = build_verdict(study_dir, run_live_lean=args.live_lean, run_live_ptxas=args.live_ptxas)
    verdict_bytes = canonical_json_bytes(verdict)
    report_bytes = render_report(verdict).encode("utf-8")

    if args.emit:
        write_bytes_checked(study_dir.joinpath("VERDICT.json"), verdict_bytes)
        write_bytes_checked(study_dir.joinpath("REPORT.md"), report_bytes)

    if args.check:
        disk_v_raw = read_bytes_checked(study_dir.joinpath("VERDICT.json"))
        disk_r_raw = read_bytes_checked(study_dir.joinpath("REPORT.md"))
        validate_verdict_and_disk_parity(verdict, verdict_bytes, report_bytes, disk_v_raw, disk_r_raw, require_overall=True)
    else:
        validate_verdict_and_disk_parity(
            verdict,
            verdict_bytes,
            report_bytes,
            require_overall=(args.live_lean and args.live_ptxas),
        )

    sys.stdout.buffer.write(verdict_bytes)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
