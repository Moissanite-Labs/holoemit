"""CPU interpreter for the straight-line integer PTX emitted by the E8 pass."""

import re

_HEADER = (
    ".maxnreg 31",
    "{",
    ".reg .b32 %r<32>;",
    ".reg .b64 %rd<3>;",
    "ld.param.u64 %rd0, [out];",
    "ld.param.u64 %rd1, [w];",
    "ld.param.u64 %rd2, [x];",
    "mov.u32 %r0, 0;",
)
_TRAILER = ("st.global.s32 [%rd0], %r0;", "ret;")
_SIZES = {2: 84, 4: 144}
_MASK = (1 << 32) - 1


def _immediate(text, maximum=_MASK):
    if not re.fullmatch(r"0|[1-9][0-9]{0,9}", text) or int(text) > maximum:
        raise ValueError(f"invalid immediate {text}")
    return int(text)


def _register(text, initialized=None):
    if not text.startswith("%r"):
        raise ValueError(f"expected a register, got {text}")
    index = _immediate(text[2:], 30)  # r31 is reserved for scratch.
    if initialized is not None and index not in initialized:
        raise ValueError(f"uninitialized register {text}")
    return index


def _instruction(line, initialized, size):
    if not line.endswith(";") or " " not in line:
        raise ValueError(f"invalid instruction {line}")
    op, fields = line[:-1].split(" ", 1)
    dst, *args = fields.split(", ")
    d = _register(dst)
    if op == "mov.u32":
        (imm,) = args
        return op, d, _immediate(imm), 0
    if op in ("ld.global.u8", "ld.global.u32"):
        (addr,) = args
        m = re.fullmatch(r"\[%rd([12])(?:\+([0-9]+))?\]", addr)
        if m is None:
            raise ValueError(f"invalid input address {addr}")
        base = int(m[1])
        offset = _immediate(m[2] or "0")
        width = 1 if op == "ld.global.u8" else 4
        lo, end = (4, size) if base == 1 else (0, 256)
        if offset < lo or offset + width > end or offset % width:
            raise ValueError(f"out-of-bounds or misaligned {line}")
        return op, d, base, offset
    if op == "dp4a.u32.s32" and args[-1:] == ["0"]:
        args.pop()
    elif op not in ("shr.u32", "and.b32", "sub.s32", "add.s32", "mul.lo.s32"):
        raise ValueError(f"unsupported operation or operand {line}")
    left, right = args
    a = _register(left, initialized)
    if op in ("shr.u32", "and.b32", "sub.s32"):
        limit = {"shr.u32": 31, "and.b32": _MASK, "sub.s32": _MASK >> 1}[op]
        return op, d, a, _immediate(right, limit)
    return op, d, a, _register(right, initialized)


def parse(text: str, bits: int):
    """Validate the emitted subset once, resolving input bases and register reads."""
    if type(text) is not str or type(bits) is not int or bits not in _SIZES:
        raise ValueError("expected PTX text and a width of 2 or 4")
    lines = tuple(s for line in text.splitlines() if (s := line.partition("//")[0].strip()))
    if lines[:3] != (".version 7.5", ".target sm_86", ".address_size 64"):
        raise ValueError("wrong PTX module directives")
    bodies = {}
    i = 3
    while i < len(lines):
        m = re.fullmatch(
            r"\.visible \.entry sq([24])_e8y\(\.param \.u64 out, \.param \.u64 w, \.param \.u64 x\)",
            lines[i],
        )
        if not m or int(m[1]) in bodies:
            raise ValueError(f"invalid or duplicate entry {lines[i]}")
        end = lines.index("}", i + 1)
        body = lines[i + 1 : end]
        if body[: len(_HEADER)] != _HEADER or body[-2:] != _TRAILER:
            raise ValueError("wrong registers, parameter bindings or store")
        bodies[int(m[1])] = body[len(_HEADER) : -2]
        i = end + 1
    if bits not in bodies:
        raise ValueError(f"missing sq{bits}_e8y")
    program = []
    initialized = {0}
    for line in bodies[bits]:
        ins = _instruction(line, initialized, _SIZES[bits])
        initialized.add(ins[1])
        program.append(ins)
    if sum(ins[0] == "dp4a.u32.s32" for ins in program) != 128:
        raise ValueError("expected two dot products per quad")
    return _SIZES[bits], tuple(program)


def _signed(word):
    return word if word < (1 << 31) else word - (1 << 32)


def _dp4a(u, s):
    # Little-endian u8 by i8. Flipping the sign bits biases each byte by 128.
    v = s ^ 0x80808080
    return sum(((u >> k) & 255) * (((v >> k) & 255) - 128) for k in (0, 8, 16, 24))


def run(program, w: bytes, x: bytes) -> int:
    """Evaluate one block and reject every signed overflow before truncation."""
    size, instructions = program
    if type(w) is not bytes or type(x) is not bytes or len(w) != size or len(x) != 256:
        raise ValueError("invalid input size or type")
    memory = (None, w, x)
    r = [0] * 31
    for op, d, a, b in instructions:
        if op == "ld.global.u32":
            r[d] = int.from_bytes(memory[a][b : b + 4], "little")
        elif op == "ld.global.u8":
            r[d] = memory[a][b]
        elif op == "mov.u32":
            r[d] = a
        elif op == "shr.u32":
            r[d] = r[a] >> b
        elif op == "and.b32":
            r[d] = r[a] & b
        else:
            if op == "dp4a.u32.s32":
                value = _dp4a(r[a], r[b])
            elif op == "sub.s32":
                value = _signed(r[a]) - b
            elif op == "add.s32":
                value = _signed(r[a]) + _signed(r[b])
            elif op == "mul.lo.s32":
                value = _signed(r[a]) * _signed(r[b])
            else:
                raise ValueError(f"unknown instruction {op}")
            if not -(1 << 31) <= value < (1 << 31):
                raise ValueError(f"signed overflow in {op}")
            r[d] = value & _MASK
    return _signed(r[0])
