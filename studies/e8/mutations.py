"""Adversarial tests on the runnable artifacts. A surviving mutation is fatal."""

import ctypes
import subprocess

import oracle
import ptx


def change(text, old, new):
    if old not in text or old == new:
        raise ValueError(f"mutation anchor lost: {old}")
    return text.replace(old, new, 1)


def must_reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError(f"accepted invalid {fn.__name__} input")


def compiled(c, corpus, work, gcc):
    # Mutate one instruction in a single tile. Compile every variant and
    # exercise the altered machine code, with no hash or text oracle.
    preamble, _ = c.split("int32_t sq4_e8y(", 1)
    variants = []
    for bits in (4, 2):
        fn = f"sq{bits}_e8y"
        kernel = "int32_t " + fn + "(" + c.split("int32_t " + fn + "(", 1)[1].split("\n}", 1)[0] + "\n}\n"
        n = 1 << bits
        mask = 255 if bits == 4 else 63
        for old, new in (
            (f"set1_epi8({n-1})", f"set1_epi8({n-2})"),
            ("set1_epi8(1)", "set1_epi8(0)"),
            ("set1_epi16(1)", "set1_epi16(-1)"),
            ("maddubs_epi16(z1, z2)", "maddubs_epi16(z2, z1)"),
            ("maddubs_epi16(z3, z2)", "maddubs_epi16(z2, z3)"),
            ("madd_epi16(z1, z4)", "madd_epi16(z1, z1)"),
            ("madd_epi16(z3, z4)", "madd_epi16(z3, z3)"),
            ("set1_epi32(1)", "set1_epi32(0)"),
            (f"set1_epi32({n})", f"set1_epi32({n-1})"),
            ("mullo_epi32(z2, z3)", "add_epi32(z2, z3)"),
            ("add_epi32(z1, z1)", "sub_epi32(z1, z1)"),
            ("add_epi32(z1, z2)", "sub_epi32(z1, z2)"),
            (f"set1_epi32({mask})", f"set1_epi32({mask//2})"),
            ("mullo_epi32(z2, z1)", "mullo_epi16(z2, z1)"),
            ("add_epi32(z0, z2)", "add_epi16(z0, z2)"),
            ("loadu_si512(x + 64)", "loadu_si512(x + 0)"),
            ("setr_epi32(0,", "setr_epi32(1,"),
            ("reduce_add_epi32(z0)", "reduce_add_epi32(z1)"),
        ):
            name = f"variant_{len(variants)}"
            # The first accumulator update adds zero and cannot carry.
            start = kernel.index(old) + len(old) if old == "add_epi32(z0, z2)" else 0
            code = (kernel[:start] + change(kernel[start:], old, new)).replace(fn, name)
            variants.append((bits, name, old, code))
    path = work / "variants.c"
    path.write_text(preamble + "".join(v[-1] for v in variants))
    lib = work / "variants.so"
    subprocess.run([*gcc, "-fPIC", "-shared", path, "-o", lib], check=True)
    module = ctypes.CDLL(str(lib))
    for bits, name, mutation, _ in variants:
        call = getattr(module, name)
        call.argtypes = [ctypes.c_char_p, ctypes.c_char_p]
        call.restype = ctypes.c_int32
        if all(call(w, x) == expected for w, x, expected in corpus[bits]):
            raise RuntimeError(f"surviving SQ{bits} C mutant {mutation}")
    return len(variants)


def assembly(text, corpus):
    invalid = [
        (".version 7.5", ".version 7.4"), ("sm_86", "sm_90"),
        ("address_size 64", "address_size 32"), ("%r<32>", "%r<33>"),
        ("[out]", "[w]"), ("[%rd0]", "[%rd1]"),
        ("[%rd1+16]", "[%rd1+17]"), ("[%rd1+16]", "[%rd1+144]"),
        ("[%rd1+16]", "[%rd1+0]"), ("[%rd2+0]", "[%rd2+256]"),
        ("shr.u32 %r1, %r1, 0", "shr.u32 %r1, %r1, 32"),
        ("shr.u32 %r1, %r1", "shr.u32 %r1, %r5"),
        ("ld.global.u32 %r1", "ld.global.u32 %r31"),
        ("ld.global.u32", "ld.local.u32"), ("dp4a.u32.s32", "dp4a.s32.s32"),
        ("16843009", "4294967296"), ("mul.lo.s32", "mul.hi.s32"),
        ("add.s32", "add.sat.s32"), ("  ret;", "  trap;"),
    ]
    for old, new in invalid:
        must_reject(ptx.parse, change(text, old, new), 4)
    # Well-formed programs that overflow before the final store.
    for op in ("add.s32 %r1, %r1, %r1", "mul.lo.s32 %r1, %r1, %r1"):
        for limit in (2147483647, 2147483648):
            fault = f"  mov.u32 %r1, {limit};\n  {op};\n  ld.global.u32"
            bad = ptx.parse(change(text, "  ld.global.u32", fault), 4)
            must_reject(ptx.run, bad, *corpus[4][0][:2])
    # Legal instructions and addresses, but wrong semantics.
    wrong = [
        ("[%rd1+16]", "[%rd1+20]"), ("[%rd2+0]", "[%rd2+4]"),
        ("252645135", "50529027"), ("16843009", "16843008"),
        ("[%rd1+12]", "[%rd1+13]"), ("[%rd1+4]", "[%rd1+5]"),
        ("sub.s32 %r2, %r2, 16", "sub.s32 %r2, %r2, 15"),
        ("and.b32 %r2, %r2, 255", "and.b32 %r2, %r2, 63"),
        ("add.s32 %r1, %r1, %r1", "add.s32 %r1, %r1, %r0"),
        ("add.s32 %r0, %r0, %r2", "add.s32 %r0, %r0, %r1"),
    ]
    for old, new in wrong:
        program = ptx.parse(change(text, old, new), 4)
        if all(ptx.run(program, w, x) == expected for w, x, expected in corpus[4]):
            raise RuntimeError(f"surviving PTX mutant {old}")
    return {"ptx_structure": len(invalid), "overflow": 4, "ptx_semantics": len(wrong)}


def malformed(exe, corpus):
    # Flip exactly one low bit of the target plane in each octet. Both
    # the independent decoder and the generated program must reject it.
    parity = 0
    for bits, cases in corpus.items():
        w, x, _ = cases[0]
        for g in range(32):
            stripe, rem = divmod(g, 32 // bits)
            plane, offset = divmod(rem, 4)
            broken = bytearray(w)
            broken[len(w) - 32*bits + 32*stripe + 8*offset] ^= 1 << (bits*plane)
            must_reject(oracle.dot, bits, bytes(broken), x)
            check_error(exe, bytes([bits]) + broken + x, 3)
            parity += 1
    invalid = [b"\x00", b"\x03", b"\x04" + bytes(143), b"\x02" + bytes(84+255)]
    for data in invalid:
        check_error(exe, data, 2)
    return {"parity": parity, "framing": len(invalid)}


def check_error(exe, data, status):
    run = subprocess.run([exe], input=data, capture_output=True)
    if run.returncode != status or run.stdout or run.stderr:
        raise RuntimeError(f"wrong rejection status {run.returncode}, expected {status}")
