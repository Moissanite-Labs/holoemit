"""Check fresh emitter output on the CPU. Timing is an opt-in separate run."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import cell
import mutations
import oracle
import ptx

GCC = ["gcc", "-std=c11", "-O3", "-march=native", "-Wall", "-Wextra", "-Werror"]
DUMP = ROOT / "lean/.lake/build/bin/e8-dump"
LIMITS = {4: (-132648960, 133693440), 2: (-8193024, 8257536)}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def output(*args):
    return subprocess.check_output(args, text=True)


def compile_cpu(work, c):
    normal, sanitized = work / "dot", work / "sanitize"
    for path, flags in (
        (normal, []),
        (sanitized, ["-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                     "-fno-omit-frame-pointer", "-no-pie"]),
    ):
        subprocess.run([*GCC, *flags, c, "-o", path], check=True)
    for bits in LIMITS:
        name = f"sq{bits}_e8y"
        asm = output("objdump", "-d", "-Mintel", f"--disassemble={name}", normal)
        require(f"<{name}>:" in asm and "zmm" in asm and "vpmaddubsw" in asm
                and "vpmaddwd" in asm, f"{name} missing AVX-512 instructions")
        require(not re.search(r"\b(?:push|pop|call|rsp|rbp|esp|ebp)\b", asm), f"{name} stack use")
    return normal, sanitized


def assemble(work, text):
    path = work / "pass.ptx"
    path.write_text(text)
    proc = subprocess.run(["ptxas", "-arch=sm_86", "-v",
                           path, "-o", work / "pass.cubin"], capture_output=True,
                          text=True, check=True)
    log = proc.stdout + proc.stderr
    counts = [int(k) for k in re.findall(r"Used (\d+) registers", log)]
    require(len(counts) == 2 and all(0 < k <= 31 for k in counts), log)
    require(log.count("0 bytes stack frame, 0 bytes spill stores, 0 bytes spill loads") == 2, log)


def corpus(text):
    cell.check()
    data = bytearray()
    expected = bytearray()
    probes = {}
    for bits, limits in LIMITS.items():
        program = ptx.parse(text, bits)
        sample, dots = [], []
        for i, (w, x, value) in enumerate(oracle.cases(bits)):
            require(ptx.run(program, w, x) == value, f"PTX mismatch SQ{bits} case {i}")
            dots.append(value)
            data.append(bits)
            data.extend(w)
            data.extend(x)
            expected.extend(struct.pack("<i", value))
            if i < 192 or 768 <= i < 800:
                sample.append((w, x, value))
        require(len(dots) == oracle.COUNT and len(dots) >= 10_000, "incomplete corpus")
        require((min(dots), max(dots)) == limits, f"missing SQ{bits} endpoints")
        probes[bits] = sample
    for code in range(256):
        data.extend((0, code))
        expected.extend(struct.pack("<4i", *cell.decode(code)))
    return data, expected, probes


def verify(work, c, text):
    normal, sanitized = compile_cpu(work, c)
    assemble(work, text)
    data, expected, probes = corpus(text)
    for exe in (normal, sanitized):
        run = subprocess.run([exe], input=data, capture_output=True)
        require(run.returncode == 0 and not run.stderr, f"{exe.name} failed {run.stderr[:1000]!r}")
        if run.stdout != expected:
            offset = next((i for i, (a, b) in enumerate(zip(run.stdout, expected)) if a != b),
                          min(len(run.stdout), len(expected)))
            raise RuntimeError(f"{exe.name} output mismatch at word {offset // 4}")
    killed = mutations.malformed(normal, probes)
    killed.update(mutations.assembly(text, probes))
    killed["compiled"] = mutations.compiled(c.read_text(), probes, work, GCC)
    require(sum(killed.values()) >= 60, "insufficient mutations")
    return {
        "cases_per_width": oracle.COUNT, "cell_codes": 256,
        "c_sha256": sha(c.read_bytes()), "ptx_sha256": sha(text.encode()),
        "input_sha256": sha(data), "oracle_sha256": sha(expected),
        "mutants_rejected": killed, "mutants_total": sum(killed.values()),
        "asan_ubsan": "clean", "stack_or_spill_bytes": 0,
        "integer_mismatches": 0, "cpu_ptx_mismatches": 0,
    }


def benchmark(work, c):
    bench = work / "bench"
    subprocess.run([*GCC, "-DE8_LIBRARY", c, HERE / "bench.c", "-o", bench], check=True)
    for bits in LIMITS:
        stream = oracle.cases(bits)
        for _ in range(768):
            next(stream)
        sample = [next(stream) for _ in range(256)]
        wire = b"".join(w + x for w, x, _ in sample)
        check = sum(v for _, _, v in sample) * 8192
        rows = subprocess.check_output([bench, str(bits)], input=wire).splitlines()
        times = []
        for row in rows:
            elapsed, result = row.split()
            require(int(result) == check and float(elapsed) > 0, "benchmark checksum")
            times.append(float(elapsed))
        require(len(times) == 5, "incomplete timing")
        ns = statistics.median(times) * 1e9 / (8192 * 256)
        print(f"SQ{bits}_E8Y {ns:.3f} ns/block, {256/ns:.3f} Gweights/s")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bench", action="store_true")
    args = parser.parse_args()
    os.environ.update(CUDA_VISIBLE_DEVICES="", UBSAN_OPTIONS="halt_on_error=1",
                      ASAN_OPTIONS="halt_on_error=1:detect_leaks=1")
    with tempfile.TemporaryDirectory(prefix="e8-") as td:
        work = Path(td)
        source = work / "e8.c"
        source.write_bytes(subprocess.check_output([DUMP, "c"]))
        require(source.read_bytes() == (HERE / "e8.c").read_bytes(), "stale e8.c")
        if args.bench:
            benchmark(work, source)
        else:
            results = verify(work, source, output(DUMP, "ptx"))
            print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
