"""Independent scalar decoding and adversarial inputs for SQ4_E8Y and SQ2_E8Y."""

import random
import struct

COUNT = 10_240
_ONE = struct.pack("<f", 1.0)


def _size(bits: int) -> int:
    if type(bits) is not int or bits not in (2, 4):
        raise ValueError("expected 2 or 4 bits")
    return 144 if bits == 4 else 84


def unpack(bits: int, w: bytes) -> tuple[list[int], list[int], list[int]]:
    """Lift the wire format to 256 digits and one coset and scale per octet."""
    size = _size(bits)
    if type(w) is not bytes or len(w) != size:
        raise ValueError(f"expected a {size}-byte block")
    if bits == 4:
        scales = [s for s in w[4:12] for _ in range(4)]
        flags = int.from_bytes(w[12:16], "little")
        cosets = [(flags >> g) & 1 for g in range(32)]
        payload = w[16:]
    else:
        scales = [s & 63 for s in w[4:20] for _ in range(2)]
        cosets = [(s >> k) & 1 for s in w[4:20] for k in (6, 7)]
        payload = w[20:]

    mask = (1 << bits) - 1
    digits = []
    for start in range(0, len(payload), 32):
        stripe = payload[start : start + 32]
        for shift in range(0, 8, bits):
            digits.extend((b >> shift) & mask for b in stripe)
    for k in range(0, 256, 8):
        if sum(digits[k : k + 8]) % 2:
            raise ValueError(f"odd parity in octet {k // 8}")
    return digits, cosets, scales


def dot(bits: int, w: bytes, x: bytes) -> int:
    """Direct weighted integer dot. The outer floating scale is outside this pass."""
    if type(x) is not bytes or len(x) != 256:
        raise ValueError("expected 256 signed activation bytes")
    n, c, scale = unpack(bits, w)
    center = 1 << bits
    return sum(
        (2 * n[i] + c[i // 8] - center) * value * scale[i // 8]
        for i, value in enumerate(struct.unpack("256b", x))
    )


def _metadata(bits, scales, flags):
    if bits == 4:
        return bytes(scales) + flags.to_bytes(4, "little")
    return bytes(s | (((flags >> (2 * i)) & 3) << 6) for i, s in enumerate(scales))


def _random_block(bits, rng):
    # A 32-byte stripe interleaves 2 or 4 planes. Repair one parity bit
    # per plane per octet directly in the wire bytes, independently of unpack.
    mask = 0x11 if bits == 4 else 0x55
    block = bytearray(rng.randbytes(_size(bits)))
    block[:4] = struct.pack("<I", rng.randrange(0x7F800000))
    for start in range(len(block) - 32 * bits, len(block), 8):
        parity = 0
        for byte in block[start : start + 8]:
            parity ^= byte
        block[start + 7] ^= parity & mask
    return bytes(block)


def _inputs(bits, rng):
    max_scale = 255 if bits == 4 else 63
    nscale = 32 // bits
    center = 1 << bits
    activations = (b"\x80", b"\x81", b"\x7f", b"\x00", b"\x80\x7f", b"\x01\xff")
    for digit in (0, center // 2 - 1, center // 2, center - 1):
        repeated = bytes([digit * (255 // (center - 1))]) * (32 * bits)
        for flags in (0, 0xFFFFFFFF):
            for scale in (max_scale, max_scale - 1, 1, 0):
                w = _ONE + _metadata(bits, [scale] * nscale, flags) + repeated
                for pair in activations:
                    yield w, pair * (256 // len(pair))

    # Probe each packed bit-field, including both signs at every coordinate.
    for lane in range(256):
        w = _random_block(bits, rng)
        for value in (127, 128):
            yield w, bytes(lane) + bytes([value]) + bytes(255 - lane)
    for group in range(32):
        meta = _metadata(bits, [max_scale] * nscale, 1 << group)
        yield _ONE + meta + bytes(32 * bits), b"\x80" * 256
    for slot in range(nscale):
        scales = [max_scale if i == slot else 0 for i in range(nscale)]
        meta = _metadata(bits, scales, 0xAAAAAAAA)
        yield _ONE + meta + b"\xff" * (32 * bits), b"\x7f" * 256

    # Alternate uniform bytes with edge-heavy and cancellation-heavy inputs.
    while True:
        yield _random_block(bits, rng), rng.randbytes(256)
        yield _random_block(bits, rng), bytes(rng.choices((128, 129, 255, 0, 1, 127), k=256))
        yield _random_block(bits, rng), rng.choice(activations[:3]) * 256


def cases(bits: int):
    """Generate exactly COUNT valid, deterministic (block, activations, dot) triples."""
    _size(bits)
    inputs = _inputs(bits, random.Random(0xE800 + bits))
    for _ in range(COUNT):
        w, x = next(inputs)
        yield w, x, dot(bits, w, x)
