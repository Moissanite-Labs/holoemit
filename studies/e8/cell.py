"""Exact reference for all 256 gain/direction bytes, with Q14 directions."""

from fractions import Fraction
from itertools import permutations, product
from math import isqrt

Q = 1 << 14
DENOMINATOR = Q * 10_000
GAINS = (Fraction("1.3561"), Fraction("2.4300"))


def _nearest_sqrt(x: Fraction) -> int:
    """Round Q * sqrt(x) using only integer operations on nonnegative x."""
    y = 4 * Q * Q * x
    return (1 + isqrt(y.numerator // y.denominator)) // 2


def _interval(lo: Fraction, hi: Fraction) -> int:
    low = _nearest_sqrt(lo)
    if lo > hi or low != _nearest_sqrt(hi):
        raise ArithmeticError("uncertified Q14 rounding")
    return low


def _magnitudes() -> tuple[int, int, int, int]:
    # Bracket √5 and propagate bounds through normalization. The two hole
    # coordinates share the same positive denominator before rounding.
    scale = 10**18
    root = isqrt(5 * scale**2)
    lo, hi = Fraction(root, scale), Fraction(root + 1, scale)
    phi2 = _interval(((1 + lo) / 4) ** 2, ((1 + hi) / 4) ** 2)
    inv2 = _interval(((lo - 1) / 4) ** 2, ((hi - 1) / 4) ** 2)
    a0, a1 = (7 + 3 * lo) ** 2, (7 + 3 * hi) ** 2
    b0, b1 = (1 + lo) ** 2, (1 + hi) ** 2
    n0, n1 = a0 + 3 * b0, a1 + 3 * b1
    return phi2, inv2, _interval(a0 / n1, a1 / n0), _interval(b0 / n1, b1 / n0)


def _directions():
    for j in range(4):
        for axis in (-Q, Q):
            yield tuple(axis if k == j else 0 for k in range(4))
    yield from product((-Q // 2, Q // 2), repeat=4)
    a, b, pole, shoulder = _magnitudes()
    for p in permutations(range(4)):
        if sum(u > v for j, u in enumerate(p) for v in p[j + 1 :]) % 2:
            continue
        for x, y, z in product((-a, a), (-Q // 2, Q // 2), (-b, b)):
            row = [0] * 4
            row[p[0]], row[p[1]], row[p[2]] = x, y, z
            yield tuple(row)
    for x, y, z in product((shoulder, -shoulder), repeat=3):
        if x * y * z > 0:
            yield pole, x, y, z
            yield -pole, -x, -y, -z


DIRECTIONS = tuple(_directions())


def decode(code: int) -> tuple[int, int, int, int]:
    """Return numerators over DENOMINATOR for one byte."""
    if type(code) is not int or not 0 <= code < 256:
        raise ValueError("expected a byte")
    high, index = divmod(code, 128)
    scale = GAINS[high] * 10_000
    if scale.denominator != 1:
        raise ArithmeticError("inexact gain")
    return tuple(v * scale.numerator for v in DIRECTIONS[index])


def check() -> None:
    rows = set(DIRECTIONS)
    if len(rows) != 128 or len(DIRECTIONS) != 128:
        raise ValueError("duplicate or missing directions")
    for row in rows:
        if len(row) != 4 or tuple(-v for v in row) not in rows:
            raise ValueError("incomplete antipodal pair")
        if abs(sum(v * v for v in row) - Q * Q) > 2 * Q + 1:
            raise ValueError("Q14 norm error")
    decoded = {decode(i) for i in range(256)}
    if len(decoded) != 256 or max(abs(v) for row in decoded for v in row) != 398_131_200:
        raise ValueError("incorrect gain or direction range")


if __name__ == "__main__":
    check()
    print("600-cell+8 verified 128 directions and 256 decoded bytes")
