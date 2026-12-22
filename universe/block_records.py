"""Small exact witnesses for the redundancy spectrum (exponential cost)."""

from collections.abc import Iterable
from fractions import Fraction

from universe.ring import Gauss


def block_records(
    sizes: tuple[int, ...], a: Fraction, b: Fraction
) -> tuple[dict[int, Gauss], dict[int, Gauss]]:
    """Each contiguous block carries one common label in its parity, low bits first."""
    if not sizes or min(sizes) < 1 or not a > b >= 0 or a * a + b * b != 1:
        raise ValueError("positive block sizes and normalized a > b >= 0 required")
    h = Gauss(Fraction(1, 2), Fraction(1, 2))
    scale = Gauss(Fraction(1))
    u, v = {}, {}
    for _ in range(sum(sizes) - len(sizes)):
        scale = scale * h
    for bit in (0, 1):
        words = [0]
        offset = 0
        for width in sizes:
            suffixes = [
                x | ((bit ^ (x.bit_count() & 1)) << (width - 1))
                for x in range(1 << (width - 1))
            ]
            words = [w | (x << offset) for w in words for x in suffixes]
            offset += width
        for word in words:
            u[word] = scale * Gauss((a, b)[bit])
            v[word] = scale * Gauss((b, a)[bit])
    return u, v


def packing(fragments: Iterable[int]) -> int:
    """Maximum number of disjoint nonempty bit masks via subset DP."""
    best = {0: 0}
    for mask in fragments:
        if mask <= 0:
            raise ValueError("expected a nonempty fragment")
        for used, count in list(best.items()):
            if used & mask == 0:
                best[used | mask] = max(best.get(used | mask, 0), count + 1)
    return max(best.values())
