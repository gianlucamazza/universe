"""Binary pointer readout and recovered interference on a finite record basis."""

from collections.abc import Sequence
from fractions import Fraction

from universe.ring import Gauss, g


def weight(z: Gauss) -> Fraction:
    return z.re * z.re + z.im * z.im


def _check(u: Sequence[Gauss], v: Sequence[Gauss]) -> None:
    if not u or len(u) != len(v):
        raise ValueError("two nonempty branches on the same basis required")
    if any(sum(map(weight, row)) != 1 for row in (u, v)):
        raise ValueError("each branch must be normalized")


def overlap(u: Sequence[Gauss], v: Sequence[Gauss]) -> Gauss:
    """Complex gain of the balanced system's X,Y readout after recovery."""
    _check(u, v)
    return sum((a.conj() * b for a, b in zip(u, v, strict=True)), g())


def error(u: Sequence[Gauss], v: Sequence[Gauss], mask: int) -> Fraction:
    """Minimum equal-prior error for a classical decoder of the selected bits.

    Bit 0 is the least significant bit of the basis index. The optimal
    decision in each bin discards the smaller of its two conditional masses.
    """
    _check(u, v)
    if len(u) & (len(u) - 1) or not 0 <= mask < len(u):
        raise ValueError("expected a bit mask on a binary record basis")
    bins: dict[int, tuple[Fraction, Fraction]] = {}
    for i, (a, b) in enumerate(zip(u, v, strict=True)):
        x, y = bins.get(i & mask, (Fraction(), Fraction()))
        bins[i & mask] = x + weight(a), y + weight(b)
    return sum((min(x, y) for x, y in bins.values()), Fraction()) / 2


def readable_fragments(
    u: Sequence[Gauss], v: Sequence[Gauss], epsilon: Fraction
) -> list[int]:
    """Enumerate all nonempty pointer fragments meeting the error threshold."""
    if not isinstance(epsilon, (int, Fraction)) or not 0 <= epsilon < Fraction(1, 2):
        raise ValueError("threshold must be an exact rational in [0,1/2)")
    _check(u, v)
    return [mask for mask in range(1, len(u)) if error(u, v, mask) <= epsilon]


def packing(fragments: Sequence[int]) -> int:
    """Maximum number of disjoint readable fragments. Exponential in bit count."""
    counts = {0: 0}
    for fragment in fragments:
        if fragment <= 0:
            raise ValueError("expected a nonempty fragment")
        for used, n in list(counts.items()):
            if used & fragment == 0:
                joined = used | fragment
                counts[joined] = max(counts.get(joined, 0), n + 1)
    return max(counts.values())
