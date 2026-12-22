"""Sharp zero joint affinity at fixed symmetric error: three correlated bits."""

from fractions import Fraction
from itertools import product
from math import isqrt

from universe.ring import Gauss, g

Word = tuple[int, ...]


def parity_table(
    e: int | Fraction, readers: int = 3
) -> dict[Word, tuple[Fraction, Fraction]]:
    """Disjoint branch laws, complementary words, and error e at each site.

    Extra readers copy the third bit on distinct sites. Zero-mass unlisted
    words may be omitted. No conditional independence is imposed.
    """
    if isinstance(e, bool) or not isinstance(e, (int, Fraction)):
        raise TypeError("expected an exact rational error")
    e = Fraction(e)
    if not 0 <= e <= Fraction(1, 2):
        raise ValueError("expected an error in [0, 1/2]")
    if isinstance(readers, bool) or not isinstance(readers, int) or readers < 3:
        raise ValueError("at least three readers required")
    table = {}
    for triple in product((0, 1), repeat=3):
        label = sum(triple) % 2
        mass = 1 - 3 * e / 2 if all(x == label for x in triple) else e / 2
        word = (*triple, *((triple[2],) * (readers - 3)))
        table[word] = (Fraction(0), mass) if label else (mass, Fraction(0))
    return table


def _amplitudes(mass: Fraction) -> tuple[Gauss, Gauss]:
    """Two Gaussian rationals whose squared norms sum to a given mass.

    Lagrange's four-square theorem ensures p*q is a sum of four integer
    squares for mass p/q >= 0. Exhaustive search is for small denominators.
    """
    if mass < 0:
        raise ValueError("negative mass")
    n, q = mass.numerator * mass.denominator, mass.denominator
    pairs: dict[int, tuple[int, int]] = {}
    for x in range(isqrt(n) + 1):
        for y in range(x, isqrt(n - x * x) + 1):
            pairs.setdefault(x * x + y * y, (x, y))
    for k, (x, y) in pairs.items():
        if n - k in pairs:
            z, w = pairs[n - k]
            return g(Fraction(x, q), Fraction(y, q)), g(Fraction(z, q), Fraction(w, q))
    raise AssertionError("four-square decomposition not found")


def parity_state(
    e: int | Fraction, readers: int = 3
) -> tuple[tuple[Gauss, ...], tuple[Gauss, ...]]:
    """Exact pure branches on the readers and one unobserved ancillary bit.

    The state arrays grow exponentially with the number of readers. The
    four-square search also grows with the probability denominators.
    """
    table = parity_table(e, readers)
    ancillary_bit = 1 << readers
    u, v = [g()] * (2 * ancillary_bit), [g()] * (2 * ancillary_bit)
    for word, (p, q) in table.items():
        idx = sum(bit << i for i, bit in enumerate(word))
        u[idx], u[idx | ancillary_bit] = _amplitudes(p)
        v[idx], v[idx | ancillary_bit] = _amplitudes(q)
    return tuple(u), tuple(v)
