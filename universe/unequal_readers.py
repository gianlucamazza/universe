"""Sharp joint-affinity extrema for heterogeneous symmetric binary errors."""

from collections.abc import Sequence
from fractions import Fraction
from itertools import product

from universe.ring import Gauss, g
from universe.triple_readers import _amplitudes

Word = tuple[int, ...]
Table = dict[Word, tuple[Fraction, Fraction]]


def _errors(errors: Sequence[int | Fraction], minimum: int) -> tuple[Fraction, ...]:
    if len(errors) < minimum:
        raise ValueError(f"at least {minimum} readers required")
    if any(isinstance(e, bool) or not isinstance(e, (int, Fraction)) for e in errors):
        raise TypeError("expected exact rational errors")
    result = tuple(Fraction(e) for e in errors)
    if any(not 0 <= e <= Fraction(1, 2) for e in result):
        raise ValueError("expected errors in [0, 1/2]")
    return result


def _reflect(word: Word) -> Word:
    return tuple(1 - bit for bit in word)


def _mirror_table(p: dict[Word, Fraction]) -> Table:
    return {w: (mass, p[_reflect(w)]) for w, mass in p.items()}


def zero_table(errors: Sequence[int | Fraction]) -> Table:
    """Zero joint affinity for ≥3 readers; arbitrary extra conditional bits.

    Each reader's error is the same in both branches, but readers may differ.
    Tables grow exponentially and do not impose locality or independence.
    """
    es = _errors(errors, 3)
    a, b, c = es[:3]
    cells: dict[Word, Fraction]
    if a > b + c:
        cells = {(0, 0, 0): 1 - a, (1, 0, 0): a - b - c, (1, 1, 0): b, (1, 0, 1): c}
    elif b > a + c:
        cells = {(0, 0, 0): 1 - b, (0, 1, 0): b - a - c, (1, 1, 0): a, (0, 1, 1): c}
    elif c > a + b:
        cells = {(0, 0, 0): 1 - c, (0, 0, 1): c - a - b, (1, 0, 1): a, (0, 1, 1): b}
    else:
        cells = {
            (0, 0, 0): 1 - (a + b + c) / 2,
            (0, 1, 1): (b + c - a) / 2,
            (1, 0, 1): (a + c - b) / 2,
            (1, 1, 0): (a + b - c) / 2,
        }
    p = {}
    for w in product((0, 1), repeat=len(es)):
        mass = cells.get(w[:3], Fraction(0))
        for bit, e in zip(w[3:], es[3:], strict=True):
            mass *= e if bit else 1 - e
        p[w] = mass
    return _mirror_table(p)


def maximum_squared(errors: Sequence[int | Fraction]) -> Fraction:
    """Maximum of the squared real affinity, not necessarily physical gain."""
    e = min(_errors(errors, 1))
    return 4 * e * (1 - e)


def maximum_table(errors: Sequence[int | Fraction]) -> Table:
    """Degrade a most reliable bit by a common branch-blind stochastic kernel."""
    es = _errors(errors, 1)
    e = min(es)
    anchor = es.index(e)
    flips = [Fraction(0) if e == Fraction(1, 2) else (x - e) / (1 - 2 * e) for x in es]
    p = {}
    for w in product((0, 1), repeat=len(es)):
        bit = w[anchor]
        mass = e if bit else 1 - e
        for i, flip in enumerate(flips):
            if i != anchor:
                mass *= flip if w[i] != bit else 1 - flip
        p[w] = mass
    return _mirror_table(p)


def zero_state(
    errors: Sequence[int | Fraction],
) -> tuple[tuple[Gauss, ...], tuple[Gauss, ...]]:
    """Construct exact Gaussian-rational pure branches with one private ancilla.

    Four-square search is intended for small probability denominators.
    """
    table = zero_table(errors)
    size = 1 << len(errors)
    u, v = [g()] * (2 * size), [g()] * (2 * size)
    for w, (p, q) in table.items():
        i = sum(bit << j for j, bit in enumerate(w))
        u[i], u[i | size] = _amplitudes(p)
        v[i], v[i | size] = _amplitudes(q)
    return tuple(u), tuple(v)


def mixed_table(errors: Sequence[int | Fraction], delta: int | Fraction) -> Table:
    """Every admissible Bayes error for >=3 heterogeneous readers.

    Fixed marginals, Bayes error delta, squared affinity 4*delta*(1-delta).
    The construction mixes two disjoint conditional laws symmetrically.
    """
    es = _errors(errors, 3)
    if isinstance(delta, bool) or not isinstance(delta, (int, Fraction)):
        raise TypeError("expected exact rational joint error")
    d = Fraction(delta)
    if not 0 <= d <= min(es):
        raise ValueError("joint error must be in [0,min(errors)]")
    base = tuple((e - d) / (1 - 2 * d) if d < F_HALF else Fraction(0) for e in es)
    return {
        w: ((1 - d) * p + d * q, d * p + (1 - d) * q)
        for w, (p, q) in zero_table(base).items()
    }


F_HALF = Fraction(1, 2)


def two_reader_minimum_table(errors: Sequence[int | Fraction]) -> Table:
    """Choose an exact minimizer of affinity for two symmetric marginals.

    Concavity reduces the optimization to four vertices. Compare their
    squared affinities with rational arithmetic, without evaluating radicals.
    """
    es = _errors(errors, 2)
    if len(es) != 2:
        raise ValueError("exactly two readers required")
    a, b = sorted(es)
    x = 4 * a * b
    y = a * (1 - 2 * a)
    z = 4 * a * a * (1 - a - b) * (b - a)
    t, u = (
        (Fraction(0), Fraction(0)) if x <= y or (x - y) ** 2 <= z else (Fraction(0), a)
    )
    p = (1 - a - b + t, b - t, a - t, t)
    q = (u, a - u, b - u, 1 - a - b + u)
    return {
        (w if es[0] <= es[1] else w[::-1]): (v, r)
        for w, v, r in zip(product((0, 1), repeat=2), p, q, strict=True)
    }
