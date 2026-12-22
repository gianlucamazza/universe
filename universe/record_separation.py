"""Pure conditional records at fixed overlap, in exact Gaussian rationals."""

from fractions import Fraction
from itertools import product
from typing import Literal

from universe.ring import Gauss

Word = tuple[int, ...]
State = dict[Word, Gauss]


def branches(
    m: int, a: Fraction, b: Fraction, code: Literal["copies", "parity"]
) -> tuple[State, State]:
    """Encode (a,b) and (b,a) in two orthogonal codewords."""
    if m < 2 or a * a + b * b != 1 or code not in ("copies", "parity"):
        raise ValueError("invalid record count, normalization or code")
    if code == "copies":
        return (
            {(0,) * m: Gauss(a), (1,) * m: Gauss(b)},
            {(0,) * m: Gauss(b), (1,) * m: Gauss(a)},
        )
    scale = Gauss(Fraction(1))
    for _ in range(m - 1):
        scale = scale * Gauss(Fraction(1, 2), Fraction(1, 2))
    u, v = {}, {}
    for x in product((0, 1), repeat=m):
        i = sum(x) % 2
        u[x], v[x] = scale * Gauss((a, b)[i]), scale * Gauss((b, a)[i])
    return u, v


def reduced(state: State, keep: tuple[int, ...]) -> dict[tuple[Word, Word], Gauss]:
    """Trace out the complement of keep in a sparse, nonempty pure state."""
    m = len(next(iter(state)))
    if len(set(keep)) != len(keep) or any(i < 0 or i >= m for i in keep):
        raise ValueError("invalid fragment")
    groups: dict[Word, State] = {}
    for x, c in state.items():
        if len(x) != m:
            raise ValueError("inconsistent word lengths")
        rest = tuple(x[i] for i in range(m) if i not in keep)
        groups.setdefault(rest, {})[tuple(x[i] for i in keep)] = c
    rho: dict[tuple[Word, Word], Gauss] = {}
    for group in groups.values():
        for i, s in group.items():
            for j, t in group.items():
                rho[i, j] = rho.get((i, j), Gauss()) + s * t.conj()
    return rho
