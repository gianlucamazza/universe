"""Two mixed states: a necessary bound, the commuting cut, a counterexample.

Mirrors `Universe.MixedCut`. A vector of a composite system is given by its
slices: for each word ``h`` of the part outside the fragment, the vector
``u_h`` of the fragment. The reduced matrix is ``sum_h |u_h><u_h|`` and an
effect ``E`` on the fragment answers ``sum_h <u_h, E u_h>``. Two states are a
list of pairs of slices. `Universe.MixedCut.fragment_upper` bounds every
effect on the fragment by the Helstrom bound of the two global states; the
converse fails (`Universe.MixedCut.blind_pair`).

For two diagonal states in any dimension the cut is the total variation and
its maximum is attained by a diagonal projector
(`Universe.MixedCut.diagonal_cut`, `Universe.MixedCut.diagonal_maximum`).
Everything is exact.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

from universe import effects_dimension as dim
from universe.ring import Gauss, norm_sq

Slices = list[tuple[dim.Vector, dim.Vector]]


def _rational(value: object) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError("expected an exact rational")
    return Fraction(value)


def _weights(values: Sequence[Fraction]) -> tuple[Fraction, ...]:
    result = tuple(_rational(x) for x in values)
    if not result:
        raise ValueError("at least one level required")
    return result


def slices(u: dim.Vector, v: dim.Vector, n: int, k: int) -> Slices:
    """Cut two vectors on ``n * k`` words, index ``i * k + h``, into ``k``
    pairs of vectors of the fragment of dimension ``n``."""
    u, v = dim.vector(u), dim.vector(v)
    if n < 1 or k < 1 or len(u) != n * k or len(v) != n * k:
        raise ValueError("expected vectors on n * k words")
    return [
        (
            tuple(u[i * k + h] for i in range(n)),
            tuple(v[i * k + h] for i in range(n)),
        )
        for h in range(k)
    ]


def lift(effect: dim.Matrix, k: int) -> dim.Matrix:
    """``E (x) 1`` on ``n * k`` words: the effect acting on the fragment only."""
    effect = dim.matrix(effect)
    n = len(effect)
    zero = Gauss()
    return tuple(
        tuple(effect[i][j] if h == g else zero for j in range(n) for g in range(k))
        for i in range(n)
        for h in range(k)
    )


def norm_u(hs: Slices) -> Fraction:
    """`Universe.MixedCut.normU`."""
    return sum((dim.norm(u) for u, _ in hs), Fraction(0))


def norm_v(hs: Slices) -> Fraction:
    """`Universe.MixedCut.normV`."""
    return sum((dim.norm(v) for _, v in hs), Fraction(0))


def resp_u(effect: dim.Matrix, hs: Slices) -> Fraction:
    """`Universe.MixedCut.respU`: ``Tr(E rho)`` for the first reduced state."""
    return sum((dim.quad(effect, u) for u, _ in hs), Fraction(0))


def resp_v(effect: dim.Matrix, hs: Slices) -> Fraction:
    """`Universe.MixedCut.respV`."""
    return sum((dim.quad(effect, v) for _, v in hs), Fraction(0))


def overlap(hs: Slices) -> Gauss:
    """`Universe.MixedCut.overlap`: the inner product of the global states."""
    total = Gauss()
    for u, v in hs:
        if len(u) != len(v):
            raise ValueError("dimension mismatch")
        for x, y in zip(u, v, strict=True):
            total = total + x.conj() * y
    return total


def gain_f(effect: dim.Matrix, hs: Slices) -> Fraction:
    """`Universe.MixedCut.gainF`: ``nu nu'`` times the gain."""
    return resp_u(effect, hs) * norm_v(hs) - resp_v(effect, hs) * norm_u(hs)


def gap_f(hs: Slices) -> Fraction:
    """`Universe.MixedCut.gapF`: ``nu nu' - |g|^2``."""
    return norm_u(hs) * norm_v(hs) - norm_sq(overlap(hs))


def allowed(hs: Slices, t: Fraction) -> bool:
    """`Universe.MixedCut.fragment_necessary`: the necessary condition
    ``t^2 nu nu' <= gap`` on a normalized gain ``t >= 0``. Not sufficient."""
    t = _rational(t)
    if t < 0:
        raise ValueError("expected a nonnegative gain")
    return t * t * norm_u(hs) * norm_v(hs) <= gap_f(hs)


def reduced_states(hs: Slices) -> tuple[dim.Matrix, dim.Matrix]:
    """The two reduced matrices ``sum_h |u_h><u_h|`` and ``sum_h |v_h><v_h|``."""
    if not hs:
        raise ValueError("at least one slice required")
    n = len(hs[0][0])
    rho, sigma = dim.zero(n), dim.zero(n)
    for u, v in hs:
        rho = dim.add(rho, dim.projector(u))
        sigma = dim.add(sigma, dim.projector(v))
    return rho, sigma


# Commuting states.


def diag(d: Sequence[Fraction]) -> dim.Matrix:
    """`Universe.MixedCut.diag`."""
    d = _weights(d)
    zero = Gauss()
    return tuple(
        tuple(Gauss(d[i]) if i == j else zero for j in range(len(d)))
        for i in range(len(d))
    )


def tv(p: Sequence[Fraction], q: Sequence[Fraction]) -> Fraction:
    """`Universe.MixedCut.tv`: the sum of the positive parts of ``p - q``."""
    p, q = _weights(p), _weights(q)
    if len(p) != len(q):
        raise ValueError("dimension mismatch")
    return sum(
        (max(x - y, Fraction(0)) for x, y in zip(p, q, strict=True)), Fraction(0)
    )


def gain_d(
    p: Sequence[Fraction], q: Sequence[Fraction], effect: dim.Matrix
) -> Fraction:
    """`Universe.MixedCut.gainD`: ``Tr(E diag p) - Tr(E diag q)``."""
    return dim.trace(diag(p), effect) - dim.trace(diag(q), effect)


def accept(p: Sequence[Fraction], q: Sequence[Fraction]) -> dim.Matrix:
    """`Universe.MixedCut.accept` as an effect: the diagonal projector on
    the levels where the first state weighs at least as much."""
    p, q = _weights(p), _weights(q)
    if len(p) != len(q):
        raise ValueError("dimension mismatch")
    return diag([Fraction(int(x >= y)) for x, y in zip(p, q, strict=True)])


def reachable(p: Sequence[Fraction], q: Sequence[Fraction], t: Fraction) -> bool:
    """`Universe.MixedCut.diagonal_cut`."""
    return _rational(t) <= tv(p, q)
