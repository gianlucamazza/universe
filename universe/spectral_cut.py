"""Two noncommuting mixed states: spectral cut and certified rational bounds.

Mirrors `Universe.SpectralCut`. A Hermitian operator is a list of real
weights and vectors, ``sum c |u><u|`` with the vectors not normalized
(`Universe.SpectralCut.Ens`). Any list with the matrix of ``rho - sigma`` is
a dual certificate: every effect gains at most ``sum c+ <u, u>``
(`Universe.SpectralCut.certificate_upper`). When the vectors are nonzero and
orthogonal in pairs the list is a rational spectral decomposition, the bound
is the sum of the positive eigenvalues and a rational projector reaches it
(`Universe.SpectralCut.spectral_cut`, `Universe.SpectralCut.spectral_maximum`).

The pair `RHO`, `SIGMA` in dimension three has no such decomposition: the
supremum of the gain is the square root of two
(`Universe.SpectralCut.root_two_cut`,
`Universe.SpectralCut.root_two_no_maximum`), and the certificates `cert`
come down to it (`Universe.SpectralCut.root_two_certificates`). Everything is
exact.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

from universe import effects_dimension as dim
from universe.mixed_cut import Slices
from universe.ring import Gauss

Ens = list[tuple[Fraction, dim.Vector]]


def _rational(value: object) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError("expected an exact rational")
    return Fraction(value)


def ens(terms: Sequence[tuple[Fraction, dim.Vector]]) -> Ens:
    """A checked list of weights and vectors of one dimension."""
    result = [(_rational(c), dim.vector(u)) for c, u in terms]
    if len({len(u) for _, u in result}) > 1:
        raise ValueError("dimension mismatch")
    return result


def inner(u: dim.Vector, v: dim.Vector) -> Gauss:
    """``<u, v>``, conjugate linear in the first argument."""
    if len(u) != len(v):
        raise ValueError("dimension mismatch")
    total = Gauss()
    for x, y in zip(u, v, strict=True):
        total = total + x.conj() * y
    return total


def resp(terms: Sequence[tuple[Fraction, dim.Vector]], effect: dim.Matrix) -> Fraction:
    """`Universe.SpectralCut.resp`: ``sum c <u, E u>``."""
    return sum((c * dim.quad(effect, u) for c, u in ens(terms)), Fraction(0))


def bound(terms: Sequence[tuple[Fraction, dim.Vector]]) -> Fraction:
    """`Universe.SpectralCut.bound`: ``sum c+ <u, u>``."""
    return sum((max(c, Fraction(0)) * dim.norm(u) for c, u in ens(terms)), Fraction(0))


def op(terms: Sequence[tuple[Fraction, dim.Vector]], n: int) -> dim.Matrix:
    """`Universe.SpectralCut.op`: the matrix ``sum c |u><u|``."""
    result = dim.zero(n)
    for c, u in ens(terms):
        if len(u) != n:
            raise ValueError("dimension mismatch")
        result = dim.add(result, dim.scale(c, dim.projector(u)))
    return result


def is_orthogonal(terms: Sequence[tuple[Fraction, dim.Vector]]) -> bool:
    """`Universe.SpectralCut.Orth`: nonzero vectors, orthogonal in pairs."""
    vectors = [u for _, u in ens(terms)]
    if any(dim.norm(u) == 0 for u in vectors):
        return False
    return all(
        inner(vectors[i], vectors[j]).is_zero()
        for i in range(len(vectors))
        for j in range(i + 1, len(vectors))
    )


def accept(terms: Sequence[tuple[Fraction, dim.Vector]], n: int) -> dim.Matrix:
    """`Universe.SpectralCut.accept`: the rational projector on the vectors
    of nonnegative weight. An effect when the list is orthogonal."""
    checked = ens(terms)
    if not is_orthogonal(checked):
        raise ValueError("expected nonzero orthogonal vectors")
    return op([(1 / dim.norm(u), u) for c, u in checked if c >= 0], n)


def reachable(terms: Sequence[tuple[Fraction, dim.Vector]], t: Fraction) -> bool:
    """`Universe.SpectralCut.spectral_cut`, for an orthogonal list."""
    if not is_orthogonal(terms):
        raise ValueError("expected nonzero orthogonal vectors")
    return _rational(t) <= bound(terms)


def splits(rho: dim.Matrix, sigma: dim.Matrix, terms: Sequence) -> bool:
    """The hypothesis of `Universe.SpectralCut.splits_matrix`:
    ``rho = sigma + sum c |u><u|`` entry by entry."""
    rho, sigma = dim.matrix(rho), dim.matrix(sigma)
    if len(rho) != len(sigma):
        raise ValueError("dimension mismatch")
    return rho == dim.add(sigma, op(terms, len(rho)))


def signed(hs: Slices) -> Ens:
    """`Universe.SpectralCut.signed`: the two reduced states of a fragment."""
    one = Fraction(1)
    return ens([(one, u) for u, _ in hs] + [(-one, v) for _, v in hs])


def levels(p: Sequence[Fraction], q: Sequence[Fraction]) -> Ens:
    """`Universe.SpectralCut.levels`: two diagonal states."""
    if len(p) != len(q) or not p:
        raise ValueError("expected two diagonals of one positive dimension")
    n = len(p)
    return [
        (_rational(x) - _rational(y), dim.basis(n, i))
        for i, (x, y) in enumerate(zip(p, q, strict=True))
    ]


# The pair without a rational spectral decomposition.

_ONE, _ZERO = Gauss(Fraction(1)), Gauss()


def _plane(x: Fraction, y: Fraction) -> dim.Vector:
    """``x e0 + y e1`` in dimension three."""
    return (Gauss(_rational(x)), Gauss(_rational(y)), _ZERO)


E0, E1, E2 = (dim.basis(3, k) for k in range(3))
PLUS = _plane(Fraction(1), Fraction(1))
MINUS = _plane(Fraction(1), Fraction(-1))
RHO: Ens = [(Fraction(1), PLUS), (Fraction(1), E0), (Fraction(1), E2)]
SIGMA: Ens = [(Fraction(2), E1), (Fraction(1), E0), (Fraction(1), E2)]
TAU: Ens = [(Fraction(1), MINUS), (Fraction(1), E0), (Fraction(1), E2)]
AXES: Ens = [(Fraction(1), PLUS), (Fraction(-1), MINUS)]


def gain(rho: Sequence, sigma: Sequence, effect: dim.Matrix) -> Fraction:
    """The difference of the two responses of an effect."""
    return resp(rho, effect) - resp(sigma, effect)


def cert(c: Fraction) -> Ens:
    """`Universe.SpectralCut.cert` with ``k = 1/(4c)``: a certificate of
    ``RHO - SIGMA`` whose bound is ``1/c + c/2``."""
    c = _rational(c)
    if c <= 0:
        raise ValueError("expected a positive parameter")
    k = 1 / (4 * c)
    return [
        (k, _plane(1 + c, Fraction(1))),
        (k, _plane(Fraction(1), c - 1)),
        (-k, _plane(1 - c, Fraction(1))),
        (-k, _plane(Fraction(1), -1 - c)),
    ]


def root_two_reachable(t: Fraction) -> bool:
    """`Universe.SpectralCut.root_two_cut`: ``t <= 0`` or ``t^2 <= 2``."""
    t = _rational(t)
    return t <= 0 or t * t <= 2
