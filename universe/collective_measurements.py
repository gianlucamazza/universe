"""Collective measurements on two copies of the recovered qubit.

One copy is ``rho_a = [[1, conj a], [a, 1]] / 2`` with coherence ``a = g z``.
A two-outcome measurement is an effect ``0 <= E <= I``; it accepts with
probability ``Tr(rho E)``. For two hypotheses the error weight is
``W = (1 - Tr(rho E)) + Tr(sigma E)``, twice the equal-prior error.

`Universe.CollectiveMeasurements.single_copy` bounds every one-copy effect,
`Universe.CollectiveMeasurements.collective_two` every effect on two copies of
equal visibility. Everything here is exact arithmetic over Gaussian rationals.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator, Sequence
from fractions import Fraction
from math import isqrt

from universe import sampling
from universe.effects_dimension import matrix as exact_matrix
from universe.effects_dimension import vector as exact_vector
from universe.ring import Gauss, norm_sq

Matrix = tuple[tuple[Gauss, ...], ...]
Vector = tuple[Gauss, ...]

_ZERO = Gauss()
_HALF = Fraction(1, 2)


def scale(s: Fraction, z: Gauss) -> Gauss:
    return Gauss(s * z.re, s * z.im)


def qubit(a: Gauss) -> Matrix:
    """One copy with equal populations and coherence a, |a| <= 1."""
    if norm_sq(a) > 1:
        raise ValueError("coherence outside the unit disc")
    half = Gauss(_HALF)
    return ((half, scale(_HALF, a.conj())), (scale(_HALF, a), half))


def kron(left: Matrix, right: Matrix) -> Matrix:
    """Tensor product; the row index is 2 * left + right."""
    n, m = len(left), len(right)
    return tuple(
        tuple(left[i // m][j // m] * right[i % m][j % m] for j in range(n * m))
        for i in range(n * m)
    )


def pair(a: Gauss) -> Matrix:
    """Two independent copies."""
    return kron(qubit(a), qubit(a))


def add(left: Matrix, right: Matrix) -> Matrix:
    return tuple(
        tuple(x + y for x, y in zip(r, s, strict=True))
        for r, s in zip(left, right, strict=True)
    )


def smul(s: Fraction, matrix: Matrix) -> Matrix:
    return tuple(tuple(scale(s, x) for x in row) for row in matrix)


def identity(n: int) -> Matrix:
    return tuple(tuple(Gauss(Fraction(i == j)) for j in range(n)) for i in range(n))


def trace_product(rho: Matrix, effect: Matrix) -> Fraction:
    """Re Tr(rho E)."""
    rho, effect = exact_matrix(rho), exact_matrix(effect)
    n = len(rho)
    if len(effect) != n:
        raise ValueError("dimension mismatch")
    total = Fraction(0)
    for i in range(n):
        for j in range(n):
            total += (rho[i][j] * effect[j][i]).re
    return total


def error_weight(rho: Matrix, sigma: Matrix, effect: Matrix) -> Fraction:
    """W when the effect accepts rho: miss on rho plus false alarm on sigma."""
    return 1 - trace_product(rho, effect) + trace_product(sigma, effect)


def dot(u: Vector, v: Vector) -> Gauss:
    total = _ZERO
    for x, y in zip(u, v, strict=True):
        total += x.conj() * y
    return total


def projector(x: Vector) -> Matrix:
    """|x><x| / <x, x> for a nonzero rational vector."""
    x = exact_vector(x)
    n = dot(x, x).re
    if n == 0:
        raise ValueError("zero vector")
    return tuple(tuple(scale(1 / n, xi * xj.conj()) for xj in x) for xi in x)


def average(vectors: Sequence[Vector], weight: Fraction = Fraction(1)) -> Matrix:
    """weight times the mean of the projectors: an effect for 0 <= weight <= 1."""
    if isinstance(weight, bool) or not isinstance(weight, (int, Fraction)):
        raise TypeError("expected an exact rational weight")
    weight = Fraction(weight)
    if not vectors or not 0 <= weight <= 1:
        raise ValueError("need vectors and a weight in [0, 1]")
    total = projector(vectors[0])
    for x in vectors[1:]:
        total = add(total, projector(x))
    return smul(weight / len(vectors), total)


def is_hermitian(matrix: Matrix) -> bool:
    matrix = exact_matrix(matrix)
    n = len(matrix)
    return all(matrix[i][j] == matrix[j][i].conj() for i in range(n) for j in range(n))


def is_positive(matrix: Matrix) -> bool:
    """Exact test of M >= 0 for a Hermitian matrix, by Schur complements."""
    matrix = exact_matrix(matrix)
    if not is_hermitian(matrix):
        return False
    rows = [list(row) for row in matrix]
    while rows:
        pivot = rows[0][0].re
        if pivot < 0:
            return False
        if pivot == 0:
            if any(not x.is_zero() for x in rows[0]):
                return False
            rows = [row[1:] for row in rows[1:]]
            continue
        rows = [
            [
                rows[i][j] - scale(1 / pivot, rows[i][0] * rows[0][j])
                for j in range(1, len(rows))
            ]
            for i in range(1, len(rows))
        ]
    return True


def is_effect(matrix: Matrix) -> bool:
    """0 <= E <= I."""
    return is_positive(matrix) and is_positive(
        add(identity(len(matrix)), smul(Fraction(-1), matrix))
    )


def partial_traces(matrix: Matrix) -> tuple[Matrix, Matrix]:
    """The two one-copy marginals of a two-copy matrix."""
    first = tuple(
        tuple(matrix[2 * i][2 * j] + matrix[2 * i + 1][2 * j + 1] for j in range(2))
        for i in range(2)
    )
    second = tuple(
        tuple(matrix[i][j] + matrix[2 + i][2 + j] for j in range(2)) for i in range(2)
    )
    return first, second


def quadrature_effect(c: Gauss) -> Matrix:
    """(I + Re(c) X + Im(c) Y) / 2: the outcome +1 of the quadrature c."""
    if norm_sq(c) != 1:
        raise ValueError("direction must be a unit")
    return qubit(c)


def single_bound(a: Gauss, b: Gauss) -> Fraction:
    """Upper bound on (1 - W)^2 for one copy: |a - b|^2 / 4."""
    return norm_sq(a - b) / 4


def collective_bound(a: Gauss, b: Gauss) -> Fraction:
    """Upper bound on (1 - W)^2 for two copies: |a - b|^2 (4 + |a + b|^2) / 16."""
    if norm_sq(a) != norm_sq(b):
        raise ValueError("the two coherences must have the same modulus")
    return norm_sq(a - b) * (4 + norm_sq(a + b)) / 16


def gap_vectors(a: Gauss, b: Gauss) -> tuple[Vector, Vector]:
    """u, v with 8 (rho_a x rho_a - rho_b x rho_b) = |v><u| + |u><v|."""
    d, s = a - b, a + b
    two = Gauss(Fraction(2))
    return (d.conj(), _ZERO, _ZERO, d), (s.conj(), two, two, s)


def difference(a: Gauss, b: Gauss) -> Matrix:
    return add(pair(a), smul(Fraction(-1), pair(b)))


def rational_sqrt(x: Fraction) -> Fraction | None:
    if x < 0:
        return None
    n, d = isqrt(x.numerator), isqrt(x.denominator)
    return Fraction(n, d) if n * n == x.numerator and d * d == x.denominator else None


def optimal_effect(a: Gauss, b: Gauss) -> Matrix | None:
    """The projector that attains the collective bound, when it is rational."""
    u, v = gap_vectors(a, b)
    nu, nv = dot(u, u).re, dot(v, v).re
    if nu == 0:
        return None
    ratio = rational_sqrt(nv / nu)
    if ratio is None:
        return None
    return projector(tuple(scale(ratio, x) + y for x, y in zip(u, v, strict=True)))


def optimal_policy(a: Gauss, b: Gauss) -> Callable[[sampling.Word], Gauss] | None:
    """Two adaptive quadratures that attain the collective bound, when rational.

    The first is along a - b. The second is along (a - b) ± |a - b| (a + b) / 2,
    with the sign of the first outcome.
    """
    d = a - b
    length = rational_sqrt(norm_sq(d))
    if length is None or length == 0:
        return None
    first = scale(1 / length, d)
    turn = scale(length / 2, a + b)
    second = {}
    for bit, vector in ((True, d + turn), (False, d - turn)):
        size = rational_sqrt(norm_sq(vector))
        if size is None or size == 0:
            return None
        second[bit] = scale(1 / size, vector)
    return lambda word: second[word[0]] if word else first


def adaptive_weight(
    choose: Callable[[sampling.Word], Gauss], a: Gauss, b: Gauss, n: int = 2
) -> Fraction:
    """Optimal W of an adaptive quadrature policy on n fresh copies."""
    p = sampling.adaptive_law(lambda word: (choose(word).conj() * a).re, n)
    q = sampling.adaptive_law(lambda word: (choose(word).conj() * b).re, n)
    return sampling.error_weight(p, q)


def directions(bound: int) -> Iterator[Gauss]:
    """Rational points of the unit circle from Pythagorean triples."""
    seen = set()
    for m in range(-bound, bound + 1):
        for k in range(bound + 1):
            if m == 0 and k == 0:
                continue
            n = m * m + k * k
            c = Gauss(Fraction(m * m - k * k, n), Fraction(2 * m * k, n))
            if c not in seen:
                seen.add(c)
                yield c


def best_fixed(a: Gauss, b: Gauss, grid: Sequence[Gauss]) -> Fraction:
    """Least W over pairs of grid directions fixed in advance."""
    best = Fraction(2)
    for c in grid:
        for e in grid:
            means = [((c.conj() * x).re, (e.conj() * x).re) for x in (a, b)]
            p, q = sampling.law(means[0]), sampling.law(means[1])
            best = min(best, sampling.error_weight(p, q))
    return best


def best_adaptive(a: Gauss, b: Gauss, grid: Sequence[Gauss]) -> Fraction:
    """Least W over adaptive policies with grid directions."""
    best = Fraction(2)
    for c in grid:
        p1, q1 = (1 + (c.conj() * a).re) / 2, (1 + (c.conj() * b).re) / 2
        total = Fraction(0)
        for p, q in ((p1, q1), (1 - p1, 1 - q1)):
            branch = min(p, q)
            for e in grid:
                ma, mb = (e.conj() * a).re, (e.conj() * b).re
                branch = min(
                    branch,
                    min(p * (1 + ma), q * (1 + mb)) / 2
                    + min(p * (1 - ma), q * (1 - mb)) / 2,
                )
            total += branch
        best = min(best, total)
    return best


def _vector(*entries: int) -> Vector:
    return tuple(Gauss(Fraction(x)) for x in entries)


# Entangled copies: each marginal is the qubit of coherence ±3/5.
ENTANGLED_PLUS = projector(_vector(3, 1, 1, 3))
ENTANGLED_MINUS = projector(_vector(1, -3, -3, 1))

_PP, _PM = projector(_vector(1, 1, 1, 1)), projector(_vector(1, -1, 1, -1))
_MP, _MM = projector(_vector(1, 1, -1, -1)), projector(_vector(1, -1, -1, 1))
# Classically correlated copies with the same marginals.
CLASSICAL_PLUS = add(
    smul(Fraction(3, 5), _PP), add(smul(Fraction(1, 5), _PM), smul(Fraction(1, 5), _MP))
)
CLASSICAL_MINUS = add(smul(Fraction(1, 5), _PP), smul(Fraction(4, 5), _MM))
BOTH_MINUS = _MM
