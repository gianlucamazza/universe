"""Rational effects in any dimension with n squared calibrations.

A matrix is a tuple of rows over the Gaussian rationals. An effect is
Hermitian with ``0 <= <v, E v> <= <v, v>`` on rational vectors. The
calibrations are indexed by the grid ``(k, j)``: the diagonal projector
``P k`` on the diagonal, the projector ``X k j`` onto ``(e_k + e_l)/sqrt 2``
above it and the projector ``Y j k`` onto ``(e_l + i e_k)/sqrt 2`` below it.
`Universe.EffectsDimension.born` says that an additive response is
``Re Tr(rho E)`` with ``rho`` read off the grid, and
`Universe.EffectsDimension.unique_cal` that the grid fixes the response.
`Universe.EffectsDimension.free_cal` says the values are free, and
`Universe.EffectsDimension.fewer_not_enough` that none can be dropped.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from fractions import Fraction
from functools import lru_cache

from universe.ring import Gauss, norm_sq

Vector = tuple[Gauss, ...]
Matrix = tuple[Vector, ...]
Grid = tuple[tuple[Fraction, ...], ...]
Response = Callable[[Matrix], Fraction]

_ZERO = Gauss()
_ONE = Gauss(Fraction(1), Fraction(0))
_I = Gauss(Fraction(0), Fraction(1))
_HALF = Fraction(1, 2)


def _exact(value: object) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError("expected an exact rational")
    return Fraction(value)


def _gauss(value: object) -> Gauss:
    if not isinstance(value, Gauss):
        raise TypeError("expected a Gaussian rational")
    return Gauss(_exact(value.re), _exact(value.im))


def _real(value: Fraction) -> Gauss:
    return Gauss(value, Fraction(0))


def matrix(rows: Sequence[Sequence[Gauss]]) -> Matrix:
    """A checked square matrix over the Gaussian rationals."""
    result = tuple(tuple(_gauss(z) for z in row) for row in rows)
    if any(len(row) != len(result) for row in result):
        raise ValueError("expected a square matrix")
    return result


def vector(entries: Sequence[Gauss]) -> Vector:
    return tuple(_gauss(z) for z in entries)


def _grid(values: Sequence[Sequence[Fraction]]) -> Grid:
    result = tuple(tuple(_exact(v) for v in row) for row in values)
    if any(len(row) != len(result) for row in result):
        raise ValueError("expected n rows of n calibration values")
    return result


def _dimension(n: int) -> None:
    if isinstance(n, bool) or not isinstance(n, int):
        raise TypeError("expected an integer dimension")
    if n < 0:
        raise ValueError("expected a nonnegative dimension")


def _index(n: int, k: int) -> None:
    _dimension(n)
    if isinstance(k, bool) or not isinstance(k, int):
        raise TypeError("expected an integer index")
    if not 0 <= k < n:
        raise ValueError("index outside dimension")


def zero(n: int) -> Matrix:
    """Universe.EffectsDimension.zero."""
    _dimension(n)
    return tuple(tuple(_ZERO for _ in range(n)) for _ in range(n))


def identity(n: int) -> Matrix:
    """Universe.EffectsDimension.one."""
    _dimension(n)
    return tuple(tuple(_ONE if i == j else _ZERO for j in range(n)) for i in range(n))


def add(a: Matrix, b: Matrix) -> Matrix:
    """Universe.EffectsDimension.add."""
    a, b = matrix(a), matrix(b)
    if len(a) != len(b):
        raise ValueError("dimension mismatch")
    return tuple(
        tuple(x + y for x, y in zip(ra, rb, strict=True))
        for ra, rb in zip(a, b, strict=True)
    )


def scale(s: Fraction, a: Matrix) -> Matrix:
    """Universe.EffectsDimension.smul."""
    k = _real(_exact(s))
    return tuple(tuple(k * z for z in row) for row in matrix(a))


def complement(a: Matrix) -> Matrix:
    """I - E."""
    return add(identity(len(a)), scale(Fraction(-1), a))


def is_hermitian(a: Matrix) -> bool:
    """Universe.EffectsDimension.Herm."""
    a = matrix(a)
    n = len(a)
    return all(a[j][i] == a[i][j].conj() for i in range(n) for j in range(n))


def norm(v: Vector) -> Fraction:
    """Universe.EffectsDimension.norm: <v, v>."""
    return sum((norm_sq(z) for z in vector(v)), Fraction(0))


def quad(a: Matrix, v: Vector) -> Fraction:
    """Universe.EffectsDimension.quad: the real part of <v, A v>."""
    a, v = matrix(a), vector(v)
    if len(a) != len(v):
        raise ValueError("dimension mismatch")
    total = _ZERO
    for i, row in enumerate(a):
        for entry, z in zip(row, v, strict=True):
            total = total + v[i].conj() * entry * z
    return total.re


def projector(w: Vector) -> Matrix:
    """Universe.EffectsDimension.proj: the unnormalized |w><w|."""
    w = vector(w)
    return tuple(tuple(x * y.conj() for y in w) for x in w)


def ray_effect(v: Vector) -> Matrix:
    """Universe.EffectsDimension.ray_valid: |v><v| / (1 + <v, v>), no roots."""
    return scale(1 / (1 + norm(v)), projector(v))


def basis(n: int, k: int) -> Vector:
    _index(n, k)
    return tuple(_ONE if i == k else _ZERO for i in range(n))


def two(n: int, k: int, j: int, c: Gauss) -> Vector:
    """Universe.EffectsDimension.two: e_k + c e_l."""
    _index(n, k)
    _index(n, j)
    c = _gauss(c)
    return tuple(
        (_ONE if i == k else _ZERO) + c * (_ONE if i == j else _ZERO) for i in range(n)
    )


@lru_cache(maxsize=None, typed=True)
def p(n: int, k: int) -> Matrix:
    """Universe.EffectsDimension.P: the diagonal projector."""
    return projector(basis(n, k))


@lru_cache(maxsize=None, typed=True)
def x(n: int, k: int, j: int) -> Matrix:
    """Universe.EffectsDimension.X: the projector onto (e_k + e_l)/sqrt 2."""
    _index(n, k)
    _index(n, j)
    if k == j:
        raise ValueError("expected two distinct indices")
    return scale(_HALF, projector(two(n, k, j, _ONE)))


@lru_cache(maxsize=None, typed=True)
def y(n: int, k: int, j: int) -> Matrix:
    """Universe.EffectsDimension.Y: the projector onto (e_k + i e_l)/sqrt 2."""
    _index(n, k)
    _index(n, j)
    if k == j:
        raise ValueError("expected two distinct indices")
    return scale(_HALF, projector(two(n, k, j, _I)))


def calibration(n: int, k: int, j: int) -> Matrix:
    """Universe.EffectsDimension.cal: P on the diagonal, X above, Y below."""
    _index(n, k)
    _index(n, j)
    if k == j:
        return p(n, k)
    return x(n, k, j) if k < j else y(n, j, k)


def calibrate(response: Response, n: int) -> Grid:
    """The n squared calibration values of a response, as a grid."""
    _dimension(n)
    return tuple(
        tuple(_exact(response(calibration(n, k, j))) for j in range(n))
        for k in range(n)
    )


def trace(rho: Matrix, a: Matrix) -> Fraction:
    """Universe.EffectsDimension.tr: Re Tr(rho E)."""
    rho, a = matrix(rho), matrix(a)
    n = len(rho)
    if len(a) != n:
        raise ValueError("dimension mismatch")
    return sum(
        ((rho[k][j] * a[j][k]).re for k in range(n) for j in range(n)),
        Fraction(0),
    )


def density(values: Sequence[Sequence[Fraction]]) -> Matrix:
    """Universe.EffectsDimension.density: rho read off the calibration grid.

    No positivity and no normalization are asked of the values.
    """
    grid = _grid(values)
    n = len(grid)

    def entry(k: int, j: int) -> Gauss:
        if k == j:
            return _real(grid[k][k])
        mean = (grid[k][k] + grid[j][j]) / 2
        if k < j:
            return Gauss(grid[k][j] - mean, mean - grid[j][k])
        return Gauss(grid[j][k] - mean, grid[k][j] - mean)

    return tuple(tuple(entry(k, j) for j in range(n)) for k in range(n))


def parts(e: Matrix) -> list[tuple[Fraction, Matrix]]:
    """Universe.EffectsDimension.parts: E as a signed sum of calibrations.

    Each unordered pair appears twice and carries half of its block.
    """
    e = matrix(e)
    n = len(e)
    result: list[tuple[Fraction, Matrix]] = []
    for k in range(n):
        for j in range(n):
            if k == j:
                result.append((e[k][k].re, p(n, k)))
                continue
            a, b = min(k, j), max(k, j)
            z = e[a][b]
            result += [
                (z.re, x(n, a, b)),
                (-z.im, y(n, a, b)),
                ((z.im - z.re) / 2, p(n, a)),
                ((z.im - z.re) / 2, p(n, b)),
            ]
    return result


def combine(terms: Sequence[tuple[Fraction, Matrix]], n: int) -> Matrix:
    """Universe.EffectsDimension.comb."""
    total = zero(n)
    for weight, effect in terms:
        total = add(total, scale(weight, effect))
    return total


def linear_response(values: Sequence[Sequence[Fraction]]) -> Response:
    """Universe.EffectsDimension.linear: the response with these calibrations.

    It is computed from the decomposition, not from the trace, so that the
    tests compare two independent routes. The linear extension accepts all
    Hermitian matrices of the specified dimension, not just effects.
    """
    grid = _grid(values)
    n = len(grid)
    table = {calibration(n, k, j): grid[k][j] for k in range(n) for j in range(n)}

    def response(effect: Matrix) -> Fraction:
        if len(effect) != n or not is_hermitian(effect):
            raise ValueError("expected a Hermitian matrix of the same dimension")
        return sum((c * table[b] for c, b in parts(effect)), Fraction(0))

    return response


def is_psd(a: Matrix) -> bool:
    """Exact positive semidefiniteness, by Schur complements.

    This is the classical elimination. `Universe.PsdShrink.shrink` is this
    recursion written in Lean, and `Universe.PsdShrink.shrink_iff` proves it
    correct, zero pivots included. Those are theorems about the Lean text:
    this function is not extracted from it. `tests/test_psd_cases.py` runs
    both on the cases of `psd-cases.txt`, which Lean prints.
    """
    a = matrix(a)
    if not is_hermitian(a):
        return False
    if not a:
        return True
    pivot = a[0][0].re
    if pivot < 0:
        return False
    if pivot == 0:
        if any(not z.is_zero() for z in a[0]):
            return False
        return is_psd(tuple(row[1:] for row in a[1:]))
    inverse = _real(1 / pivot)
    return is_psd(
        tuple(
            tuple(a[i][j] - inverse * a[i][0] * a[0][j] for j in range(1, len(a)))
            for i in range(1, len(a))
        )
    )


def is_effect(a: Matrix) -> bool:
    """0 <= E <= I, decided by elimination."""
    return is_psd(a) and is_psd(complement(a))


def complete_normalized_grid(
    values: Sequence[Sequence[Fraction | None]], missing: int
) -> Grid:
    """Recover one missing diagonal calibration from the trace-one constraint.

    Exactly one entry, at (missing, missing), must be None. The completed
    grid need not describe a positive state.
    """
    n = len(values)
    if type(missing) is not int:
        raise TypeError("expected an integer index")
    if not 0 <= missing < n or any(len(row) != n for row in values):
        raise ValueError("expected a square grid and an index in range")
    if values[missing][missing] is not None:
        raise ValueError("missing diagonal must be None")
    if any(
        v is None
        for i, row in enumerate(values)
        for j, v in enumerate(row)
        if (i, j) != (missing, missing)
    ):
        raise ValueError("only one diagonal may be missing")
    result = [
        [Fraction(0) if i == j == missing else _exact(v) for j, v in enumerate(row)]
        for i, row in enumerate(values)
    ]
    result[missing][missing] = 1 - sum((result[k][k] for k in range(n)), Fraction(0))
    return _grid(result)


def is_state_grid(values: Sequence[Sequence[Fraction]]) -> bool:
    """Does the calibration grid specify a trace-one PSD rational matrix?"""
    rho = density(values)
    return trace(rho, identity(len(rho))) == 1 and is_psd(rho)


def bump(n: int, missing: int, k: int, j: int) -> Grid:
    """Universe.StateMinimality.bump: the grid displacement at (k, j).

    It raises position (k, j) by one. For a diagonal position it lowers the
    omitted diagonal (missing, missing), so that the trace is kept. The
    omitted diagonal itself is fixed by normalization and is refused: in
    dimension one this refuses every position.
    """
    _index(n, missing)
    _index(n, k)
    _index(n, j)
    if k == j == missing:
        raise ValueError("the omitted diagonal is fixed by normalization")
    return tuple(
        tuple(
            Fraction(int(a == k and b == j) - int(k == j and a == b == missing))
            for b in range(n)
        )
        for a in range(n)
    )


def box_state(displacement: Sequence[Sequence[Fraction]]) -> Matrix:
    """Universe.StateMinimality.box: I/n plus the displaced grid over 5 n^2.

    The displacement must have entries in [-1, 1] and a diagonal of sum zero.
    `Universe.StateMinimality.box_state` proves that the result is positive
    with trace one and calibrations ``1/n + d/(5 n^2)``.
    """
    d = _grid(displacement)
    n = len(d)
    if n == 0:
        raise ValueError("expected a positive dimension")
    if any(not -1 <= v <= 1 for row in d for v in row):
        raise ValueError("expected displacements in [-1, 1]")
    if sum((d[k][k] for k in range(n)), Fraction(0)) != 0:
        raise ValueError("expected a diagonal of sum zero")
    return add(
        scale(Fraction(1, n), identity(n)), scale(Fraction(1, 5 * n * n), density(d))
    )


def perturbation_pair(n: int, missing: int, k: int, j: int) -> tuple[Matrix, Matrix]:
    """Universe.StateMinimality.grid_lower_bound: two states for (k, j).

    Both are positive with trace one. Their calibrations agree at every
    position other than (k, j) and (missing, missing), and differ at (k, j).
    """
    displaced = box_state(bump(n, missing, k, j))
    return box_state(zero_grid(n)), displaced


def zero_grid(n: int) -> Grid:
    """The zero displacement."""
    _dimension(n)
    return tuple(tuple(Fraction(0) for _ in range(n)) for _ in range(n))
