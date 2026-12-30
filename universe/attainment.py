"""A three-way classifier of the recovery optimum over Q(i), in any dimension.

For a cross matrix ``G`` with ``C = G^T`` the optimum is
``t(C) = (tr sqrt(C* C))^2``. A rational unitary reaches it exactly when ``t``
is a sum of two rational squares (`Descent.criterion`,
`Descent.maximum_iff`); otherwise it is a supremum only
(`Descent.rational_supremum`). `universe.visibility_polar.certify` checks a
proposed root and value. This module finds them, and answers

- ``EXACT_ATTAINABLE``: ``t`` is rational and a sum of two squares; the
  verdict carries the root, the gate and the checked certificate;
- ``SUPREMUM_ONLY``: either ``t`` is rational and not a sum of two squares,
  with the checked root, or ``t`` is irrational, with a rational enclosure
  that contains no admissible rational value;
- ``UNDETERMINED``: the precision allowed did not decide.

Every verdict rests on exact checks. The square root is approximated in
dyadic rationals; the approximation is only a guess. The enclosure of ``t``
uses the monotonicity of the square root: positive ``Y`` and ``X`` with
``Y^2 <= A <= X^2`` have ``tr Y <= tr sqrt(A) <= tr X``. If ``N A`` has
Gaussian integer entries then ``N t`` is an algebraic integer, so a rational
``t`` is a multiple of ``1/N``. The mathematical steps are formalized in
``Descent.trace_square_enclosure`` and ``Descent.rational_optimum_grid``.
The Python implementation is checked separately.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from math import ceil, floor, lcm

from universe import effects_dimension as dim
from universe.ring import ONE_G, ZERO_G, Gauss, g, norm_sq
from universe.visibility_bounds import Matrix, adjoint, identity, multiply
from universe.visibility_polar import PolarWitness, _check, certify, transpose

DEFAULT_BITS = (48, 96, 192)
# `two_squares` is exhaustive with cost sqrt(numerator * denominator).
TWO_SQUARES_LIMIT = 10**14


class Status(Enum):
    EXACT_ATTAINABLE = "EXACT_ATTAINABLE"
    SUPREMUM_ONLY = "SUPREMUM_ONLY"
    UNDETERMINED = "UNDETERMINED"


@dataclass(frozen=True)
class Verdict:
    """``lower <= t <= upper`` always holds; ``value`` is ``t`` when it has
    been proved rational, with ``root`` the trace-one positive root such that
    ``C* C = value root^2``. ``witness`` is the optimal gate and its
    certificate, present exactly for ``EXACT_ATTAINABLE``."""

    status: Status
    lower: Fraction
    upper: Fraction
    value: Fraction | None
    root: Matrix | None
    witness: PolarWitness | None
    reason: str
    irrationality: IrrationalityWitness | None = None


def _subtract(a: Matrix, b: Matrix) -> Matrix:
    return tuple(
        tuple(x - y for x, y in zip(r, s, strict=True))
        for r, s in zip(a, b, strict=True)
    )


def _trace(a: Matrix) -> Fraction:
    return sum((row[i].re for i, row in enumerate(a)), Fraction(0))


def _inverse(a: Matrix) -> Matrix | None:
    """Gauss-Jordan over Q(i); ``None`` for a singular matrix."""
    n = len(a)
    rows = [list(row) + list(unit) for row, unit in zip(a, identity(n), strict=True)]
    for k in range(n):
        pivot = next((i for i in range(k, n) if not rows[i][k].is_zero()), None)
        if pivot is None:
            return None
        rows[k], rows[pivot] = rows[pivot], rows[k]
        scale = rows[k][k].conj() * g(1 / norm_sq(rows[k][k]))
        rows[k] = [z * scale for z in rows[k]]
        for i in range(n):
            if i != k and not rows[i][k].is_zero():
                factor = rows[i][k]
                rows[i] = [
                    x - factor * y for x, y in zip(rows[i], rows[k], strict=True)
                ]
    return tuple(tuple(row[n:]) for row in rows)


def _round(a: Matrix, bits: int) -> Matrix:
    """The Hermitian part, with entries rounded to multiples of ``2^-bits``."""
    scale = 1 << bits

    def cut(x: Fraction) -> Fraction:
        return Fraction(round(x * scale), scale)

    n = len(a)
    return tuple(
        tuple(
            Gauss(
                cut((a[i][j].re + a[j][i].re) / 2),
                cut((a[i][j].im - a[j][i].im) / 2),
            )
            for j in range(n)
        )
        for i in range(n)
    )


def _distance(a: Matrix, b: Matrix) -> Fraction:
    return max(
        max(abs(x.re - y.re), abs(x.im - y.im))
        for r, s in zip(a, b, strict=True)
        for x, y in zip(r, s, strict=True)
    )


def approximate_root(a: Matrix, bits: int) -> Matrix | None:
    """A dyadic guess of the positive square root of a positive definite
    matrix, by the coupled Newton iteration of Denman and Beavers. Nothing
    is claimed about the result: the callers check what they use."""
    work = 3 * bits + 64
    half = g(Fraction(1, 2))
    y, z = _round(a, work), identity(len(a))
    for _ in range(bits + 64):
        inverse_y, inverse_z = _inverse(y), _inverse(z)
        if inverse_y is None or inverse_z is None:
            return None
        step = _round(
            tuple(tuple(half * w for w in r) for r in _sum(y, inverse_z)), work
        )
        z = _round(tuple(tuple(half * w for w in r) for r in _sum(z, inverse_y)), work)
        moved, y = _distance(step, y), step
        if moved <= Fraction(1, 1 << (bits + 8)):
            return y
    return y


def _sum(a: Matrix, b: Matrix) -> Matrix:
    return tuple(
        tuple(x + y for x, y in zip(r, s, strict=True))
        for r, s in zip(a, b, strict=True)
    )


def kernel_projector(a: Matrix) -> Matrix:
    """The orthogonal projector on the kernel of a Hermitian matrix. It is
    rational: ``K (K* K)^-1 K*`` for a basis ``K`` found by elimination."""
    n = len(a)
    rows = [list(row) for row in a]
    pivots: list[int] = []
    for col in range(n):
        k = len(pivots)
        pivot = next((i for i in range(k, n) if not rows[i][col].is_zero()), None)
        if pivot is None:
            continue
        rows[k], rows[pivot] = rows[pivot], rows[k]
        scale = rows[k][col].conj() * g(1 / norm_sq(rows[k][col]))
        rows[k] = [z * scale for z in rows[k]]
        for i in range(n):
            if i != k and not rows[i][col].is_zero():
                factor = rows[i][col]
                rows[i] = [
                    x - factor * y for x, y in zip(rows[i], rows[k], strict=True)
                ]
        pivots.append(col)
    free = [col for col in range(n) if col not in pivots]
    if not free:
        return tuple(tuple(ZERO_G for _ in range(n)) for _ in range(n))
    basis = []
    for col in free:
        v = [ZERO_G] * n
        v[col] = ONE_G
        for k, lead in enumerate(pivots):
            v[lead] = -rows[k][col]
        basis.append(tuple(v))
    k_star = tuple(tuple(z.conj() for z in v) for v in basis)
    k_mat = adjoint(k_star)
    inner = _inverse(multiply(k_star, k_mat))
    assert inner is not None
    return multiply(multiply(k_mat, inner), k_star)


@dataclass(frozen=True)
class RootEnclosure:
    """Independently replayable exact inequality witness Y² <= A <= X²."""

    lower_matrix: Matrix
    upper_matrix: Matrix

    def verify(self, gram: Matrix) -> tuple[Fraction, Fraction]:
        n = len(gram)
        _check(gram, n)
        y, x = self.lower_matrix, self.upper_matrix
        _check(y, n)
        _check(x, n)
        if not (
            dim.is_psd(y)
            and dim.is_psd(x)
            and dim.is_psd(_subtract(gram, multiply(y, y)))
            and dim.is_psd(_subtract(multiply(x, x), gram))
        ):
            raise ValueError("invalid root enclosure")
        lo, hi = _trace(y), _trace(x)
        if not 0 <= lo <= hi:
            raise ValueError("invalid enclosure traces")
        return lo * lo, hi * hi


@dataclass(frozen=True)
class IrrationalityWitness:
    """A certificate excluding every rational value on the admissible grid.

    Replay does not call the square-root approximator or classifier. The
    mathematical contract is the operator monotonicity of the positive root
    and algebraic integrality of N times a rational optimum.
    """

    denominator: int
    enclosures: tuple[RootEnclosure, ...]

    def verify(self, cross: Matrix) -> tuple[Fraction, Fraction]:
        n = len(cross)
        _check(cross, n)
        c = transpose(cross)
        gram = multiply(adjoint(c), c)
        step = _denominator(gram)
        if (
            type(self.denominator) is not int
            or self.denominator != step
            or not self.enclosures
        ):
            raise ValueError("incorrect grid or empty enclosure certificate")
        lower, upper = Fraction(0), _trace(gram) * n
        for enclosure in self.enclosures:
            lo, hi = enclosure.verify(gram)
            lower, upper = max(lower, lo), min(upper, hi)
        if lower > upper or ceil(lower * step) <= floor(upper * step):
            raise ValueError("enclosure does not exclude every rational candidate")
        return lower, upper


def _enclosure(gram: Matrix, bits: int) -> RootEnclosure | None:
    """Find exact positive matrices Y and X with Y² <= gram <= X².

    Both vanish on the kernel of gram; None is an inconclusive search.
    The witness stores both matrices rather than merely their traces.
    """
    n = len(gram)
    kernel = kernel_projector(gram)
    support = _subtract(identity(n), kernel)
    level = _trace(gram) / n
    if level <= 0:
        return None
    # On the kernel the matrix is lifted to a harmless positive level.
    lifted = _sum(gram, tuple(tuple(g(level) * z for z in row) for row in kernel))
    guess = approximate_root(lifted, bits)
    if guess is None:
        return None
    guess = multiply(multiply(support, guess), support)
    eta = Fraction(1, 1 << bits)
    for _ in range(bits):
        shift = tuple(tuple(g(eta) * z for z in row) for row in support)
        above, below = _sum(guess, shift), _subtract(guess, shift)
        if (
            dim.is_psd(above)
            and dim.is_psd(below)
            and dim.is_psd(_subtract(multiply(above, above), gram))
            and dim.is_psd(_subtract(gram, multiply(below, below)))
        ):
            return RootEnclosure(below, above)
        eta *= 2
    return None


def enclose(gram: Matrix, bits: int) -> tuple[Fraction, Fraction, Matrix] | None:
    """Compatibility wrapper supplying the original trace bounds and X."""
    found = _enclosure(gram, bits)
    if found is None:
        return None
    return _trace(found.lower_matrix), _trace(found.upper_matrix), found.upper_matrix


def _reconstruct(x: Matrix, bits: int) -> Matrix | None:
    """The simplest rationals near ``X / tr X``: a guess of the root."""
    total = _trace(x)
    if total <= 0:
        return None
    limit = 1 << max(4, bits // 2 - 8)

    def near(v: Fraction) -> Fraction:
        return (v / total).limit_denominator(limit)

    return tuple(tuple(Gauss(near(z.re), near(z.im)) for z in row) for row in x)


def _denominator(a: Matrix) -> int:
    return lcm(
        *(d for row in a for z in row for d in (z.re.denominator, z.im.denominator))
    )


def classify(cross: Matrix, bits: tuple[int, ...] = DEFAULT_BITS) -> Verdict:
    """Classify the optimum of ``|sum W[i][j] cross[i][j]|^2`` over the
    rational unitaries ``W``, the convention of
    `universe.visibility_bounds.Certificate.verify_matrix`."""
    n = len(cross)
    _check(cross, n)
    if not bits or any(type(b) is not int or b < 16 for b in bits):
        raise ValueError("expected precisions of at least 16 bits")
    c = transpose(cross)
    gram = multiply(adjoint(c), c)
    if all(z.is_zero() for row in gram for z in row):
        root = tuple(
            tuple(ONE_G if i == j == 0 else ZERO_G for j in range(n)) for i in range(n)
        )
        witness = certify(cross, root, Fraction(0))
        assert witness is not None
        zero = Fraction(0)
        return Verdict(
            Status.EXACT_ATTAINABLE, zero, zero, zero, root, witness, "zero matrix"
        )
    step = _denominator(gram)
    lower, upper = Fraction(0), _trace(gram) * n
    reason = "the square root could not be approximated"
    best_lower: Matrix | None = None
    best_upper: Matrix | None = None
    for precision in sorted(bits):
        found = _enclosure(gram, precision)
        if found is None:
            continue
        lo, hi = found.verify(gram)
        x = found.upper_matrix
        # Both PSD inequalities use the same Gram matrix. Keep the two
        # tightest endpoints even when they came from different precisions.
        if lo >= lower:
            lower, best_lower = lo, found.lower_matrix
        if hi <= upper:
            upper, best_upper = hi, x
        first, last = ceil(lower * step), floor(upper * step)
        if first > last:
            # Both initial endpoints are on the grid, so exclusion requires
            # two improved endpoints. Replay one pair as in the Lean theorem.
            if best_lower is None or best_upper is None:
                raise ArithmeticError("grid exclusion without two checked bounds")
            pair = RootEnclosure(best_lower, best_upper)
            proof = IrrationalityWitness(step, (pair,))
            if proof.verify(cross) != (lower, upper):
                raise ArithmeticError("irrationality witness does not replay")
            return Verdict(
                Status.SUPREMUM_ONLY,
                lower,
                upper,
                None,
                None,
                None,
                f"irrational optimum: no multiple of 1/{step} in the enclosure",
                proof,
            )
        if first < last:
            reason = "several rational candidates in the enclosure"
            continue
        value = Fraction(first, step)
        if value.numerator * value.denominator > TWO_SQUARES_LIMIT:
            reason = "candidate too large for the exhaustive two-squares search"
            continue
        reason = f"candidate {value} not confirmed by a rational root"
        guess = _reconstruct(x, precision)
        if guess is None:
            continue
        try:
            witness = certify(cross, guess, value)
        except (ValueError, ArithmeticError):
            continue
        if witness is None:
            return Verdict(
                Status.SUPREMUM_ONLY,
                value,
                value,
                value,
                guess,
                None,
                "rational optimum that is not a sum of two rational squares",
            )
        return Verdict(
            Status.EXACT_ATTAINABLE,
            value,
            value,
            value,
            guess,
            witness,
            "rational optimum, a sum of two rational squares",
        )
    return Verdict(Status.UNDETERMINED, lower, upper, None, None, None, reason)
