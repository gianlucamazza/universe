"""Finite exact polar certificates in arbitrary dimension over Q(i).

Given a proposed trace-normalized positive polar root R and t = ||C||_*^2
with C = G^T, check t R^2 = C^* C and construct an optimal rational
unitary iff t is a sum of two rational squares. This is a certificate
checker, not a general algebraic square-root extraction algorithm.
"""

from dataclasses import dataclass
from fractions import Fraction

from universe.rational_recovery import _align_steps
from universe.ring import ONE_G, ZERO_G, Gauss, g
from universe.visibility_bounds import (
    Certificate,
    Matrix,
    Row,
    Term,
    _validate,
    adjoint,
    identity,
    multiply,
)
from universe.visibility_optimum import two_squares


def transpose(a: Matrix) -> Matrix:
    return tuple(zip(*a, strict=True))


def _scale(a: Matrix, c: Gauss) -> Matrix:
    return tuple(tuple(c * z for z in row) for row in a)


def _act(a: Matrix, v: Row) -> Row:
    return tuple(sum((x * y for x, y in zip(row, v, strict=True)), ZERO_G) for row in a)


def _trace(a: Matrix) -> Gauss:
    return sum((row[i] for i, row in enumerate(a)), ZERO_G)


def _check(a: Matrix, n: int) -> None:
    if n < 1 or len(a) != n:
        raise ValueError("nonempty square matrix required")
    for row in a:
        _validate(row, n)


def positive_terms(a: Matrix) -> tuple[tuple[Fraction, Row], ...]:
    """Exact LDL-style PSD check, permitting zero pivots and singular roots."""
    n = len(a)
    _check(a, n)
    if a != adjoint(a):
        raise ValueError("root must be Hermitian")
    residual = a
    out = []
    for i in range(n):
        d = Fraction(residual[i][i].re)
        if d < 0:
            raise ValueError("root not positive semidefinite")
        if d == 0:
            if any(row[i] != ZERO_G for row in residual):
                raise ValueError("nonzero column at zero pivot")
            continue
        v = tuple(g(1 / d) * row[i] for row in residual)
        out.append((d, v))
        residual = tuple(
            tuple(residual[j][k] - g(d) * v[j] * v[k].conj() for k in range(n))
            for j in range(n)
        )
    if any(z != ZERO_G for row in residual for z in row):
        raise ArithmeticError("incomplete LDL decomposition")
    return tuple(out)


def align_columns(source: Matrix, target: Matrix) -> Matrix:
    """Rational simultaneous alignment, including rank-deficient matrices."""
    n = len(source)
    _check(source, n)
    _check(target, n)
    if multiply(adjoint(source), source) != multiply(adjoint(target), target):
        raise ValueError("different Gram matrices")
    steps = _align_steps(list(transpose(source)), list(transpose(target)))
    if steps is None:
        raise ArithmeticError("alignment failed construction")
    columns = []
    for col in transpose(identity(n)):
        for step in steps:
            col = step.apply(col)
        columns.append(col)
    u = transpose(tuple(columns))
    if multiply(u, source) != target or multiply(adjoint(u), u) != identity(n):
        raise ArithmeticError("alignment failed verification")
    return u


@dataclass(frozen=True)
class PolarWitness:
    gate: Matrix
    terms: tuple[Term, ...]
    gain: Gauss

    def verify(self, cross: Matrix) -> Fraction:
        """Verify attained gain and matching universal factor upper bound."""
        _validate((self.gain,), 1)
        bound = Certificate(self.gate, self.terms).verify_matrix(cross)
        if bound.gain != self.gain:
            raise ValueError("gain mismatch")
        if bound.upper != bound.lower:
            raise ValueError("nonmatching upper and lower bounds")
        return bound.lower


def certify(cross: Matrix, root: Matrix, value: Fraction) -> PolarWitness | None:
    """Return None only for a verified rational norm obstruction.

    Malformed or incorrect proposed certificates raise ValueError instead.
    The two-squares decision is exhaustive, not optimized for huge inputs.
    """
    n = len(cross)
    _check(cross, n)
    _check(root, n)
    if type(value) not in (int, Fraction) or value < 0:
        raise ValueError("nonnegative rational squared trace required")
    if _trace(root) != ONE_G:
        raise ValueError("root trace must be one")
    factors = positive_terms(root)
    c = transpose(cross)
    if multiply(adjoint(c), c) != _scale(multiply(root, root), g(value)):
        raise ValueError("incorrect polar Gram witness")
    amplitude = two_squares(value)
    if amplitude is None:
        return None
    gate = align_columns(c, _scale(root, amplitude))
    ts = tuple(
        Term(v, tuple(amplitude * z for z in _act(adjoint(gate), v)), d)
        for d, v in factors
    )
    w = PolarWitness(gate, ts, amplitude)
    if w.verify(cross) != value:
        raise ArithmeticError("incorrect optimality certificate")
    return w
