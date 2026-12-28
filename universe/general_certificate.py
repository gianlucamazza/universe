"""Rational factor upper certificates, including singular matrices.

For C = cross^T choose a rational PSD B whose support contains that of C* C.
Let K = C (B + projector_ker B)^-1; then K B = C. An exact weighted LDL
factorization B = sum d v v* gives C = sum d (K v) v*. For B equal to a
trace-normalized polar root, the cost is exactly the rational squared trace
norm even when no rational unitary attains it. For approximations of the
positive root the weighted costs converge. The implementation always checks
the factorization; a bounded search failure is not an impossibility verdict.
"""

from fractions import Fraction

from universe.attainment import DEFAULT_BITS, _inverse, _sum, enclose, kernel_projector
from universe.ring import ONE_G, g
from universe.visibility_bounds import (
    Certificate,
    Matrix,
    Term,
    adjoint,
    identity,
    multiply,
)
from universe.visibility_polar import (
    _act,
    _check,
    _scale,
    _trace,
    positive_terms,
    transpose,
)


def factor_from_root(cross: Matrix, positive: Matrix) -> tuple[Term, ...]:
    n = len(cross)
    _check(cross, n)
    _check(positive, n)
    factors = positive_terms(positive)
    p = kernel_projector(positive)
    inv = _inverse(_sum(positive, p))
    if inv is None:
        raise ValueError("could not invert root plus kernel projector")
    c = transpose(cross)
    k = multiply(c, inv)
    if multiply(k, positive) != c:
        raise ValueError("root support does not contain the input support")
    terms = tuple(Term(v, _act(k, v), d) for d, v in factors)
    Certificate(identity(n), terms).verify_matrix(cross)
    return terms


def exact_certificate(cross: Matrix, root: Matrix, value: Fraction) -> tuple[Term, ...]:
    """Check a normalized rational polar root and construct a tight upper bound."""
    n = len(cross)
    _check(cross, n)
    _check(root, n)
    if type(value) not in (int, Fraction) or value < 0 or _trace(root) != ONE_G:
        raise ValueError("expected a normalized root and nonnegative rational value")
    c = transpose(cross)
    if multiply(adjoint(c), c) != _scale(multiply(root, root), g(value)):
        raise ValueError("incorrect polar Gram witness")
    terms = factor_from_root(cross, root)
    if Certificate(identity(n), terms).verify_matrix(cross).upper != value:
        raise ArithmeticError("upper cost does not match the polar witness")
    return terms


def threshold_certificate(
    cross: Matrix, threshold: Fraction, bits: tuple[int, ...] = DEFAULT_BITS
) -> tuple[Term, ...] | None:
    """Find a checked strict upper certificate, or return inconclusive None."""
    n = len(cross)
    _check(cross, n)
    if type(threshold) not in (int, Fraction):
        raise TypeError("expected an exact rational threshold")
    if not bits or any(type(b) is not int or b < 16 for b in bits):
        raise ValueError("expected precisions of at least 16 bits")
    if threshold <= 0:
        return None
    if all(z.is_zero() for row in cross for z in row):
        return ()
    c = transpose(cross)
    gram = multiply(adjoint(c), c)
    for precision in sorted(bits):
        enclosure = enclose(gram, precision)
        if enclosure is None:
            continue
        _, _, x = enclosure
        terms = factor_from_root(cross, x)
        if Certificate(identity(n), terms).verify_matrix(cross).upper < threshold:
            return terms
    return None
