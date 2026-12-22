"""Exact strict-threshold construction for two accessible words.

No real-valued square root, numerical SVD, denominator search or approximate
unitarity. See theorem cut in RationalCut.lean for the rational cut equivalence.
"""

from fractions import Fraction
from math import isqrt

from universe.ring import ONE_G, ZERO_G, g, norm_sq
from universe.visibility_bounds import Matrix
from universe.visibility_optimum import (
    det,
    det_norm,
    frobenius,
    is_unitary,
    visibility_sq,
)


def _rat(x: int | Fraction) -> Fraction:
    if isinstance(x, bool) or not isinstance(x, (int, Fraction)):
        raise TypeError("expected an exact rational")
    return Fraction(x)


def square_between(q: int | Fraction, h: int | Fraction) -> Fraction:
    """Explicit positive r with q < r² < h for 0 <= q < h."""
    q, h = _rat(q), _rat(h)
    if not 0 <= q < h:
        raise ValueError("expected 0 <= q < h")
    k = 1 + (2 * q + 3) / (h - q)
    r = (isqrt((k * k * q).__floor__()) + 1) / k
    if not q < r * r < h:
        raise ArithmeticError("square separator failed")
    return r


def sphere_support(
    vector: tuple[Fraction, ...], r: int | Fraction
) -> tuple[Fraction, ...]:
    """Rational unit vector with dot(vector, unit) > r.

    Stereographic construction. Used on 2 and 4 coordinates; it also works
    in any positive dimension when 0 < r and r² < the squared vector norm.
    """
    r = _rat(r)
    v = tuple(_rat(x) for x in vector)
    if not v or r <= 0 or not r * r < sum(x * x for x in v):
        raise ValueError("threshold is not strictly below the vector norm")
    sign = -1 if v[0] < 0 else 1
    a, *tail = (sign * x for x in v)
    s = r + a
    length = sum((x * x for x in tail), Fraction(0))
    denom = s * s + length
    unit = ((s * s - length) / denom, *(2 * s * x / denom for x in tail))
    result = tuple(sign * x for x in unit)
    if (
        sum(x * x for x in result) != 1
        or sum(x * y for x, y in zip(v, result, strict=True)) <= r
    ):
        raise ArithmeticError("rational support construction failed")
    return result


def below(m: Matrix, q: int | Fraction) -> bool:
    """Strict rational lower cut: q < F+2√D."""
    q = _rat(q)
    f, d = frobenius(m), det_norm(m)
    return q < f or (q - f) ** 2 < 4 * d


def threshold_gate(m: Matrix, q: int | Fraction) -> Matrix | None:
    """Return exact unitary W with V² > q, or None iff impossible.

    Both arithmetic obstruction cases of visibility_optimum.optimum are
    handled. This is a threshold witness, not a maximizing-gate algorithm.
    """
    q = _rat(q)
    if not below(m, q):
        return None
    if q < 0:
        return ((ONE_G, ZERO_G), (ZERO_G, ONE_G))
    f, z = frobenius(m), det(m)
    if q < f:
        omega = g(1 if z.re >= 0 else -1)
    else:
        r = square_between(((q - f) / 2) ** 2, norm_sq(z))
        u, v = sphere_support((z.re, -z.im), r)
        omega = g(u, v)
    a = m[0][0].conj() + omega * m[1][1]
    b = m[1][0].conj() - omega * m[0][1]
    r = square_between(q, norm_sq(a) + norm_sq(b))
    x1, x2, y1, y2 = sphere_support((a.re, a.im, b.re, b.im), r)
    x, y = g(x1, x2), g(y1, y2)
    w = ((x, -(omega * y.conj())), (y, omega * x.conj()))
    if not is_unitary(w) or not q < visibility_sq(w, m):
        raise ArithmeticError("unitary threshold witness failed")
    return w
