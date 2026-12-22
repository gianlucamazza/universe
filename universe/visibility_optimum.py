"""Ottimo della visibilità con due parole accessibili, deciso dalla matrice incrociata.

Per `G` due per due su ℚ(i) e una porta unitaria `W` il guadagno è
`g(W) = Σ Wᵢⱼ Gᵢⱼ`. Con `F = Σ |Gᵢⱼ|²` e `D = |det G|²` vale
`|g(W)|² ≤ F + 2√D` (`Universe.VisibilityOptimum.upper`, scritto senza radici).
Il limite è raggiunto da una porta razionale esattamente quando `D = δ²` con
`δ` razionale e `F + 2δ` è somma di due quadrati razionali
(`Universe.VisibilityOptimum.criterion`). La porta è
`(conj G + ω · cof G) / conj c`, con `ω · det G = δ` e `|c|² = F + 2δ`
(`Universe.VisibilityOptimum.attain`).
"""

from dataclasses import dataclass
from fractions import Fraction
from math import isqrt

from universe.local_recovery import Vector, gram, submasks
from universe.ring import ONE_G, ZERO_G, Gauss, g, norm_sq
from universe.visibility_bounds import Matrix


def _check(m: Matrix) -> None:
    if len(m) != 2 or any(len(row) != 2 for row in m):
        raise ValueError("serve una matrice due per due")
    for row in m:
        for z in row:
            if not isinstance(z, Gauss) or any(
                type(x) not in (int, Fraction) for x in (z.re, z.im)
            ):
                raise ValueError("ampiezza inesatta")


def frobenius(m: Matrix) -> Fraction:
    """F: somma dei moduli quadri delle quattro entrate."""
    _check(m)
    return sum((norm_sq(z) for row in m for z in row), Fraction())


def det(m: Matrix) -> Gauss:
    _check(m)
    return m[0][0] * m[1][1] - m[0][1] * m[1][0]


def det_norm(m: Matrix) -> Fraction:
    """D: modulo quadro del determinante."""
    return norm_sq(det(m))


def gain(w: Matrix, m: Matrix) -> Gauss:
    """g(W) = Σ Wᵢⱼ Gᵢⱼ, cioè Tr(W Gᵀ)."""
    _check(w)
    _check(m)
    return sum((w[i][j] * m[i][j] for i in range(2) for j in range(2)), ZERO_G)


def visibility_sq(w: Matrix, m: Matrix) -> Fraction:
    return norm_sq(gain(w, m))


def is_unitary(w: Matrix) -> bool:
    """Colonne ortonormali, come `Universe.VisibilityOptimum.Columns`."""
    _check(w)
    (a, b), (c, d) = w
    return (
        norm_sq(a) + norm_sq(c) == 1
        and norm_sq(b) + norm_sq(d) == 1
        and (a.conj() * b + c.conj() * d).is_zero()
    )


def within_bound(w: Matrix, m: Matrix) -> bool:
    """Il limite senza radici: V² ≤ F oppure (V² − F)² ≤ 4D."""
    v, f = visibility_sq(w, m), frobenius(m)
    return v <= f or (v - f) ** 2 <= 4 * det_norm(m)


def rational_sqrt(q: Fraction) -> Fraction | None:
    """La radice razionale non negativa di q, se esiste."""
    if type(q) not in (int, Fraction):
        raise TypeError("expected an exact rational")
    q = Fraction(q)
    if q < 0:
        return None
    n, d = isqrt(q.numerator), isqrt(q.denominator)
    if n * n != q.numerator or d * d != q.denominator:
        return None
    return Fraction(n, d)


def two_squares(q: Fraction) -> Gauss | None:
    """Un c di ℚ(i) con |c|² = q, se esiste.

    q = n/d è somma di due quadrati razionali esattamente quando l'intero
    n·d è somma di due quadrati interi. La ricerca è esaustiva, con costo √(n·d).
    """
    if type(q) not in (int, Fraction):
        raise TypeError("expected an exact rational")
    q = Fraction(q)
    if q < 0:
        return None
    target = q.numerator * q.denominator
    for x in range(isqrt(target), -1, -1):
        rest = target - x * x
        y = isqrt(rest)
        if y > x:
            break
        if y * y == rest:
            return g(Fraction(x, q.denominator), Fraction(y, q.denominator))
    return None


def _inv(z: Gauss) -> Gauss:
    n = Fraction(norm_sq(z))
    if n == 0:
        raise ZeroDivisionError("inverso di zero")
    return g(z.re / n, -z.im / n)


def cofactor(m: Matrix) -> Matrix:
    _check(m)
    return ((m[1][1], -m[1][0]), (-m[0][1], m[0][0]))


def gate(m: Matrix, omega: Gauss, c: Gauss) -> Matrix:
    """(conj G + ω · cof G) / conj c, come `Universe.VisibilityOptimum.gate`."""
    for z in (omega, c):
        if not isinstance(z, Gauss) or any(
            type(x) not in (int, Fraction) for x in (z.re, z.im)
        ):
            raise ValueError("ampiezza inesatta")
    cof = cofactor(m)
    k = _inv(c.conj())
    return tuple(
        tuple(k * (m[i][j].conj() + omega * cof[i][j]) for j in range(2))
        for i in range(2)
    )


@dataclass(frozen=True)
class Optimum:
    """Il limite F + 2δ, l'ampiezza c con |c|² = F + 2δ e la porta che lo raggiunge."""

    delta: Fraction
    value: Fraction
    amplitude: Gauss
    gate: Matrix


def optimum(m: Matrix) -> Optimum | None:
    """La porta ottima se il criterio aritmetico vale, altrimenti `None`.

    `None` dice solo che il limite F + 2√D non è raggiunto su ℚ(i).
    """
    f, d = frobenius(m), det_norm(m)
    delta = rational_sqrt(d)
    if delta is None:
        return None
    value = f + 2 * delta
    c = two_squares(value)
    if c is None:
        return None
    if c.is_zero():
        # F = 0: la matrice è nulla e ogni porta vale zero.
        return Optimum(delta, value, c, ((ONE_G, ZERO_G), (ZERO_G, ONE_G)))
    omega = ONE_G if delta == 0 else g(delta) * _inv(det(m))
    w = gate(m, omega, c)
    if not is_unitary(w) or gain(w, m) != c:
        raise ArithmeticError("porta ottima incoerente")
    return Optimum(delta, value, c, w)


def attained(m: Matrix) -> bool:
    """Il criterio: D quadrato razionale e F + 2δ somma di due quadrati."""
    return optimum(m) is not None


def cross(u: Vector, v: Vector, access: int) -> Matrix:
    """Matrice incrociata di due rami quando l'accesso ha due parole."""
    words = sorted(submasks(access))
    if len(words) != 2:
        raise ValueError("servono esattamente due parole accessibili")
    table = gram(u, v, access)
    return tuple(tuple(table[i, j] for j in words) for i in words)
