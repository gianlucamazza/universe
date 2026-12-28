"""Testimoni di grandezza limitata, con due parole accessibili.

Per `G` due per due con entrate in `ℤ[i]/g` e numeratori limitati da `H`, e per
una precisione `N`, il certificato di `small_certificate` e la porta di
`small_gate` hanno numeri che sono rapporti di interi limitati da un monomio
esplicito: `137 g⁴ H⁴ N²` per il certificato
(`Universe.WitnessBound.small_certificate`) e `504 · 252³ · H¹⁴ N⁸` per la porta
(`Universe.WitnessBound.small_gate`). Le radici sono sostituite da radici
intere, non dal separatore di quadrati di `universe.visibility_rational_cut`.

Il certificato costa al più `F + 2σ + 2/N` con `σ² ≤ D`. La porta guadagna
almeno `r²` con `D < (ρ + 1/N)²` e `F + 2ρ < (r + 1/N)²`. I limiti valgono per
queste formule e non dicono nulla sulla grandezza minima di un testimone.
"""

from dataclasses import dataclass
from fractions import Fraction
from math import isqrt, lcm

from universe.certificate_cut import terms
from universe.ring import ONE_G, ZERO_G, Gauss, norm_sq
from universe.visibility_bounds import Matrix, Term
from universe.visibility_optimum import _check, det, det_norm

GATE_CONSTANT = 504 * 252**3


def _precision(n: int) -> int:
    if isinstance(n, bool) or not isinstance(n, int) or n <= 0:
        raise ValueError("expected a positive integer precision")
    return n


def height(x: Fraction) -> int:
    """Il più grande fra numeratore, in valore assoluto, e denominatore."""
    return max(abs(x.numerator), x.denominator)


def _exact(m: Matrix) -> Matrix:
    _check(m)
    return tuple(tuple(Gauss(Fraction(z.re), Fraction(z.im)) for z in row) for row in m)


def integer_form(m: Matrix) -> tuple[int, int]:
    """`(g, H)`: denominatore comune e limite dei numeratori, con `H ≥ 1`."""
    parts = [x for row in _exact(m) for z in row for x in (z.re, z.im)]
    g = lcm(*(x.denominator for x in parts))
    return g, max(1, *(abs(int(x * g)) for x in parts))


def certificate_bound(g: int, h: int, n: int) -> int:
    """`137 g⁴ H⁴ N²`, come `Universe.WitnessBound.certificateBound`."""
    return 137 * g**4 * h**4 * n**2


def gate_bound(h: int, n: int) -> int:
    """`504 · 252³ · H¹⁴ N⁸`, come `Universe.WitnessBound.gateBound_eq`."""
    return GATE_CONSTANT * h**14 * n**8


def small_certificate(m: Matrix, n: int) -> tuple[Fraction, tuple[Term, ...]]:
    """`(σ, termini)` con `σ² ≤ D` e costo al più `F + 2σ + 2/N`."""
    n = _precision(n)
    m = _exact(m)
    g, _ = integer_form(m)
    d = det_norm(m) * g**4
    root = isqrt(n * n * int(d))
    return Fraction(root, g * g * n), terms(m, Fraction(root + 1, g * g * n))


def point(
    a: Fraction, b: Fraction, c: Fraction, d: Fraction, r: Fraction
) -> tuple[Gauss, Gauss]:
    """Il punto stereografico di `Universe.WitnessBound.pointX` e `pointY`."""
    if a < 0:
        x, y = point(-a, -b, -c, -d, r)
        return -x, -y
    s = r + a
    if s == 0:
        return ONE_G, ZERO_G
    rest = b * b + c * c + d * d
    v = s * s + rest
    return Gauss((s * s - rest) / v, 2 * s * b / v), Gauss(2 * s * c / v, 2 * s * d / v)


@dataclass(frozen=True)
class SmallGate:
    """La porta con i due razionali `ρ` e `r` che ne misurano la precisione."""

    gate: Matrix
    rho: Fraction
    r: Fraction


def small_gate(m: Matrix, n: int) -> SmallGate:
    """Porta unitaria di guadagno almeno `r²`, con numeri limitati."""
    n = _precision(n)
    m = _exact(m)
    g, _ = integer_form(m)
    z = det(m)
    p, q = int(z.re * g * g), int(z.im * g * g)
    root = isqrt(n * n * (p * p + q * q))
    rho = Fraction(root, g * g * n)
    zero = Fraction(0)
    omega, _ = point(z.re, -z.im, zero, zero, rho)
    lead = root + abs(p) * n
    v = lead * lead + (q * n) ** 2 if lead else 1
    a = m[0][0].conj() + omega * m[1][1]
    b = m[1][0].conj() - omega * m[0][1]
    tau = (norm_sq(a) + norm_sq(b)) * (g * v) ** 2
    if tau.denominator != 1:
        raise ArithmeticError("phase denominator does not divide")
    r = Fraction(isqrt(n * n * int(tau)), g * v * n)
    x, y = point(a.re, a.im, b.re, b.im, r)
    return SmallGate(((x, -(omega * y.conj())), (y, omega * x.conj())), rho, r)


def certificate_height(ts: tuple[Term, ...]) -> int:
    """La più grande altezza fra pesi e coordinate di un certificato."""
    return max(
        max(
            height(t.d),
            *(height(x) for v in (t.x, t.y) for z in v for x in (z.re, z.im)),
        )
        for t in ts
    )


def gate_height(w: Matrix) -> int:
    """La più grande altezza fra le coordinate di una porta."""
    return max(height(x) for row in w for z in row for x in (z.re, z.im))
