"""Il rischio esatto della direzione con due prove per asse.

Con due prove per asse la stima â ha componenti in {−1, 0, 1}. Lo
stimatore della direzione vale â dove |â| = 1, r â sulle diagonali e d
dove â = 0. La direzione vera chiede 2r² = 1, che non è razionale: il
rischio è R₀ − S/√2. I teoremi sono in `Universe.DirectionRisk`; qui il
rischio è calcolato per enumerazione.
"""

from fractions import Fraction

from universe.ring import Gauss, g, norm_sq
from universe.sampling import Word
from universe.unknown_gain import amplitude, joint_law


def _gauss(z: object, name: str) -> Gauss:
    if not isinstance(z, Gauss) or any(
        type(x) not in (int, Fraction) for x in (z.re, z.im)
    ):
        raise TypeError(f"{name}: serve un razionale di Gauss esatto")
    return z


def _coherence(a: object) -> Gauss:
    z = _gauss(a, "coerenza")
    if norm_sq(z) > 1:
        raise ValueError("serve una coerenza di modulo al più 1")
    return z


def _scale(r: object) -> Fraction:
    if type(r) not in (int, Fraction):
        raise TypeError("scala: serve un razionale esatto")
    assert isinstance(r, (int, Fraction))
    return Fraction(r)


def direction(r: Fraction, d: Gauss, x: Word, y: Word) -> Gauss:
    """`Universe.DirectionRisk.direction`, letto dal modulo della stima."""
    if len(x) != 2 or len(y) != 2:
        raise ValueError("servono due prove per asse")
    estimate = amplitude(x, y)
    modulus = norm_sq(estimate)
    if modulus == 0:
        return d
    if modulus == 1:
        return estimate
    return g(r) * estimate


def risk(a: Gauss, z: Gauss, d: Gauss, r: int | Fraction) -> Fraction:
    """E |direction − z|², per enumerazione delle sedici coppie di esiti."""
    scale = _scale(r)
    target, fallback = _gauss(z, "fase"), _gauss(d, "convenzione")
    return sum(
        (
            p * norm_sq(direction(scale, fallback, x, y) - target)
            for (x, y), p in joint_law(_coherence(a), 2).items()
        ),
        Fraction(),
    )


def diagonal(a: Gauss) -> Fraction:
    """`Universe.DirectionRisk.diagonal`."""
    return (1 + a.re * a.re) * (1 + a.im * a.im) / 4


def silent(a: Gauss) -> Fraction:
    """`Universe.DirectionRisk.silent`."""
    return (1 - a.re * a.re) * (1 - a.im * a.im) / 4


def signal(a: Gauss, z: Gauss) -> Fraction:
    """`Universe.DirectionRisk.signal`."""
    return z.re * a.re * (1 + a.im * a.im) + z.im * a.im * (1 + a.re * a.re)


def base(a: Gauss, z: Gauss, d: Gauss) -> Fraction:
    """`Universe.DirectionRisk.base`."""
    n = norm_sq(z)
    return (
        silent(a) * norm_sq(d - z)
        + (1 - a.im * a.im) / 2 * ((1 + a.re * a.re) / 2 * (1 + n) - 2 * z.re * a.re)
        + (1 - a.re * a.re) / 2 * ((1 + a.im * a.im) / 2 * (1 + n) - 2 * z.im * a.im)
        + diagonal(a) * (1 + n)
    )


def formula(a: Gauss, z: Gauss, d: Gauss, r: int | Fraction) -> Fraction:
    """`Universe.DirectionRisk.direction_risk_two`."""
    scale = _scale(r)
    return base(a, z, d) + (2 * scale * scale - 1) * diagonal(a) - scale * signal(a, z)


def moduli(n: int) -> set[Fraction]:
    """I moduli quadri della stima con n prove per asse."""
    return {norm_sq(amplitude(x, y)) for x, y in joint_law(g(0), n)}
