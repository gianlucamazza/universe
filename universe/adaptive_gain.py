"""Guadagno ignoto: strategie adattive, guadagno nullo, moduli diversi.

I teoremi sono in `Universe.AdaptiveGain`. Qui le leggi sono enumerate: una
strategia adattiva sceglie la direzione di ogni prova dagli esiti precedenti.
"""

from collections.abc import Callable
from fractions import Fraction
from math import isqrt

from universe.ring import Gauss, g, norm_sq
from universe.sampling import Word, adaptive_law, error_weight
from universe.unknown_gain import amplitude, joint_law

Policy = Callable[[Word], Gauss]


def _coherence(a: object) -> Gauss:
    if not isinstance(a, Gauss) or any(
        type(x) not in (int, Fraction) for x in (a.re, a.im)
    ):
        raise TypeError("serve un razionale di Gauss esatto")
    if norm_sq(a) > 1:
        raise ValueError("serve una coerenza di modulo al più uno")
    return a


def _direction(c: object) -> Gauss:
    if not isinstance(c, Gauss) or any(
        type(x) not in (int, Fraction) for x in (c.re, c.im)
    ):
        raise TypeError("serve un razionale di Gauss esatto")
    if norm_sq(c) != 1:
        raise ValueError("serve una direzione unitaria")
    return c


def two_stage(m: int, first: Gauss, second: Callable[[Word], Gauss]) -> Policy:
    """`Universe.AdaptiveGain.twoStage`: m prove lungo first, poi second(esiti)."""
    if m < 0:
        raise ValueError("numero di prove negativo")
    return lambda word: first if len(word) < m else second(word[:m])


def adaptive_weight(choose: Policy, a: Gauss, b: Gauss, n: int) -> Fraction:
    """W minimo sulle regole di decisione, per una strategia adattiva comune."""
    if n < 0:
        raise ValueError("numero di prove negativo")
    x, y = _coherence(a), _coherence(b)
    p = adaptive_law(lambda word: (_direction(choose(word)).conj() * x).re, n)
    q = adaptive_law(lambda word: (_direction(choose(word)).conj() * y).re, n)
    return error_weight(p, q)


def necessary_ceiling(a: Gauss, b: Gauss, bound: Fraction, n: int) -> Fraction:
    """n |a − b|² / (2 (1 − T)): il massimo di (1 − W)² per ogni strategia.

    `Universe.AdaptiveGain.adaptive_amplitude_samples`, con T < 1 che maggiora
    le due visibilità quadratiche.
    """
    x, y = _coherence(a), _coherence(b)
    if type(bound) not in (int, Fraction) or not bound < 1:
        raise ValueError("serve T < 1 razionale")
    if norm_sq(x) > bound or norm_sq(y) > bound:
        raise ValueError("T deve maggiorare le due visibilità quadratiche")
    return n * norm_sq(x - y) / (2 * (1 - bound))


def prefers(z: Gauss, w: Gauss, x: Word, y: Word) -> bool:
    """`Universe.AdaptiveGain.prefers`: sceglie z se Re(conj(z − w) â) ≥ 0."""
    return ((z - w).conj() * amplitude(x, y)).re >= 0


def rule_error(r: Fraction, z: Gauss, w: Gauss, n: int) -> Fraction:
    """Probabilità che la regola senza guadagno sbagli quando la verità è r z."""
    if type(r) not in (int, Fraction) or not 0 <= r <= 1:
        raise ValueError("serve un guadagno reale in [0, 1]")
    _direction(z)
    _direction(w)
    return sum(
        (p for (x, y), p in joint_law(g(r) * z, n).items() if not prefers(z, w, x, y)),
        Fraction(),
    )


def rule_bound(r: Fraction, z: Gauss, w: Gauss, n: int) -> Fraction:
    """4 (2 − r²) / (n r² |z − w|²), `Universe.AdaptiveGain.gain_free_rule`."""
    if r <= 0 or z == w or n <= 0:
        raise ValueError("servono guadagno positivo, fasi distinte e n > 0")
    return 4 * (2 - r * r) / (n * r * r * norm_sq(z - w))


def scaled_direction_risk(a: Gauss, z: Gauss, r: Fraction) -> Fraction:
    """E|r â − z|² con una prova per asse, per enumerazione."""
    return sum(
        (
            p * norm_sq(g(r) * amplitude(x, y) - z)
            for (x, y), p in joint_law(_coherence(a), 1).items()
        ),
        Fraction(),
    )


def scaled_direction_formula(a: Gauss, z: Gauss, r: Fraction) -> Fraction:
    """`Universe.AdaptiveGain.scaled_direction_risk`."""
    return 2 * r * r - 2 * r * (a.re * z.re + a.im * z.im) + norm_sq(z)


def is_rational_square(q: Fraction) -> bool:
    """Vero se q è il quadrato di un razionale."""
    if q < 0:
        return False
    n, d = q.numerator, q.denominator
    return isqrt(n) ** 2 == n and isqrt(d) ** 2 == d
