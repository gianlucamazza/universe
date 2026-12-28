"""Guadagno ignoto: uno schema a due stadi, in aritmetica esatta.

Il guadagno è reale, a = V z con |z| = 1. Il primo stadio usa n prove per
asse e ne ricava una stima razionale ĝ del guadagno, mai nulla. Il secondo
usa m prove fresche per asse e restituisce ẑ = â₂ / ĝ. I teoremi sono in
`Universe.TwoStageGain`.

Le formule chiuse sono confrontate con l'enumerazione esatta delle leggi
dei due stadi, che non usa la formula.
"""

from collections.abc import Callable
from fractions import Fraction

from universe.ring import Gauss, g, norm_sq
from universe.sampling import Word
from universe.unknown_gain import amplitude, joint_law

Rule = Callable[[Word, Word], Fraction]


def _exact(value: object, name: str) -> Fraction:
    if type(value) not in (int, Fraction):
        raise TypeError(f"{name}: serve un razionale esatto")
    assert isinstance(value, (int, Fraction))
    return Fraction(value)


def coherence(v: int | Fraction, z: Gauss) -> Gauss:
    """a = V z, con |z| = 1 e V² ≤ 1: `Universe.TwoStageGain.coherence`."""
    v = _exact(v, "guadagno")
    if not isinstance(z, Gauss) or norm_sq(z) != 1:
        raise ValueError("serve una fase unitaria")
    if v * v > 1:
        raise ValueError("serve un guadagno di modulo al più uno")
    return g(v) * z


def _gain(value: object) -> Fraction:
    gain = _exact(value, "stima del guadagno")
    if gain == 0:
        raise ValueError("la stima del guadagno non può essere nulla")
    return gain


def _trials(m: object) -> int:
    if type(m) is not int or m <= 0:
        raise ValueError("serve almeno una prova per asse")
    return m


def second_risk(v: int | Fraction, gain: int | Fraction, m: int) -> Fraction:
    """E|â₂/g − z|² = ((2 − V²)/m + (V − g)²)/g²:
    `Universe.TwoStageGain.second_risk`."""
    v, gain, m = _exact(v, "guadagno"), _gain(gain), _trials(m)
    return ((2 - v * v) / m + (v - gain) ** 2) / (gain * gain)


def enumerated_second(
    v: int | Fraction, z: Gauss, gain: int | Fraction, m: int
) -> Fraction:
    """Lo stesso rischio, sommato sulla legge del secondo stadio."""
    gain, target = _gain(gain), coherence(v, z)
    return sum(
        (
            p * norm_sq(amplitude(x, y) * g(1 / gain) - z)
            for (x, y), p in joint_law(target, _trials(m)).items()
        ),
        Fraction(),
    )


def risk(v: int | Fraction, z: Gauss, rule: Rule, n: int, m: int) -> Fraction:
    """Il rischio dello schema, dalla formula
    `Universe.TwoStageGain.two_stage_risk`: la media sul primo stadio del
    rischio del secondo."""
    v = _exact(v, "guadagno")
    return sum(
        (
            p * second_risk(v, _gain(rule(x, y)), m)
            for (x, y), p in joint_law(coherence(v, z), _trials(n)).items()
        ),
        Fraction(),
    )


def enumerated_risk(
    v: int | Fraction, z: Gauss, rule: Rule, n: int, m: int
) -> Fraction:
    """Il rischio dello schema per enumerazione dei due stadi, senza formula."""
    target = coherence(v, z)
    second = joint_law(target, _trials(m))
    total = Fraction()
    for (x, y), p in joint_law(target, _trials(n)).items():
        inverse = g(1 / _gain(rule(x, y)))
        for (s, t), q in second.items():
            total += p * q * norm_sq(amplitude(s, t) * inverse - z)
    return total


def gain_error(v: int | Fraction, z: Gauss, rule: Rule, n: int) -> Fraction:
    """E₁(V − ĝ)², `Universe.TwoStageGain.gainError`."""
    v = _exact(v, "guadagno")
    return sum(
        (
            p * (v - _gain(rule(x, y))) ** 2
            for (x, y), p in joint_law(coherence(v, z), _trials(n)).items()
        ),
        Fraction(),
    )


def tail(
    v: int | Fraction, z: Gauss, rule: Rule, n: int, m: int, delta2: int | Fraction
) -> Fraction:
    """P(|ẑ − z|² ≥ δ²), per enumerazione: `Universe.TwoStageGain.tail`."""
    target, delta2 = coherence(v, z), _exact(delta2, "soglia")
    second = joint_law(target, _trials(m))
    total = Fraction()
    for (x, y), p in joint_law(target, _trials(n)).items():
        inverse = g(1 / _gain(rule(x, y)))
        for (s, t), q in second.items():
            if norm_sq(amplitude(s, t) * inverse - z) >= delta2:
                total += p * q
    return total


def largest(floor: int | Fraction) -> Rule:
    """La regola razionale grossolana `Universe.TwoStageGain.largest`: il
    massimo fra la soglia e i moduli delle due componenti della stima."""
    floor = _exact(floor, "soglia")
    if floor <= 0:
        raise ValueError("serve una soglia positiva")

    def rule(x: Word, y: Word) -> Fraction:
        a = amplitude(x, y)
        return max(floor, abs(a.re), abs(a.im))

    return rule


def constant(gain: int | Fraction) -> Rule:
    """La regola costante: `Universe.TwoStageGain.fixed_gain_risk`."""
    gain = _gain(gain)
    return lambda _x, _y: gain
