"""Rischio della direzione con due prove per asse: `Universe.DirectionRisk`."""

from fractions import Fraction as F
from itertools import product

import pytest

from universe.adaptive_gain import is_rational_square
from universe.direction_risk import (
    base,
    diagonal,
    direction,
    formula,
    moduli,
    risk,
    signal,
    silent,
)
from universe.ring import g, norm_sq
from universe.unknown_gain import amplitude, joint_law

COHERENCES = (
    g(0),
    g(F(3, 5)),
    g(0, F(-4, 5)),
    g(F(3, 5), F(4, 5)),
    g(F(1, 2), F(-1, 3)),
    g(F(-9, 25), F(12, 25)),
    g(1),
)
PHASES = (g(1), g(0, 1), g(F(3, 5), F(4, 5)), g(F(-5, 13), F(12, 13)), g(-1))
SCALES = (F(0), F(1, 2), F(7, 10), F(5, 7), F(1), F(-2, 3))
WORDS = tuple(product((False, True), repeat=2))


def test_moduli_of_the_estimate():
    """`amplitude_two_moduli`, `three_copies_moduli`, e una prova per asse."""
    assert moduli(1) == {F(2)}
    assert moduli(2) == {F(0), F(1), F(2)}
    assert moduli(3) == {F(2, 9), F(10, 9), F(2)}
    counts = {m: 0 for m in moduli(2)}
    for x, y in product(WORDS, repeat=2):
        counts[norm_sq(amplitude(x, y))] += 1
    assert counts == {F(0): 4, F(1): 8, F(2): 4}


def test_direction_cases():
    d = g(F(3, 5), F(4, 5))
    for x, y in product(WORDS, repeat=2):
        estimate = amplitude(x, y)
        flat = (x[0] != x[1], y[0] != y[1])
        expected = d if all(flat) else estimate if any(flat) else g(F(5, 7)) * estimate
        assert direction(F(5, 7), d, x, y) == expected


def test_risk_formula():
    """`direction_risk_two`: R₀ + (2r² − 1) P − r S, su ogni punto."""
    for a, z, r in product(COHERENCES, PHASES, SCALES):
        for d in (g(1), g(0), z, g(F(3, 5), F(-4, 5))):
            assert risk(a, z, d, r) == formula(a, z, d, r)


def test_probabilities():
    for a in COHERENCES:
        table = joint_law(a, 2)
        assert diagonal(a) == sum(
            p for (x, y), p in table.items() if norm_sq(amplitude(x, y)) == 2
        )
        assert silent(a) == sum(
            p for (x, y), p in table.items() if amplitude(x, y).is_zero()
        )


def test_point():
    """`direction_two_point`."""
    for r in SCALES:
        expected = F(27, 25) + (2 * r * r - 1) * F(17, 50) - F(3, 5) * r
        assert risk(g(F(3, 5)), g(1), g(1), r) == expected
    assert base(g(F(3, 5)), g(1), g(1)) == F(27, 25)


def test_signal_is_positive_and_the_risk_irrational():
    """`signal_positive`, `direction_two_risk_irrational`: 2 (R₀ − R)² = S²
    non ha soluzioni razionali, perché S²/2 non è un quadrato."""
    for z in PHASES:
        for v in (F(1, 10), F(3, 5), F(1)):
            s = signal(g(v) * z, z)
            assert s > 0
            assert not is_rational_square(s * s / 2)


def test_signal_can_vanish_without_gain():
    """Con guadagno nullo S = 0 e il rischio a 2r² = 1 è razionale: R₀."""
    for z in PHASES:
        assert signal(g(0), z) == 0
        assert formula(g(0), z, g(1), F(5, 7)) - (2 * F(25, 49) - 1) * diagonal(
            g(0)
        ) == (base(g(0), z, g(1)))


def test_rational_scales_approach_the_direction():
    """Le scale 7/10 < 1/√2 < 5/7 racchiudono il rischio della direzione
    R₀ − S/√2 fra due razionali."""
    a, z, d = g(F(3, 5)), g(1), g(1)
    low, high = F(7, 10), F(5, 7)
    assert 2 * low * low < 1 < 2 * high * high
    r0, s = base(a, z, d), signal(a, z)
    assert r0 - high * s < r0 - low * s
    for r in (low, high):
        assert abs(risk(a, z, d, r) - (r0 - r * s)) == abs(2 * r * r - 1) * diagonal(a)


def test_inputs_are_checked():
    with pytest.raises(ValueError):
        risk(g(2), g(1), g(1), F(1, 2))
    with pytest.raises(TypeError):
        risk(g(F(1, 2)), g(1), g(1), 0.7)
    with pytest.raises(TypeError):
        risk(g(F(1, 2)), 1, g(1), F(1, 2))
    with pytest.raises(ValueError):
        direction(F(1, 2), g(1), (True,), (True,))
