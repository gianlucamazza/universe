from fractions import Fraction as F
from itertools import product

import pytest

from universe import phase_estimator
from universe.ring import g, norm_sq
from universe.sampling import law
from universe.unknown_gain import (
    amplitude,
    enumerated_risk,
    enumerated_second_moment,
    expected_amplitude,
    expected_visibility,
    hidden,
    joint_law,
    quadrature,
    risk,
    second_moment,
    visibility,
)
from universe.unknown_gain import decision_weight as weight

X, Y = g(1), g(0, 1)
COHERENCES = (
    g(0),
    g(F(3, 5)),
    g(F(9, 25), F(12, 25)),
    g(F(-1, 3), F(1, 2)),
    g(0, 1),
    g(F(3, 5), F(-4, 5)),
)


def test_quadrature_sees_only_the_product():
    from universe.sampling import mean

    gain, z, u = g(F(1, 3), F(1, 2)), g(F(3, 5), F(4, 5)), g(F(5, 13), F(12, 13))
    for c in (X, Y, g(F(4, 5), F(3, 5))):
        assert mean(c, gain, z) == quadrature(c, gain * z)
        assert mean(c, gain * u.conj(), u * z) == mean(c, gain, z)
    assert g(F(3, 5)) * g(1) == g(F(-3, 5)) * g(-1)


def test_one_direction_hides_phase_and_visibility():
    a, b = g(F(3, 5)) * g(1), g(1) * g(F(3, 5), F(4, 5))
    assert (norm_sq(a), norm_sq(b)) == (F(9, 25), 1)
    assert b == hidden(X, a, F(4, 5))
    for n in (1, 2, 3, 4):
        assert law([quadrature(X, a)] * n) == law([quadrature(X, b)] * n)
        assert weight(a, b, [X] * n) == 1
    assert weight(a, b, [Y]) < 1
    c, base = g(F(3, 5), F(4, 5)), g(F(1, 5), F(2, 5))
    for t in (F(-1, 2), F(1, 5), F(2, 5)):
        other = hidden(c, base, t)
        assert quadrature(c, other) == quadrature(c, base)
        shift = t * (t + 2 * (c.conj() * base).im)
        assert norm_sq(other) == norm_sq(base) + shift


def test_two_directions_determine_the_coherence():
    for a in COHERENCES:
        assert g(quadrature(X, a), quadrature(Y, a)) == a
    means = {(quadrature(X, a), quadrature(Y, a)) for a in COHERENCES}
    assert len(means) == len(COHERENCES)


@pytest.mark.parametrize("n", (1, 2, 3, 4))
def test_risk_and_second_moment_match_enumeration(n):
    for a in COHERENCES:
        assert sum(joint_law(a, n).values()) == 1
        assert expected_amplitude(a, n) == a
        assert enumerated_risk(a, n) == risk(a, n) == (2 - norm_sq(a)) / n
        assert enumerated_second_moment(a, n) == second_moment(a, n)
        if n >= 2:
            assert expected_visibility(a, n) == norm_sq(a)


def test_regression_points():
    assert risk(g(F(3, 5)), 1) == enumerated_risk(g(F(3, 5)), 1) == F(41, 25)
    assert risk(g(F(3, 5)), 2) == enumerated_risk(g(F(3, 5)), 2) == F(41, 50)
    a = g(F(3, 5)) * g(F(3, 5), F(4, 5))
    assert a == g(F(9, 25), F(12, 25))
    assert enumerated_risk(a, 1) == F(41, 25)
    assert enumerated_risk(a, 2) == F(41, 50)
    assert enumerated_second_moment(g(F(3, 5)), 2) == F(59, 50)
    assert expected_visibility(g(F(3, 5)), 2) == F(9, 25)


def test_one_copy_squared_amplitude_is_constant_not_the_full_law():
    for x, y in product(((False,), (True,)), repeat=2):
        assert norm_sq(amplitude(x, y)) == 2
    plus = ((True,), (True,))
    assert joint_law(g(F(3, 5)), 1)[plus] == F(2, 5)
    assert joint_law(g(1), 1)[plus] == F(1, 2)


def test_zero_amplitude_has_positive_probability():
    o = ((False, True), (True, False))
    assert amplitude(*o) == g()
    assert joint_law(g(F(3, 5)), 2)[o] == F(1, 25)
    assert visibility(*o) == -2


def test_phase_risk_is_the_amplitude_risk_over_the_gain():
    for gain in (g(F(3, 5)), g(F(1, 3), F(1, 3)), g(0, F(4, 5))):
        for z in (g(1), g(F(3, 5), F(4, 5))):
            for n in (1, 2, 3):
                phase = phase_estimator.risk(gain, z, n)
                assert norm_sq(gain) * phase == risk(gain * z, n)
                for (x, y), _ in joint_law(gain * z, n).items():
                    scaled = phase_estimator.estimate(gain, x, y) * gain
                    assert scaled == amplitude(x, y)


def test_direction_error():
    units = (g(1), g(0, 1), g(-1), g(F(3, 5), F(4, 5)), g(F(-5, 13), F(12, 13)))
    for u, z in product(units, repeat=2):
        for s, v in product((F(0), F(1, 3), F(1), F(3, 2)), repeat=2):
            assert v * v * norm_sq(u - z) <= 4 * norm_sq(g(s) * u - g(v) * z)
    assert norm_sq(g(1) - g(-1)) == 4 * norm_sq(g(0) * g(1) - g(1) * g(-1))


def test_constant_four_holds_for_equal_moduli():
    pairs = (
        (g(F(3, 5)), g(F(-3, 5))),
        (g(F(3, 5)), g(F(9, 25), F(12, 25))),
        (g(F(3, 5), F(4, 5)), g(1)),
    )
    directions = (X, Y, g(F(3, 5), F(4, 5)))
    for a, b in pairs:
        assert norm_sq(a) == norm_sq(b)
        for n in (1, 2, 3):
            for cs in product(directions, repeat=n):
                w = weight(a, b, cs)
                assert 4 * (1 - w) ** 2 <= n * norm_sq(a - b)


def test_constant_four_fails_when_the_modulus_changes():
    a, b = g(1), g(F(3, 5))
    w = weight(a, b, [X, X])
    assert w == F(16, 25)
    assert 4 * (1 - w) ** 2 > 2 * norm_sq(a - b)


def test_gain_free_bound_for_fixed_directions():
    directions = (X, Y, g(F(3, 5), F(4, 5)))
    for a, b in product(COHERENCES[:4], repeat=2):
        t = max(norm_sq(a), norm_sq(b))
        for n in (1, 2, 3):
            for cs in product(directions, repeat=n):
                w = weight(a, b, cs)
                assert 2 * (1 - t) * (1 - w) ** 2 <= n * norm_sq(a - b)


def test_reject_bad_input():
    with pytest.raises(ValueError):
        quadrature(g(2), g(1))
    with pytest.raises(ValueError):
        quadrature(g(1), g(1, 1))
    with pytest.raises(ValueError):
        joint_law(g(1), 0)
    with pytest.raises(ValueError):
        amplitude((), ())
    with pytest.raises(ValueError):
        amplitude((True,), (True, False))
    with pytest.raises(ValueError):
        risk(g(1), 0)
    with pytest.raises(ValueError):
        visibility((True,), (True,))
