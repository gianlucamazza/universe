"""Schema a due stadi: `Universe.TwoStageGain` contro l'enumerazione."""

from fractions import Fraction as F

import pytest

from universe.phase_estimator import estimate as calibrated_estimate
from universe.phase_estimator import risk as calibrated_phase_risk
from universe.ring import g, norm_sq
from universe.two_stage_gain import (
    coherence,
    constant,
    enumerated_risk,
    enumerated_second,
    gain_error,
    largest,
    risk,
    second_risk,
    tail,
)
from universe.unknown_gain import amplitude, joint_law

PHASES = [g(1), g(0, 1), g(F(3, 5), F(4, 5)), g(F(-5, 13), F(12, 13))]
GAINS = [F(0), F(1, 4), F(3, 5), F(1)]


@pytest.mark.parametrize("m", [1, 2, 3])
def test_second_stage_risk_matches_enumeration(m):
    """`second_risk`, `shifted_risk`: scostamento e varianza."""
    for v in GAINS:
        for z in PHASES:
            for gain in (F(1, 4), F(3, 5), F(1), F(-1, 2), F(2)):
                assert enumerated_second(v, z, gain, m) == second_risk(v, gain, m)


@pytest.mark.parametrize("n,m", [(1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 2)])
def test_two_stage_risk_matches_enumeration(n, m):
    """`two_stage_risk`: la formula contro la doppia enumerazione."""
    rules = [largest(F(1, 2)), largest(F(1, 10)), constant(F(3, 5))]
    rules.append(lambda x, y: F(1, 3) + abs(amplitude(x, y).re))  # dipende dagli esiti
    rules.append(lambda x, y: F(-1, 2) - abs(amplitude(x, y).im))  # stime negative
    for v in GAINS:
        for z in PHASES[:3]:
            for rule in rules:
                assert enumerated_risk(v, z, rule, n, m) == risk(v, z, rule, n, m)


def test_calibrated_gain_is_the_known_gain_risk():
    """`calibrated_risk`: a g = V è il rischio a guadagno noto. L'oracolo è
    lo stimatore calibrato di `universe.phase_estimator`, sommato sulla legge
    degli esiti: né la formula a due stadi né quella a guadagno noto."""
    for v in (F(1, 4), F(3, 5), F(1)):
        for m in (1, 2, 5):
            # La legge del secondo stadio, parola per parola, per ogni fase.
            for z in PHASES:
                assert enumerated_second(v, z, v, m) == (2 - v * v) / (m * v * v)
            assert second_risk(v, v, m) == calibrated_phase_risk(g(v), g(1), m)
        for z in PHASES:
            for m in (1, 2, 4):
                known = sum(
                    (
                        p * norm_sq(calibrated_estimate(g(v), x, y) - z)
                        for (x, y), p in joint_law(g(v) * z, m).items()
                    ),
                    F(0),
                )
                assert second_risk(v, v, m) == known
                assert calibrated_phase_risk(g(v), z, m) == known


def test_wrong_gain_leaves_a_floor():
    """`wrong_gain_floor`, `wrong_gain_point`, `fixed_gain_risk`."""
    # Il rischio enumerato sulla legge del secondo stadio, non la formula.
    for m in (1, 2, 3, 5):
        for z in PHASES:
            enumerated = enumerated_second(F(3, 5), z, 1, m)
            assert m * enumerated == F(41, 25) + m * F(4, 25)
            assert enumerated > F(4, 25)
    # Oltre la portata dell'enumerazione resta il valore della formula.
    for m in (10, 1000):
        assert m * second_risk(F(3, 5), 1, m) == F(41, 25) + m * F(4, 25)
    for v in GAINS:
        for gain in (F(1, 3), F(1), F(-1, 2)):
            for m in (1, 3):
                for z in PHASES[:3]:
                    enumerated = enumerated_second(v, z, gain, m)
                    assert (v - gain) ** 2 <= gain * gain * enumerated
                    # `fixed_gain_risk`: la doppia enumerazione con la regola
                    # costante contro la formula del secondo stadio.
                    total = enumerated_risk(v, z, constant(gain), 2, m)
                    assert total == second_risk(v, gain, m)


def test_zero_gain_learns_nothing():
    """`zero_gain_floor`: con V = 0 il rischio è almeno 1, per ogni fase."""
    rules = [largest(F(1, 2)), largest(F(1, 100)), constant(F(5)), constant(F(-1, 7))]
    for z in PHASES:
        for rule in rules:
            for n, m in ((1, 1), (2, 2), (3, 1)):
                # La doppia enumerazione, senza la formula.
                assert enumerated_risk(0, z, rule, n, m) >= 1
                assert enumerated_risk(0, z, rule, n, m) == risk(0, z, rule, n, m)
    # La legge non dipende dalla fase: lo stesso rischio per ogni z.
    assert len({enumerated_risk(0, z, largest(F(1, 2)), 2, 2) for z in PHASES}) == 1


def test_bound_with_a_floor_on_the_gain_estimate():
    """`two_stage_bound`, `two_stage_tail`, `tail_risk`, `largest_floor`."""
    for r0 in (F(1, 4), F(1, 2), F(9, 10)):
        rule = largest(r0)
        for v in GAINS:
            for z in PHASES[:3]:
                for n, m in ((1, 1), (2, 2), (2, 3)):
                    # Il lato sinistro di Lean è l'enumerazione, non la formula.
                    total = enumerated_risk(v, z, rule, n, m)
                    limit = (2 - v * v) + m * gain_error(v, z, rule, n)
                    assert r0 * r0 * m * total <= limit
                    for delta2 in (F(1, 4), F(1), F(4)):
                        p = tail(v, z, rule, n, m, delta2)
                        assert 0 <= p <= 1
                        assert delta2 * p <= total
                        assert r0 * r0 * m * delta2 * p <= limit


def test_largest_point():
    """`largest_point`: a = 3/5, soglia 1/2, due prove nel primo stadio."""
    rule = largest(F(1, 2))
    for m in (1, 2, 3):
        point = F(1517, 625) + m * F(88, 625)
        assert m * enumerated_risk(F(3, 5), g(1), rule, 2, m) == point
        assert m * risk(F(3, 5), g(1), rule, 2, m) == point
    assert gain_error(F(3, 5), g(1), rule, 2) == F(17, 125)


def test_largest_rule_is_not_consistent():
    """L'ostruzione: la regola razionale non stima V. Con la fase lontana
    dagli assi il massimo delle componenti sta sotto V e l'errore resta."""
    rule = largest(F(1, 100))
    z = g(F(3, 5), F(4, 5))
    # Con una prova per asse la stima vale sempre 1: per V = 1 è esatta.
    assert gain_error(F(1), z, rule, 1) == 0
    errors = [gain_error(F(1), z, rule, n) for n in (2, 3, 4)]
    assert all(e > F(1, 100) for e in errors)
    # Il limite per n grande è (1 − 4/5)² = 1/25, non zero.
    assert errors[2] > F(1, 25)


def test_malformed_inputs_are_rejected():
    with pytest.raises(ValueError):
        second_risk(F(3, 5), 0, 1)  # stima nulla
    with pytest.raises(ValueError):
        second_risk(F(3, 5), 1, 0)  # nessuna prova
    with pytest.raises(TypeError):
        second_risk(0.6, 1, 1)
    with pytest.raises(TypeError):
        second_risk(F(3, 5), 1.0, 1)
    with pytest.raises(ValueError):
        second_risk(F(3, 5), 1, True)
    with pytest.raises(ValueError):
        coherence(F(3, 5), g(1, 1))  # fase non unitaria
    with pytest.raises(ValueError):
        coherence(F(3, 2), g(1))  # guadagno oltre uno
    with pytest.raises(ValueError):
        risk(F(3, 5), g(1), lambda x, y: F(0), 1, 1)  # regola nulla
    with pytest.raises(TypeError):
        risk(F(3, 5), g(1), lambda x, y: 0.5, 1, 1)
    with pytest.raises(ValueError):
        enumerated_risk(F(3, 5), g(1), constant(F(1)), 0, 1)
    with pytest.raises(ValueError):
        largest(F(0))
    with pytest.raises(ValueError):
        constant(0)
    with pytest.raises(TypeError):
        tail(F(3, 5), g(1), constant(F(1)), 1, 1, 0.5)
