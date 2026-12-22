"""Guadagno ignoto e strategie adattive: `Universe.AdaptiveGain` per enumerazione."""

from fractions import Fraction as F
from itertools import product

import pytest

from universe.adaptive_gain import (
    adaptive_weight,
    is_rational_square,
    necessary_ceiling,
    prefers,
    rule_bound,
    rule_error,
    scaled_direction_formula,
    scaled_direction_risk,
    two_stage,
)
from universe.ring import g, norm_sq
from universe.unknown_gain import amplitude, joint_law

X, Y = g(1), g(0, 1)
SLANT = g(F(3, 5), F(4, 5))
TILT = g(F(5, 13), F(-12, 13))
COHERENCES = (
    g(0),
    g(F(3, 5)),
    g(F(1, 5)),
    g(F(9, 25), F(12, 25)),
    g(F(-1, 2), F(1, 3)),
    g(0, F(4, 5)),
    g(F(1, 10), F(-1, 10)),
)
PHASES = (g(1), g(-1), g(0, 1), SLANT, TILT)


def _strategies():
    return {
        "x": lambda word: X,
        "y": lambda word: Y,
        "alternate": lambda word: X if len(word) % 2 == 0 else Y,
        "follow": lambda word: SLANT if word and word[-1] else X,
        "two-stage": two_stage(1, X, lambda first: Y if first[0] else TILT),
        "two-stage-2": two_stage(
            2, Y, lambda first: SLANT if first == (True, True) else X
        ),
    }


def test_two_stage_is_an_adaptive_policy():
    policy = two_stage(2, X, lambda first: Y if first[0] else SLANT)
    assert policy(()) == X and policy((True,)) == X
    assert policy((True, False)) == Y and policy((False, True, True)) == SLANT
    with pytest.raises(ValueError):
        two_stage(-1, X, lambda first: Y)


def test_adaptive_necessary_bound_with_unequal_moduli():
    # adaptive_amplitude_samples, two_stage_samples.
    for name, choose in _strategies().items():
        for a, b in product(COHERENCES, repeat=2):
            bound = max(norm_sq(a), norm_sq(b), F(1, 2))
            for n in range(4):
                w = adaptive_weight(choose, a, b, n)
                assert 0 <= w <= 1, name
                assert (1 - w) ** 2 <= necessary_ceiling(a, b, bound, n), (name, a, b)


def test_the_factor_one_minus_t_cannot_be_dropped():
    # Universe.UnknownGain.modulus_counterexample: la costante 4 è falsa a
    # moduli diversi, e a T = 1 il limite non dice nulla.
    a, b = g(1), g(F(3, 5))
    w = adaptive_weight(lambda word: X, a, b, 2)
    assert w == F(16, 25)
    assert 4 * (1 - w) ** 2 > 2 * norm_sq(a - b)
    with pytest.raises(ValueError):
        necessary_ceiling(a, b, F(1), 2)
    with pytest.raises(ValueError):
        necessary_ceiling(g(F(4, 5)), b, F(1, 2), 2)
    # Vicino a uno stato puro il rapporto (1 − W)² / (n |a − b|²) cresce con n.
    near = g(F(9, 10))
    ratios = [
        (1 - adaptive_weight(lambda word: X, a, near, n)) ** 2 / (n * F(1, 100))
        for n in (1, 2, 4, 6)
    ]
    assert ratios == sorted(ratios) and ratios[-1] > ratios[0]


def test_zero_gain_is_blind_for_every_strategy():
    # zero_gain_blind.
    for choose in _strategies().values():
        for n in range(5):
            assert adaptive_weight(choose, g(0), g(0), n) == 1


def test_testing_against_zero_gain():
    # zero_gain_test: 2 (1 − T) (1 − W)² ≤ n |a|².
    for choose in _strategies().values():
        for a in COHERENCES:
            bound = max(norm_sq(a), F(1, 4))
            for n in range(4):
                w = adaptive_weight(choose, a, g(0), n)
                assert 2 * (1 - bound) * (1 - w) ** 2 <= n * norm_sq(a)


def test_no_number_of_copies_works_for_every_gain():
    # gain_floor, no_uniform_samples: n |g|² ≤ 1/4 forza W ≥ 1/2.
    for n in range(1, 5):
        gain = F(1, 2 * (n + 1))
        assert n * gain * gain <= F(1, 4)
        for choose in _strategies().values():
            for z, w in product(PHASES, repeat=2):
                weight = adaptive_weight(choose, g(gain) * z, g(gain) * w, n)
                assert weight >= F(1, 2)
    # Con un guadagno maggiore le stesse prove bastano a fare meglio.
    assert adaptive_weight(lambda word: X, g(1), g(-1), 3) < F(1, 2)


def test_gain_free_rule_and_its_sample_bound():
    # gain_free_rule, gain_free_rule_other, gain_free_samples.
    for r in (F(1, 5), F(3, 5), F(4, 5), F(1)):
        for z, w in product(PHASES, repeat=2):
            if z == w:
                continue
            for n in (1, 2, 3):
                miss = rule_error(r, z, w, n)
                assert n * r * r * norm_sq(z - w) * miss <= 4 * (2 - r * r)
                assert miss <= rule_bound(r, z, w, n)
                # Limite inferiore al guadagno: r0 ≤ r.
                r0 = r / 2
                assert n * r0 * r0 * norm_sq(z - w) * miss <= 8
                # L'altra ipotesi, con un guadagno diverso.
                other = F(3, 5)
                wrong = sum(
                    p
                    for (x, y), p in joint_law(g(other) * w, n).items()
                    if prefers(z, w, x, y)
                )
                assert n * other**2 * norm_sq(z - w) * wrong <= 4 * (2 - other**2)


def test_the_rule_separates_distant_phases_with_enough_copies():
    errors = [rule_error(F(4, 5), g(1), g(-1), n) for n in (1, 2, 4, 6)]
    assert errors == sorted(errors, reverse=True)
    assert errors[-1] < F(1, 20)


def test_the_rule_at_zero_gain_and_with_a_gain_of_unknown_sign():
    # A guadagno zero la legge non dipende dalla fase: i due errori sommano a 1.
    for n in (1, 2, 3):
        for z, w in ((g(1), g(-1)), (SLANT, TILT)):
            miss = rule_error(F(0), z, w, n)
            hit = sum(
                p for (x, y), p in joint_law(g(0), n).items() if prefers(z, w, x, y)
            )
            assert miss + hit == 1
    # Serve un guadagno reale positivo: con −3/5 la regola sceglie quasi
    # sempre la fase sbagliata (Universe.UnknownGain.gauge_witness).
    table = joint_law(g(F(-3, 5)) * g(1), 4)
    wrong = sum(p for (x, y), p in table.items() if not prefers(g(1), g(-1), x, y))
    assert wrong > F(1, 2)
    with pytest.raises(ValueError):
        rule_error(F(-3, 5), g(1), g(-1), 2)
    with pytest.raises(ValueError):
        rule_error(F(3, 5), g(2), g(-1), 2)
    with pytest.raises(ValueError):
        rule_bound(F(0), g(1), g(-1), 2)


def test_scaled_direction_risk_matches_enumeration():
    # scaled_direction_risk, direction_point.
    for a, z in product(COHERENCES, PHASES):
        for r in (F(0), F(1, 2), F(7, 10), F(5, 7), F(1), F(-1, 3)):
            assert scaled_direction_risk(a, z, r) == scaled_direction_formula(a, z, r)
    assert scaled_direction_risk(g(F(3, 5)), g(1), F(7, 10)) == F(57, 50)
    assert (
        scaled_direction_formula(g(F(3, 5)), g(1), F(5, 7))
        == 2 * F(25, 49) - F(6, 7) + 1
    )


def test_the_direction_is_irrational_with_one_copy_per_axis():
    # direction_irrational, no_rational_normalizer, direction_risk_irrational.
    for x, y in product(((False,), (True,)), repeat=2):
        assert norm_sq(amplitude(x, y)) == 2
        assert not is_rational_square(norm_sq(amplitude(x, y)))
    for visibility in (F(3, 5), F(1), F(1, 7), F(-4, 5), F(12, 13)):
        assert not is_rational_square(2 * visibility * visibility)
    assert is_rational_square(F(0)) and is_rational_square(F(9, 25))
    assert not is_rational_square(F(-1)) and not is_rational_square(F(1, 2))
    # Con due prove alcuni esiti hanno direzione razionale e uno ha stima zero.
    moduli = {norm_sq(amplitude(x, y)) for (x, y) in joint_law(g(F(3, 5)), 2)}
    assert moduli == {F(0), F(1), F(2)}


def test_inputs_are_validated():
    with pytest.raises(ValueError):
        adaptive_weight(lambda word: X, g(2), g(0), 1)
    with pytest.raises(ValueError):
        adaptive_weight(lambda word: g(2), g(F(1, 2)), g(0), 1)
    with pytest.raises(ValueError):
        adaptive_weight(lambda word: X, g(F(1, 2)), g(0), -1)
    with pytest.raises(TypeError):
        adaptive_weight(lambda word: X, 0.5, g(0), 1)
    with pytest.raises(TypeError):
        adaptive_weight(lambda word: 1, g(F(1, 2)), g(0), 1)
    with pytest.raises(TypeError):
        adaptive_weight(lambda word: X, type(g(1))(0.5, 0), g(0), 1)
