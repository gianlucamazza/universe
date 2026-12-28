import random
from fractions import Fraction as F

import pytest

from universe import collective_copies as cc
from universe import collective_harmonic as ch
from universe import collective_measurements as cm
from universe import collective_tightness as ct
from universe.ring import Gauss, g, norm_sq

# Unequal moduli, a pure state against a mixed one, two pure states, the
# centre and identical states.
PAIRS = [
    (g(1), g(0)),
    (g(0), g(1)),
    (g(F(3, 5)), g(0)),
    (g(0), g(F(4, 5))),
    (g(0), g(0)),
    (g(F(3, 5)), g(F(3, 5))),
    (g(1), g(F(7, 8))),
    (g(1), g(0, 1)),
    (g(F(3, 5), F(4, 5)), g(F(-5, 13), F(12, 13))),
    (g(0, 1), g(F(1, 2), F(-1, 3))),
    (g(F(3, 4), F(1, 4)), g(F(-1, 5), F(2, 5))),
    (g(F(1, 4)), g(F(-3, 5), F(1, 5))),
    (g(F(1, 2), F(1, 2)), g(F(1, 2), F(-1, 2))),
]


def _random_gauss(rng: random.Random) -> Gauss:
    return g(F(rng.randint(-6, 6), rng.randint(1, 4)), F(rng.randint(-6, 6), 3))


def _random_effect(rng: random.Random, size: int) -> cm.Matrix:
    vectors = []
    while len(vectors) < rng.randint(1, 3):
        x = tuple(_random_gauss(rng) for _ in range(size))
        if any(not entry.is_zero() for entry in x):
            vectors.append(x)
    return cm.average(vectors, F(rng.randint(0, 8), 8))


def _valid(a: Gauss, b: Gauss) -> list[F]:
    grid = [F(k, 8) for k in range(33)] + [ct.best_multiplier(a, b, 4096)]
    return [lam for lam in grid if ct.slack(a, b, lam) >= 0]


def test_multiplier_is_valid_and_gives_the_closed_form():
    for a, b in PAIRS:
        lam = ch.harmonic_multiplier(a, b)
        assert lam >= 0 and ct.slack(a, b, lam) >= 0
        # The closed form against the certificate of `collective_tightness`.
        assert ch.harmonic_infidelity(a, b) == 1 - ct.certified_fidelity(a, b, lam)
        assert ch.harmonic_infidelity(a, b) == ch.harmonic_infidelity(b, a)
        assert 0 <= ch.harmonic_infidelity(a, b) <= 1


def test_comparison_with_the_other_bounds():
    for a, b in PAIRS:
        value = ch.harmonic_infidelity(a, b)
        # Never worse than lam = 1 with the purer state first.
        assert value <= ct.unequal_infidelity(a, b)
        assert ch.modulus_term(a, b) <= abs(norm_sq(a) - norm_sq(b))
        # Equal moduli: the equal-modulus theorem.
        if norm_sq(a) == norm_sq(b):
            assert ch.modulus_term(a, b) == 0
            assert value == cc.kappa(a, b)
        else:
            assert value > cc.kappa(a, b)
        # The true fidelity is below the upper cut, so 1 - F is above 1 - cut.
        _, upper = ct.fidelity_bracket(a, b, 4096)
        assert 1 - upper <= value
        # No valid multiplier does better than half the modulus term.
        floor = ch.certificate_floor(a, b)
        for lam in _valid(a, b):
            other = 1 - ct.certified_fidelity(a, b, lam)
            assert floor <= other
            assert value - cc.kappa(a, b) <= 2 * (other - cc.kappa(a, b))


def test_strict_improvement_on_the_check_point():
    a, b = g(F(3, 5)), g(0)
    assert ch.harmonic_multiplier(a, b) == F(50, 41)
    assert ch.modulus_term(a, b) == F(81, 1025)
    assert ch.harmonic_infidelity(a, b) == F(9, 82)
    # The exact value is 1/10 (lam = 5/4) and lam = 1 gives 9/50.
    assert 1 - ct.certified_fidelity(a, b, F(5, 4)) == F(1, 10)
    assert ct.unequal_infidelity(a, b) == F(9, 50)
    assert F(1, 10) < F(9, 82) < F(9, 50)
    # A pure state against the centre: the harmonic multiplier is exact.
    assert ch.harmonic_infidelity(g(1), g(0)) == F(1, 2)
    assert ct.fidelity_bracket(g(1), g(0), 64) == (F(1, 2), F(1, 2))
    # Two pure states: the multiplier and the modulus term are zero.
    assert ch.harmonic_multiplier(g(1), g(0, 1)) == 0
    assert ch.modulus_term(g(1), g(0, 1)) == 0
    assert ch.harmonic_infidelity(g(1), g(0, 1)) == F(1, 2)


def test_bound_on_joint_effects():
    rng = random.Random(7)
    for a, b in PAIRS:
        for n in range(4):
            rho, sigma = cc.copies(a, n), cc.copies(b, n)
            bound = ch.harmonic_bound(a, b, n)
            assert bound <= ch.harmonic_linear(a, b, n)
            assert bound <= ct.unequal_bound(a, b, n)
            for _ in range(4):
                effect = _random_effect(rng, 2**n)
                gap = 1 - cm.error_weight(rho, sigma, effect)
                assert gap * gap <= bound
    assert ch.harmonic_bound(g(F(3, 5)), g(0), 0) == 0
    assert ch.harmonic_bound(g(F(3, 5)), g(F(3, 5)), 5) == 0


def test_bound_on_the_optimal_single_copy_effect():
    # One copy: the optimum is the trace distance, rational for these pairs.
    for a, b in [(g(F(3, 5)), g(0)), (g(1), g(F(7, 8))), (g(F(3, 5)), g(0, F(4, 5)))]:
        distance = cm.rational_sqrt(norm_sq(a - b))
        assert distance is not None
        best = distance / 2
        assert best * best <= ch.harmonic_bound(a, b, 1)
        assert best * best == cc.kappa(a, b)


def test_mixed_states_are_quadratic_again():
    for a, b in PAIRS:
        top = max(norm_sq(a), norm_sq(b))
        for ceiling in (top, (top + 1) / 2, F(99, 100)):
            if ceiling >= 1 or top > ceiling:
                with pytest.raises(ValueError):
                    ch.mixed_linear(a, b, ceiling, 2)
                continue
            for n in range(4):
                assert ch.harmonic_linear(a, b, n) <= ch.mixed_linear(a, b, ceiling, n)
    # The constant is sharp in order: (A - B)^2 can reach 4 T |a - b|^2 only
    # at the boundary; here it is checked on one unequal pair.
    a, b = g(F(3, 5)), g(0)
    assert ch.mixed_linear(a, b, F(9, 25), 1) == F(153, 800)
    assert ch.harmonic_linear(a, b, 1) == F(9, 82) < F(153, 800)


def test_independent_copies_with_different_coherences():
    rng = random.Random(13)
    layouts = [
        [(g(F(3, 5)), g(0)), (g(0), g(F(4, 5)))],
        [(g(1), g(0)), (g(F(1, 2), F(1, 2)), g(F(1, 2), F(-1, 2)))],
        [(g(F(3, 5)), g(F(3, 5))), (g(0), g(0)), (g(1), g(F(7, 8)))],
        [(g(0, 1), g(F(1, 2), F(-1, 3)))],
        [],
    ]
    for pairs in layouts:
        rho, sigma = ch.independent_states(pairs)
        bound = ch.independent_bound(pairs)
        assert 0 <= bound <= ch.independent_linear(pairs)
        for _ in range(6):
            effect = _random_effect(rng, len(rho))
            gap = 1 - cm.error_weight(rho, sigma, effect)
            assert gap * gap <= bound
        # Any valid multipliers work, and lam = best cut is at least as tight
        # as lam = 0 on each copy.
        loose = ch.independent_bound(pairs, [F(0)] * len(pairs))
        tight = ch.independent_bound(
            pairs, [ct.best_multiplier(a, b, 4096) for a, b in pairs]
        )
        assert tight <= bound <= loose
    assert ch.product_fidelity(layouts[0]) == F(949, 1394)
    assert ch.independent_bound([]) == 0
    # Equal copies: the product is the power.
    a, b = g(F(3, 5)), g(0)
    assert ch.independent_bound([(a, b)] * 3) == ch.harmonic_bound(a, b, 3)
    assert ch.independent_states([(a, b)] * 3) == (cc.copies(a, 3), cc.copies(b, 3))


def test_malformed_inputs():
    with pytest.raises(ValueError):
        ch.harmonic_infidelity(g(2), g(0))
    with pytest.raises(ValueError):
        ch.modulus_term(g(0), g(F(4, 5), F(4, 5)))
    with pytest.raises(TypeError):
        ch.harmonic_multiplier(1, g(0))
    with pytest.raises(TypeError):
        ch.harmonic_bound(g(1), g(0), True)
    with pytest.raises(ValueError):
        ch.harmonic_bound(g(1), g(0), -1)
    with pytest.raises(TypeError):
        ch.mixed_linear(g(0), g(0), 0.5, 1)
    with pytest.raises(ValueError):
        ch.mixed_linear(g(1), g(0), F(1), 1)
    with pytest.raises(ValueError):
        ch.product_fidelity([(g(1), g(0))], [F(1), F(1)])
    with pytest.raises(ValueError):
        ch.product_fidelity([(g(F(3, 5)), g(0))], [F(2)])
    with pytest.raises(ValueError):
        ch.independent_states([(g(2), g(0))])
