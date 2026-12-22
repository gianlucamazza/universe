import random
from fractions import Fraction as F

import pytest

from universe import collective_copies as cc
from universe import collective_measurements as cm
from universe import collective_tightness as ct
from universe.ring import Gauss, g, norm_sq

UNITS = [g(1), g(-1), g(0, 1), g(F(3, 5), F(4, 5)), g(F(-5, 13), F(12, 13))]
GAINS = [g(F(3, 5)), g(F(3, 4), F(1, 4)), g(1), g(F(1, 2), F(-1, 3)), g(0)]
POINTS = [k * z for k in GAINS for z in UNITS[:3]]
# Unequal moduli, a pure state against a mixed one, the centre, identical states.
PAIRS = [
    (g(1), g(0)),
    (g(0), g(1)),
    (g(F(3, 5)), g(0)),
    (g(0), g(0)),
    (g(F(3, 5)), g(F(3, 5))),
    (g(1), g(F(7, 8))),
    (g(0, 1), g(F(1, 2), F(-1, 3))),
    (g(F(3, 4), F(1, 4)), g(F(-1, 5), F(2, 5))),
    (g(F(3, 5), F(4, 5)), g(F(-5, 13), F(12, 13))),
    (g(F(1, 4)), g(F(-3, 5), F(1, 5))),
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


def _random_povm(rng: random.Random, size: int) -> list[cc.Outcome]:
    effect = _random_effect(rng, size)
    rest = cm.add(cm.identity(size), cm.smul(F(-1), effect))
    t = F(rng.randint(0, 4), 4)
    elements = [effect, cm.smul(t, rest), cm.smul(1 - t, rest)]
    return [(element, rng.random() < 0.5) for element in elements]


def _multipliers(a: Gauss, b: Gauss) -> list[F]:
    grid = [F(0), F(1, 3), F(1), F(5, 4), F(3), ct.best_multiplier(a, b, 64)]
    return [lam for lam in grid if ct.slack(a, b, lam) >= 0]


def test_certificate_identities():
    for a in POINTS:
        for b in POINTS:
            for lam in _multipliers(a, b):
                f = ct.certified_fidelity(a, b, lam)
                s, rho = ct.certificate(a, b, lam), cm.qubit(a)
                corner = cc.matmul(cc.matmul(s, rho), s)
                rest = cm.smul(ct.slack(a, b, lam), ct.adjugate(a))
                assert cm.add(corner, rest) == cm.smul(f, cm.qubit(b))
                mixed = cc.matmul(rho, s)
                assert mixed[0][0] + mixed[1][1] == g(f)
                assert cm.is_positive(ct.certificate_block(a, b, lam))
                assert 0 <= f <= 1


def test_adjugate_is_the_inverse_up_to_the_determinant():
    for a in POINTS:
        det = (1 - norm_sq(a)) / 4
        assert cc.matmul(cm.qubit(a), ct.adjugate(a)) == cm.smul(det, cm.identity(2))


def test_equal_moduli_recover_the_old_certificate():
    for k in GAINS:
        for z in UNITS:
            for w in UNITS:
                a, b = k * z, k * w
                assert ct.slack(a, b, F(1)) == 0
                assert ct.certified_fidelity(a, b) == 1 - cc.kappa(a, b)
                assert ct.certificate(a, b) == cc.stretch(a, b)
                assert ct.unequal_bound(a, b, 3) == cc.joint_bound(a, b, 3)


def test_multiplier_one_and_its_closed_form():
    for a, b in PAIRS:
        hi, lo = (a, b) if norm_sq(a) >= norm_sq(b) else (b, a)
        assert 1 - ct.certified_fidelity(hi, lo) == ct.unequal_infidelity(a, b)
        assert ct.unequal_infidelity(a, b) == ct.unequal_infidelity(b, a)
        for n in range(4):
            assert ct.unequal_bound(a, b, n) == ct.fidelity_bound(hi, lo, n)
            assert ct.unequal_bound(a, b, n) <= ct.unequal_linear(a, b, n)
    assert ct.unequal_bound(g(0), g(0), 5) == 0
    assert ct.unequal_bound(g(F(3, 5)), g(F(3, 5)), 5) == 0
    assert ct.unequal_bound(g(1), g(0), 2) == F(3, 4)
    assert ct.unequal_linear(g(1), g(0), 3) == F(3, 2) < cc.linear_bound(g(1), g(0), 3)


def test_exact_and_bracketed_fidelity():
    a, b = g(F(3, 5)), g(0)
    assert ct.certified_fidelity(a, b, F(5, 4)) == F(9, 10)
    assert ct.slack(a, b, F(5, 4)) == 0
    assert ct.certified_fidelity(a, b) == F(41, 50)
    assert ct.fidelity_bracket(a, b, 20) == (F(9, 10), F(9, 10))
    for a, b in PAIRS:
        previous = None
        for denominator in (1, 8, 64, 4096):
            lower, upper = ct.fidelity_bracket(a, b, denominator)
            assert lower <= upper <= 1 - cc.kappa(a, b)
            if previous is not None:
                assert upper - lower <= previous
            previous = upper - lower
        assert previous <= F(1, 1000)
    # A pure state: the certificate is exact for every multiplier.
    assert ct.fidelity_bracket(g(1), g(F(7, 8)), 1) == (F(15, 16), F(15, 16))
    assert ct.root_floor(F(2), 10) == F(7, 5) and ct.root_floor(F(0), 3) == 0


@pytest.mark.parametrize("n", [1, 2, 3])
def test_fidelity_bound_on_random_effects(n):
    rng = random.Random(400 + n)
    for a, b in PAIRS:
        rho, sigma = cc.copies(a, n), cc.copies(b, n)
        effects = [_random_effect(rng, 2**n) for _ in range(2)]
        effects.append(cm.projector(ct.product_vector(a, n)))
        effects.append(cm.projector(ct.product_vector(g(1), n)))
        for effect in effects:
            p, q = cm.trace_product(rho, effect), cm.trace_product(sigma, effect)
            gain = p - q
            assert gain * gain <= ct.unequal_bound(a, b, n)
            assert gain * gain <= ct.unequal_linear(a, b, n)
            for lam in _multipliers(a, b):
                f = ct.certified_fidelity(a, b, lam)
                assert gain * gain <= ct.fidelity_bound(a, b, n, lam)
                # Independent oracle: f^n is below the fidelity of the outcome laws.
                assert ct.classical_fidelity_exceeds(f**n, p, q)


@pytest.mark.parametrize("n", [1, 2, 3])
def test_fidelity_bound_on_measurements_with_many_outcomes(n):
    rng = random.Random(500 + n)
    for a, b in PAIRS[::2]:
        rho, sigma = cc.copies(a, n), cc.copies(b, n)
        measurements = [_random_povm(rng, 2**n) for _ in range(2)]
        measurements.append(cc.vote(n))
        for outcomes in measurements:
            assert cc.is_povm(outcomes)
            weight = cc.povm_weight(rho, sigma, outcomes)
            assert (1 - weight) ** 2 <= ct.unequal_bound(a, b, n)
            elements = [element for element, _ in outcomes]
            best = cc.povm_weight(rho, sigma, cc.best_rule(rho, sigma, elements))
            assert (1 - best) ** 2 <= ct.unequal_bound(a, b, n)


def test_oracle_rejects_a_fidelity_that_is_too_large():
    assert ct.classical_fidelity_exceeds(F(1, 2), F(1), F(1, 2))
    assert not ct.classical_fidelity_exceeds(F(51, 100), F(1), F(1, 2))
    assert ct.classical_fidelity_exceeds(F(1), F(1, 3), F(1, 3))
    with pytest.raises(ValueError):
        ct.classical_fidelity_exceeds(F(1, 2), F(2), F(1, 2))


def test_the_modulus_term_cannot_be_dropped():
    for n in range(1, 7):
        t = 1 - F(1, n)
        gain = ct.plus_gain(t, n)
        assert gain == 1 - ((1 + t) / 2) ** n and gain >= F(1, 3)
        a, b = g(1), g(t)
        assert n * norm_sq(a - b) == F(1, n)
        assert gain * gain <= ct.unequal_bound(a, b, n)
        assert 4 * gain * gain <= 4 * ct.unequal_linear(a, b, n)
    # For n = 6 the constant in 4 (1 - W)^2 <= C n |a - b|^2 would exceed 3.
    gain = ct.plus_gain(F(5, 6), 6)
    assert 4 * gain * gain > 3 * 6 * norm_sq(g(1) - g(F(5, 6)))
    # Lean's linear_point: the constant 1 already fails for n = 2.
    assert 4 * ct.plus_gain(F(0), 2) ** 2 == F(9, 4) > 2 * norm_sq(g(1))


def test_entangled_copies_escape_the_bound():
    rho = cm.projector((g(3), g(1), g(1), g(3)))
    sigma = cm.projector((g(1), g(-3), g(-3), g(1)))
    a = g(F(3, 5))
    assert cm.partial_traces(rho) == (cm.qubit(a), cm.qubit(a))
    assert cm.partial_traces(sigma) == (cm.qubit(-a), cm.qubit(-a))
    assert cm.error_weight(rho, sigma, rho) == 0
    assert ct.unequal_bound(a, -a, 2) < 1


@pytest.mark.parametrize("n", [1, 2, 3])
def test_commuting_copies_have_an_exact_optimum(n):
    rng = random.Random(600 + n)
    reals = [(F(3, 5), F(-3, 5)), (F(3, 5), F(1, 5)), (F(1), F(0)), (F(1, 2), F(1, 2))]
    for s, t in reals:
        best = ct.commuting_optimum(s, t, n)
        rho, sigma = cc.copies(g(s), n), cc.copies(g(t), n)
        effect = ct.likelihood_effect(s, t, n)
        assert cm.is_effect(effect)
        assert 1 - cm.error_weight(rho, sigma, effect) == best
        assert best * best <= ct.unequal_bound(g(s), g(t), n)
        for _ in range(3):
            other = _random_effect(rng, 2**n)
            assert abs(1 - cm.error_weight(rho, sigma, other)) <= best
    assert ct.commuting_optimum(F(1, 2), F(1, 2), n) == 0


def test_three_antipodal_copies():
    a = g(F(3, 5))
    best = ct.commuting_optimum(F(3, 5), F(-3, 5), 3)
    assert best == F(99, 125)
    # Fixed local X measurements with a majority vote already reach it.
    rho, sigma = cc.copies(a, 3), cc.copies(-a, 3)
    assert 1 - cc.povm_weight(rho, sigma, cc.vote(3)) == best
    assert best * best == F(9801, 15625) < cc.joint_bound(a, -a, 3) == F(11529, 15625)
    assert ct.commuting_optimum(F(3, 5), F(-3, 5), 2) == F(3, 5)


def test_pure_states_approach_the_bound_without_reaching_it():
    a, b = g(1), ct.PURE_B
    bound = cc.joint_bound(a, b, 3)
    assert bound == F(7, 8) and not ct.is_square(bound)
    gain = ct.pure_gain(a, b, 3, ct.NEAR_BETA)
    assert gain == F(217, 232) == ct.near_gain(F(1, 8))
    assert F(7, 8) - F(1, 7000) < gain * gain < bound
    assert cm.is_effect(ct.pure_effect(a, b, 3, ct.NEAR_BETA))
    gains = []
    for t in (F(0), F(1, 8), F(4, 31), F(31, 240)):
        value = ct.pure_gain(a, b, 3, g(t, t))
        assert value == ct.near_gain(t) and value * value < bound
        gains.append(value)
    assert gains == sorted(gains)
    assert bound - gains[-1] ** 2 < F(1, 10**9)


def test_pure_bound_is_a_rational_square_only_at_trivial_points():
    for z in UNITS:
        for w in UNITS:
            k = cc.kappa(z, w)
            assert cm.is_effect(ct.pure_effect(z, w, 2, g(F(1, 3))))
            for n in (3, 4):
                assert ct.is_square(cc.joint_bound(z, w, n)) == (k in (0, 1))
    assert ct.is_square(F(9, 16)) and not ct.is_square(F(-1))


def test_inputs_are_validated():
    with pytest.raises(TypeError):
        ct.certified_fidelity(g(1), g(0), 0.5)  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        ct.certified_fidelity(g(1), 0)  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        ct.certified_fidelity(g(1, 1), g(0))
    with pytest.raises(ValueError):
        ct.certified_fidelity(g(0), g(1))
    with pytest.raises(ValueError):
        ct.certified_fidelity(g(F(3, 5)), g(0), F(-1))
    with pytest.raises(ValueError):
        ct.certified_fidelity(g(F(3, 5)), g(0), F(2))
    with pytest.raises(ValueError):
        ct.unequal_bound(g(1), g(0), -1)
    with pytest.raises(TypeError):
        ct.unequal_linear(g(1), g(0), True)
    with pytest.raises(ValueError):
        ct.commuting_optimum(F(3, 2), F(0), 2)
    with pytest.raises(ValueError):
        ct.root_floor(F(-1), 2)
    with pytest.raises(ValueError):
        ct.root_floor(F(1), 0)
    with pytest.raises(ValueError):
        ct.pure_effect(g(1), g(1), 2, g(-1))
