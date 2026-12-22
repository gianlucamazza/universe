import random
from fractions import Fraction as F

import pytest

from universe import collective_copies as cc
from universe import collective_measurements as cm
from universe.ring import Gauss, g, norm_sq

A, B = g(F(3, 4), F(1, 4)), g(F(3, 4), F(-1, 4))
UNITS = [
    g(1),
    g(-1),
    g(0, 1),
    g(F(3, 5), F(4, 5)),
    g(F(-5, 13), F(12, 13)),
    g(F(4, 5), F(-3, 5)),
]
GAINS = [g(F(3, 5)), g(F(3, 4), F(1, 4)), g(1), g(F(1, 2), F(-1, 3)), g(0)]
EQUAL = [(k * z, k * w) for k in GAINS for z in UNITS for w in UNITS]


def _random_gauss(rng: random.Random, scale: int = 1) -> Gauss:
    return g(
        F(rng.randint(-6, 6), scale * rng.randint(1, 4)),
        F(rng.randint(-6, 6), 3 * scale),
    )


def _random_effect(rng: random.Random, size: int) -> cm.Matrix:
    vectors = []
    while len(vectors) < rng.randint(1, 3):
        x = tuple(_random_gauss(rng) for _ in range(size))
        if any(not entry.is_zero() for entry in x):
            vectors.append(x)
    return cm.average(vectors, F(rng.randint(0, 8), 8))


def _random_povm(rng: random.Random, size: int) -> list[cc.Outcome]:
    """Three outcomes: an effect, and its complement split in two."""
    effect = _random_effect(rng, size)
    rest = cm.add(cm.identity(size), cm.smul(F(-1), effect))
    t = F(rng.randint(0, 4), 4)
    elements = [effect, cm.smul(t, rest), cm.smul(1 - t, rest)]
    return [(element, rng.random() < 0.5) for element in elements]


def _disc_pairs(rng: random.Random, count: int) -> list[tuple[Gauss, Gauss]]:
    pairs = [(_random_gauss(rng, 4), _random_gauss(rng, 4)) for _ in range(4 * count)]
    return [(a, b) for a, b in pairs if norm_sq(a) <= 1 and norm_sq(b) <= 1][:count]


def test_copies_are_tensor_powers():
    assert cc.copies(A, 0) == ((g(1),),)
    assert cc.copies(A, 1) == cm.qubit(A) and cc.copies(A, 2) == cm.pair(A)
    rho = cc.copies(A, 3)
    assert len(rho) == 8 and cm.is_positive(rho)
    assert cm.trace_product(rho, cm.identity(8)) == 1
    assert rho == cm.kron(cm.pair(A), cm.qubit(A))
    with pytest.raises(ValueError):
        cc.copies(A, -1)
    with pytest.raises(ValueError):
        cc.joint_bound(g(1), g(0), 2)
    with pytest.raises(ValueError):
        cc.linear_bound(g(1, 1), g(0), 2)


def test_fidelity_certificate():
    for a, b in EQUAL:
        k = cc.kappa(a, b)
        s, rho = cc.stretch(a, b), cm.qubit(a)
        assert cc.matmul(cc.matmul(s, rho), s) == cm.smul(1 - k, cm.qubit(b))
        mixed = cc.matmul(rho, s)
        assert mixed[0][0] + mixed[1][1] == g(1 - k)
        assert cm.is_positive(cc.fidelity_block(a, b))
    # Without equal moduli the last block is not a multiple of rho_b.
    s = cc.stretch(g(1), g(0))
    corner = cc.matmul(cc.matmul(s, cm.qubit(g(1))), s)
    assert corner != cm.smul(1 - cc.kappa(g(1), g(0)), cm.qubit(g(0)))


@pytest.mark.parametrize("n", [1, 2, 3])
def test_joint_bound_on_random_effects(n):
    rng = random.Random(100 + n)
    for a, b in EQUAL[:: 4 - n]:
        bound = cc.joint_bound(a, b, n)
        assert bound <= n * cc.kappa(a, b) and bound <= cc.linear_bound(a, b, n)
        rho, sigma = cc.copies(a, n), cc.copies(b, n)
        for _ in range(2):
            effect = _random_effect(rng, 2**n)
            weight = cm.error_weight(rho, sigma, effect)
            assert (1 - weight) ** 2 <= bound
        if n == 2:
            assert cm.collective_bound(a, b) <= bound
            best = cm.optimal_effect(a, b)
            if best is not None:
                assert (1 - cm.error_weight(rho, sigma, best)) ** 2 <= bound


@pytest.mark.parametrize("n", [1, 2, 3])
def test_linear_bound_for_any_modulus(n):
    rng = random.Random(200 + n)
    pairs = _disc_pairs(rng, 12)
    assert len(pairs) == 12
    for a, b in pairs:
        rho, sigma = cc.copies(a, n), cc.copies(b, n)
        for effect in [_random_effect(rng, 2**n), cm.projector((g(1),) * 2**n)]:
            weight = cm.error_weight(rho, sigma, effect)
            assert (1 - weight) ** 2 <= cc.linear_bound(a, b, n)


@pytest.mark.parametrize("n", [1, 2, 3])
def test_povm_reduces_to_one_effect(n):
    rng = random.Random(300 + n)
    for a, b in EQUAL[5 :: 9 - 2 * n]:
        rho, sigma = cc.copies(a, n), cc.copies(b, n)
        for _ in range(2):
            outcomes = _random_povm(rng, 2**n)
            assert cc.is_povm(outcomes)
            effect = cc.merged(outcomes)
            assert cm.is_effect(effect)
            weight = cc.povm_weight(rho, sigma, outcomes)
            assert weight == cm.error_weight(rho, sigma, effect)
            assert (1 - weight) ** 2 <= cc.joint_bound(a, b, n)
            if n == 1:
                assert (1 - weight) ** 2 <= cm.single_bound(a, b)
            if n == 2:
                assert (1 - weight) ** 2 <= cm.collective_bound(a, b)
            best = cc.best_rule(rho, sigma, [element for element, _ in outcomes])
            assert cc.povm_weight(rho, sigma, best) <= weight


def test_povm_predicate():
    assert cc.is_povm(cc.FOUR_OUTCOMES) and cc.is_povm(cc.vote(2))
    assert not cc.is_povm([])
    assert not cc.is_povm(cc.FOUR_OUTCOMES[:3])
    assert not cc.is_povm([(cm.smul(F(-1), cm.identity(2)), True)])
    with pytest.raises(ValueError):
        cc.merged([])
    with pytest.raises(ValueError):
        cc.quadrature_vector(g(2), True)


def test_four_outcomes_on_one_copy():
    # Universe.CollectiveCopies.povm_point
    weight = cc.povm_weight(cm.qubit(A), cm.qubit(B), cc.FOUR_OUTCOMES)
    assert weight == F(7, 8)
    assert (1 - weight) ** 2 < cm.single_bound(A, B)
    rule = cc.best_rule(cm.qubit(A), cm.qubit(B), [e for e, _ in cc.FOUR_OUTCOMES])
    assert cc.povm_weight(cm.qubit(A), cm.qubit(B), rule) == weight


def test_majority_vote_on_three_copies():
    # Universe.CollectiveCopies.three_copies_point
    a = g(F(3, 5))
    outcomes = cc.vote(3)
    assert len(outcomes) == 8 and cc.is_povm(outcomes)
    weight = cc.povm_weight(cc.copies(a, 3), cc.copies(-a, 3), outcomes)
    assert weight == F(26, 125)
    assert norm_sq(a) < (1 - weight) ** 2 < cc.joint_bound(a, -a, 3) == F(11529, 15625)
    # One and two copies stop at 3/5.
    assert cm.collective_bound(a, -a) == cm.single_bound(a, -a) == norm_sq(a)
    best = cc.best_rule(cc.copies(a, 3), cc.copies(-a, 3), [e for e, _ in outcomes])
    assert cc.povm_weight(cc.copies(a, 3), cc.copies(-a, 3), best) == weight


def test_unequal_modulus_point():
    # Universe.CollectiveCopies.linear_point
    a, b = g(1), g(0)
    both_plus = cm.projector((g(1),) * 4)
    weight = cm.error_weight(cc.copies(a, 2), cc.copies(b, 2), both_plus)
    assert weight == F(1, 4)
    assert 2 * cc.kappa(a, b) < (1 - weight) ** 2 <= cc.linear_bound(a, b, 2)


def test_adaptive_strategy_is_a_joint_measurement():
    # Universe.CollectiveCopies.adaptive_two_point
    a, b = g(F(5, 12), F(1, 2)), g(F(5, 12), F(-1, 2))
    first, up, down = g(0, 1), g(F(5, 13), F(12, 13)), g(F(-5, 13), F(12, 13))
    outcomes = cc.adaptive_povm(first, up, down)
    assert cc.is_povm(outcomes)
    weight = cc.povm_weight(cm.pair(a), cm.pair(b), outcomes)
    assert weight == F(11, 24)
    assert (1 - weight) ** 2 == cm.collective_bound(a, b)
    policy = cm.optimal_policy(a, b)
    assert policy is not None
    assert (policy(()), policy((True,)), policy((False,))) == (first, up, down)
    assert cm.adaptive_weight(policy, a, b) == weight


def test_adaptive_optimum_equals_joint_optimum_when_rational():
    # Universe.CollectiveCopies.adaptive_joint_two
    count = 0
    for u in (g(1), g(F(3, 5), F(4, 5))):
        for c in (F(0), F(3, 4), F(5, 12), F(8, 15)):
            for d in (F(1, 4), F(1, 2), F(-1, 3)):
                a, b = u * g(c, d), u * g(c, -d)
                if norm_sq(a) > 1:
                    continue
                policy = cm.optimal_policy(a, b)
                assert policy is not None
                r = cm.rational_sqrt(norm_sq(a - b))
                m = cm.rational_sqrt(1 + norm_sq(a + b) / 4)
                assert r is not None and m is not None
                first, up, down = policy(()), policy((True,)), policy((False,))
                assert cm.scale(r, first) == a - b
                assert cm.scale(r * m, up) == a - b + cm.scale(r / 2, a + b)
                assert cm.scale(r * m, down) == a - b - cm.scale(r / 2, a + b)
                outcomes = cc.adaptive_povm(first, up, down)
                assert cc.is_povm(outcomes)
                weight = cc.povm_weight(cm.pair(a), cm.pair(b), outcomes)
                assert weight == cm.adaptive_weight(policy, a, b) == 1 - r * m / 2
                effect = cc.merged(outcomes)
                assert cm.is_effect(effect)
                assert cm.error_weight(cm.pair(a), cm.pair(b), effect) == weight
                count += 1
    assert count == 24
