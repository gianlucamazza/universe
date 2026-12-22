import random
from fractions import Fraction as F

import pytest

from universe import collective_measurements as cm
from universe import sampling
from universe.ring import Gauss, g, norm_sq

A, B = g(F(3, 4), F(1, 4)), g(F(3, 4), F(-1, 4))
GRID = list(cm.directions(3))


def _random_gauss(rng: random.Random, scale: int = 1) -> Gauss:
    return g(
        F(rng.randint(-6, 6), scale * rng.randint(1, 4)),
        F(rng.randint(-6, 6), 3 * scale),
    )


def _random_effect(rng: random.Random, size: int) -> cm.Matrix:
    vectors = []
    while len(vectors) < rng.randint(1, 4):
        x = tuple(_random_gauss(rng) for _ in range(size))
        if any(not entry.is_zero() for entry in x):
            vectors.append(x)
    return cm.average(vectors, F(rng.randint(0, 8), 8))


def _equal_modulus_pairs() -> list[tuple[Gauss, Gauss]]:
    units = [
        g(1),
        g(-1),
        g(0, 1),
        g(F(3, 5), F(4, 5)),
        g(F(-5, 13), F(12, 13)),
        g(F(4, 5), F(-3, 5)),
    ]
    gains = [g(F(3, 5)), g(F(3, 4), F(1, 4)), g(1), g(F(1, 2), F(-1, 3)), g(0)]
    return [(k * z, k * w) for k in gains for z in units for w in units]


def test_states_and_effect_predicate():
    rho = cm.pair(A)
    assert cm.is_positive(rho) and cm.trace_product(rho, cm.identity(4)) == 1
    assert cm.partial_traces(rho) == (cm.qubit(A), cm.qubit(A))
    assert cm.is_effect(cm.identity(4)) and cm.is_effect(cm.projector((g(1), g(0, 2))))
    assert not cm.is_effect(cm.smul(F(2), cm.identity(2)))
    assert not cm.is_positive(((g(0), g(1)), (g(1), g(0))))
    assert not cm.is_positive(((g(1), g(1)), (g(0), g(1))))
    with pytest.raises(ValueError):
        cm.qubit(g(1, 1))
    with pytest.raises(ValueError):
        cm.projector((g(0), g(0)))
    with pytest.raises(ValueError):
        cm.collective_bound(g(1), g(0))


def test_single_copy_bound_on_random_effects():
    rng = random.Random(64)
    pairs = [(_random_gauss(rng, 4), _random_gauss(rng, 4)) for _ in range(40)]
    pairs = [(a, b) for a, b in pairs if norm_sq(a) <= 1 and norm_sq(b) <= 1]
    pairs += _equal_modulus_pairs()[:12]
    assert len(pairs) > 12
    for a, b in pairs:
        for _ in range(8):
            effect = _random_effect(rng, 2)
            assert cm.is_effect(effect)
            weight = cm.error_weight(cm.qubit(a), cm.qubit(b), effect)
            assert (1 - weight) ** 2 <= cm.single_bound(a, b)


def test_quadrature_is_an_effect_and_attains_the_single_bound():
    c = g(0, 1)
    assert cm.is_effect(cm.quadrature_effect(c))
    for a in (A, B):
        assert cm.trace_product(cm.qubit(a), cm.quadrature_effect(c)) == sampling.coin(
            (c.conj() * a).re, True
        )
    weight = cm.error_weight(cm.qubit(A), cm.qubit(B), cm.quadrature_effect(c))
    assert weight == F(3, 4)
    assert (1 - weight) ** 2 == cm.single_bound(A, B) == F(1, 16)


def test_rank_two_decomposition_of_the_difference():
    for a, b in _equal_modulus_pairs():
        u, v = cm.gap_vectors(a, b)
        assert cm.dot(u, v).is_zero()
        delta = cm.difference(a, b)
        for i in range(4):
            for j in range(4):
                assert (
                    cm.scale(F(8), delta[i][j])
                    == v[i] * u[j].conj() + u[i] * v[j].conj()
                )


def test_collective_bound_on_random_effects():
    rng = random.Random(2)
    attained = 0
    for a, b in _equal_modulus_pairs():
        bound = cm.collective_bound(a, b)
        visibility = norm_sq(a)
        k = norm_sq(a - b) / 4
        assert bound == k * (1 + visibility - k) <= 1 - (1 - k) ** 2
        for _ in range(4):
            effect = _random_effect(rng, 4)
            weight = cm.error_weight(cm.pair(a), cm.pair(b), effect)
            assert (1 - weight) ** 2 <= bound
        best = cm.optimal_effect(a, b)
        if best is not None:
            assert cm.is_effect(best)
            weight = cm.error_weight(cm.pair(a), cm.pair(b), best)
            assert (1 - weight) ** 2 == bound
        policy = cm.optimal_policy(a, b)
        if policy is not None:
            attained += 1
            assert (1 - cm.adaptive_weight(policy, a, b)) ** 2 == bound
    assert attained == 8


def test_adaptive_quadratures_attain_the_collective_bound():
    # a, b = u (c ± i d) with 1 + c² a rational square: every direction is rational.
    count = 0
    for u in (g(1), g(F(3, 5), F(4, 5)), g(F(-5, 13), F(12, 13))):
        for c in (F(0), F(3, 4), F(5, 12), F(8, 15), F(7, 24)):
            for d in (F(1, 4), F(1, 2), F(3, 5), F(-1, 3)):
                a, b = u * g(c, d), u * g(c, -d)
                if norm_sq(a) > 1:
                    continue
                policy, best = cm.optimal_policy(a, b), cm.optimal_effect(a, b)
                assert policy is not None and best is not None
                bound = cm.collective_bound(a, b)
                assert bound == d * d * (1 + c * c)
                assert (1 - cm.adaptive_weight(policy, a, b)) ** 2 == bound
                weight = cm.error_weight(cm.pair(a), cm.pair(b), best)
                assert cm.is_effect(best) and (1 - weight) ** 2 == bound
                count += 1
    assert count == 60


def test_regression_point_collective_equals_adaptive():
    assert cm.single_bound(A, B) == F(1, 16)
    assert cm.collective_bound(A, B) == F(25, 256)
    best = cm.optimal_effect(A, B)
    assert best == cm.projector((g(3, -5), g(4), g(4), g(3, 5)))
    assert cm.error_weight(cm.pair(A), cm.pair(B), best) == F(11, 16)
    policy = cm.optimal_policy(A, B)
    assert policy is not None
    assert policy(()) == g(0, 1)
    assert policy((True,)) == g(F(3, 5), F(4, 5))
    assert policy((False,)) == g(F(-3, 5), F(4, 5))
    assert cm.adaptive_weight(policy, A, B) == F(11, 16)
    # The same point through the existing module: g = (3 + i)/4, z = 1.
    gain, w = A, g(F(4, 5), F(-3, 5))
    assert gain * w == B
    error, cap = sampling.adaptive_phase_budget(policy, gain, g(1), w, 2)
    assert error == F(11, 16) and cap == F(31, 256)
    # Directions fixed in advance stay strictly above on this grid.
    assert cm.best_fixed(A, B, GRID) == F(475, 676) > F(11, 16)
    assert cm.best_adaptive(A, B, GRID) == F(11, 16)


def test_adaptive_policies_never_beat_the_collective_bound():
    for a, b in ((A, B), (g(F(3, 5)), g(F(9, 25), F(12, 25))), (g(1), g(0, 1))):
        weight = cm.best_adaptive(a, b, GRID)
        assert (1 - weight) ** 2 <= cm.collective_bound(a, b)
        assert weight <= cm.best_fixed(a, b, GRID)


def test_antipodal_point_gains_nothing_from_the_second_copy():
    a = g(F(3, 5))
    assert cm.collective_bound(a, -a) == cm.single_bound(a, -a) == F(9, 25)
    both_plus = cm.optimal_effect(a, -a)
    assert both_plus == cm.kron(cm.quadrature_effect(g(1)), cm.quadrature_effect(g(1)))
    assert cm.error_weight(cm.pair(a), cm.pair(-a), both_plus) == F(2, 5)
    assert cm.best_adaptive(a, -a, GRID) == F(2, 5)


def test_irrational_point_is_bracketed():
    a, b = g(F(3, 5)), g(F(9, 25), F(12, 25))
    bound = cm.collective_bound(a, b)
    assert bound == F(1449, 15625)
    assert cm.optimal_effect(a, b) is None and cm.optimal_policy(a, b) is None

    def policy(word: sampling.Word) -> Gauss:
        if not word:
            return g(F(5, 13), F(-12, 13))
        return g(F(4, 5), F(-3, 5)) if word[0] else g(0, -1)

    weight = cm.adaptive_weight(policy, a, b)
    assert weight == F(5653, 8125) == cm.best_adaptive(a, b, GRID)
    assert F(1446, 15625) < (1 - weight) ** 2 < bound


def test_unequal_modulus_breaks_the_linear_bound():
    a, b = g(1), g(0)
    weight = cm.error_weight(cm.pair(a), cm.pair(b), cm.projector((g(1),) * 4))
    assert weight == F(1, 4)
    assert 4 * (1 - weight) ** 2 > 2 * norm_sq(a - b)


def test_correlated_copies_escape_the_bound():
    plus, minus = cm.qubit(g(F(3, 5))), cm.qubit(g(F(-3, 5)))
    for state, marginal in (
        (cm.ENTANGLED_PLUS, plus),
        (cm.ENTANGLED_MINUS, minus),
        (cm.CLASSICAL_PLUS, plus),
        (cm.CLASSICAL_MINUS, minus),
    ):
        assert cm.is_positive(state)
        assert cm.trace_product(state, cm.identity(4)) == 1
        assert cm.partial_traces(state) == (marginal, marginal)
    assert cm.is_effect(cm.ENTANGLED_PLUS) and cm.is_effect(cm.BOTH_MINUS)
    independent = cm.collective_bound(g(F(3, 5)), g(F(-3, 5)))
    weight = cm.error_weight(cm.ENTANGLED_PLUS, cm.ENTANGLED_MINUS, cm.ENTANGLED_PLUS)
    assert weight == 0 and (1 - weight) ** 2 > independent
    weight = cm.error_weight(cm.CLASSICAL_MINUS, cm.CLASSICAL_PLUS, cm.BOTH_MINUS)
    assert weight == F(1, 5) and (1 - weight) ** 2 > F(369, 625) > independent
    minus_x = cm.smul(
        F(-1), cm.add(cm.quadrature_effect(g(1)), cm.smul(F(-1), cm.identity(2)))
    )
    assert cm.kron(minus_x, minus_x) == cm.BOTH_MINUS
