import random
from fractions import Fraction as F
from itertools import product

import pytest

from universe import collective_copies as cc
from universe import collective_measurements as cm
from universe import collective_separation as cs
from universe.ring import Gauss, g

IMAG = g(0, 1)
# Inside y^2 + 2 x^2 <= 1: the joint point, the centre line, the boundary, a
# pure state, identical states (y = 0) and a negative x.
INSIDE = [
    (F(1, 2), F(1, 2)),
    (F(0), F(3, 5)),
    (F(0), F(1)),
    (F(2, 3), F(1, 3)),
    (F(-1, 2), F(1, 4)),
    (F(3, 5), F(0)),
    (F(0), F(0)),
    (F(1, 5), F(4, 5)),
]
OUTSIDE = [(F(3, 4), F(1, 4)), (F(9, 10), F(3, 10)), (F(4, 5), F(3, 5))]
UNITS = [g(1), g(-1), IMAG, -IMAG, g(F(3, 5), F(4, 5)), g(F(-4, 5), F(3, 5))]


def _random_gauss(rng: random.Random) -> Gauss:
    return g(F(rng.randint(-5, 5), rng.randint(1, 3)), F(rng.randint(-5, 5), 2))


def _random_effect(rng: random.Random, size: int) -> cm.Matrix:
    vectors = []
    while len(vectors) < rng.randint(1, 3):
        x = tuple(_random_gauss(rng) for _ in range(size))
        if any(not entry.is_zero() for entry in x):
            vectors.append(x)
    return cm.average(vectors, F(rng.randint(0, 8), 8))


def _random_tree(rng: random.Random, depth: int) -> cs.Tree:
    if depth == 0:
        return F(rng.randint(0, 4), 4)
    return (
        rng.choice(UNITS),
        _random_tree(rng, depth - 1),
        _random_tree(rng, depth - 1),
    )


def _transpose(matrix: cm.Matrix) -> cm.Matrix:
    return tuple(zip(*matrix, strict=True))


def test_partial_transpose_on_products():
    rng = random.Random(3)
    factors = [_random_effect(rng, 2) for _ in range(3)]
    whole = cm.kron(factors[0], cm.kron(factors[1], factors[2]))
    for k in range(3):
        swapped = list(factors)
        swapped[k] = _transpose(swapped[k])
        expected = cm.kron(swapped[0], cm.kron(swapped[1], swapped[2]))
        assert cs.partial_transpose(whole, k) == expected
        assert cs.partial_transpose(cs.partial_transpose(whole, k), k) == whole
    everything = whole
    for k in range(3):
        everything = cs.partial_transpose(everything, k)
    assert everything == _transpose(whole)


def test_certificate_rebuilds_the_difference():
    for x, y in INSIDE + OUTSIDE:
        a, b = cs.conjugate_pair(x, y)
        terms = cs.certificate(x, y)
        assert len(terms) == 40
        assert cs.certificate_sum(terms) == cs.difference(a, b, 3)
        assert cs.certificate_cap(terms) == cs.majority_value(y)
        assert cs.certificate_weights(terms) == cs.in_region(x, y)


def test_majority_reaches_the_bound_everywhere():
    for x, y in INSIDE + OUTSIDE:
        a, b = cs.conjugate_pair(x, y)
        effect = cs.tree_effect(cs.MAJORITY, 3)
        assert cs.is_ppt(effect)
        assert cs.gain(a, b, effect) == cs.majority_value(y)
        assert cs.tree_gain(a, b, cs.MAJORITY, 3) == cs.majority_value(y)
        # The same measurement written as a vote in `collective_copies`.
        vote = cc.merged(cc.vote(3, IMAG))
        assert cs.gain(a, b, vote) == cs.majority_value(y)


def test_identical_and_zero_states():
    a, b = cs.conjugate_pair(F(3, 5), F(0))
    assert a == b
    assert cs.majority_value(F(0)) == 0
    assert cs.best_tree(a, b, 3, UNITS) == 0
    zero = g(0)
    assert cs.gain(zero, zero, cs.joint_effect()) == 0
    assert cs.difference(zero, zero, 3) == cm.smul(F(0), cm.identity(8))


def test_trees_are_ppt_and_below_the_bound():
    rng = random.Random(11)
    for _ in range(25):
        tree = _random_tree(rng, 3)
        effect = cs.tree_effect(tree, 3)
        assert cs.is_ppt(effect)
        for x, y in INSIDE:
            a, b = cs.conjugate_pair(x, y)
            value = cs.tree_gain(a, b, tree, 3)
            assert value == cs.gain(a, b, effect)
            assert value <= cs.majority_value(y)


def test_exhaustive_trees_never_beat_the_majority_inside():
    grid = list(cm.directions(2))
    assert IMAG in grid and len(grid) >= 8
    for x, y in INSIDE:
        a, b = cs.conjugate_pair(x, y)
        assert cs.best_tree(a, b, 3, grid) == cs.majority_value(y)
    # Outside the region, at (3 + i)/4, the grid does not beat the majority.
    a, b = cs.conjugate_pair(F(3, 4), F(1, 4))
    assert cs.best_tree(a, b, 3, grid) == cs.majority_value(F(1, 4)) == F(47, 128)
    # Fewer copies: Y is optimal on one, and two stay below the joint bound.
    a, b = cs.conjugate_pair(F(1, 2), F(1, 2))
    assert cs.best_tree(a, b, 0, grid) == 0
    assert cs.best_tree(a, b, 1, grid) == F(1, 2)
    two = cs.best_tree(a, b, 2, grid)
    assert F(1, 2) < two and two * two <= cc.joint_bound(a, b, 2)


def test_majority_is_not_optimal_outside():
    x, y = F(9, 10), F(3, 10)
    a, b = cs.conjugate_pair(x, y)
    assert not cs.in_region(x, y)
    effect = cs.tree_effect(cs.ADAPTIVE, 3)
    assert cs.is_ppt(effect)
    assert cs.gain(a, b, effect) == F(4719, 10000)
    assert cs.tree_gain(a, b, cs.ADAPTIVE, 3) == F(4719, 10000)
    assert cs.majority_value(y) == F(873, 2000) < F(4719, 10000)
    # Inside the region the same tree stays below the majority value.
    for x, y in INSIDE:
        a, b = cs.conjugate_pair(x, y)
        assert cs.tree_gain(a, b, cs.ADAPTIVE, 3) <= cs.majority_value(y)


def _local(mix: F, c: Gauss) -> list[tuple[F, cm.Vector]]:
    """Four outcomes on one copy: the quadrature c with weight mix, else Y."""
    return [
        (mix, cc.quadrature_vector(c, True)),
        (mix, cc.quadrature_vector(c, False)),
        (1 - mix, cc.quadrature_vector(IMAG, True)),
        (1 - mix, cc.quadrature_vector(IMAG, False)),
    ]


def test_multi_outcome_product_measurements():
    layouts = [
        [_local(F(1, 2), g(1))] * 3,
        [_local(F(1, 3), g(1)), _local(F(0), g(1)), _local(F(2, 3), UNITS[4])],
        [_local(F(1), UNITS[5]), _local(F(1, 4), g(-1)), _local(F(1, 2), UNITS[4])],
    ]
    for local in layouts:
        elements = cs.product_povm(local)
        assert len(elements) == 64
        for x, y in INSIDE:
            a, b = cs.conjugate_pair(x, y)
            rho, sigma = cc.copies(a, 3), cc.copies(b, 3)
            outcomes = cc.best_rule(rho, sigma, elements)
            assert cc.is_povm(outcomes)
            accepted = cc.merged(outcomes)
            value = 1 - cc.povm_weight(rho, sigma, outcomes)
            assert value == cs.gain(a, b, accepted)
            assert value <= cs.majority_value(y)
            if (x, y) == (F(1, 2), F(1, 2)):
                assert cs.is_ppt(accepted)
    # All weight on Y: the 64 outcomes reduce to the majority vote.
    a, b = cs.conjugate_pair(F(1, 2), F(1, 2))
    rho, sigma = cc.copies(a, 3), cc.copies(b, 3)
    outcomes = cc.best_rule(rho, sigma, cs.product_povm([_local(F(0), g(1))] * 3))
    assert 1 - cc.povm_weight(rho, sigma, outcomes) == F(11, 16)


def test_joint_effect_beats_every_local_measurement():
    a, b = cs.JOINT_A, cs.JOINT_B
    effect = cs.joint_effect()
    assert cm.is_effect(effect)
    assert cc.matmul(effect, effect) == effect
    assert sum(effect[i][i].re for i in range(8)) == 4
    value = cs.gain(a, b, effect)
    assert value == F(1217, 1744)
    assert cs.majority_value(F(1, 2)) == F(11, 16) < value
    # A joint effect that beats the PPT bound cannot be PPT.
    assert not cs.is_ppt(effect)
    scaled = (8 * value - 1) ** 2
    assert 21 - F(1, 10000) < scaled < 21


def test_joint_spectrum():
    delta = cs.difference(cs.JOINT_A, cs.JOINT_B, 3)
    vectors = [cs.X1, cs.X2, cs.X3, cs.X4, cs.N1, cs.N2, cs.M1, cs.M2]
    for u, v in product(vectors, repeat=2):
        if u is not v:
            assert cm.dot(u, v).is_zero()
    for vector, value in [(cs.N1, 1), (cs.N2, 1), (cs.M1, -1), (cs.M2, -1)]:
        image = cs.apply(delta, vector)
        assert image == tuple(cm.scale(F(value, 16), z) for z in vector)
    # t^2 - t/2 - 5/256 and t^2 + t/2 - 5/256: roots ±1/4 ± sqrt(21)/16.
    assert cs.invariant_block(delta, cs.X1, cs.X4) == (F(1, 2), F(-5, 256))
    assert cs.invariant_block(delta, cs.X3, cs.X2) == (F(-1, 2), F(-5, 256))
    # The positive roots add up to 1/8 + sqrt(21)/8: (8 G - 1)^2 = 21 at the optimum.
    with pytest.raises(ValueError):
        cs.invariant_block(delta, cs.X1, cs.X2)
    with pytest.raises(ValueError):
        cs.invariant_block(delta, cs.X1, cs.X1)


def test_joint_cut_on_effects():
    a, b = cs.JOINT_A, cs.JOINT_B
    rng = random.Random(5)
    cuts = [cs.joint_cut(F(23, 5)), cs.joint_cut(F(4583, 1000))]
    assert F(4583, 1000) ** 2 - 21 < F(1, 100)
    effects = [_random_effect(rng, 8) for _ in range(20)]
    effects += [cs.joint_effect(), cs.tree_effect(cs.MAJORITY, 3), cm.identity(8)]
    for effect in effects:
        value = cs.gain(a, b, effect)
        assert all(value < cut for cut in cuts)
        assert (8 * value - 1) ** 2 < 21 or 8 * value < 1
    with pytest.raises(ValueError):
        cs.joint_cut(F(9, 2))
    with pytest.raises(ValueError):
        cs.joint_cut(F(-5))


def test_malformed_inputs():
    with pytest.raises(ValueError):
        cs.conjugate_pair(F(1, 2), F(-1, 2))
    with pytest.raises(ValueError):
        cs.conjugate_pair(F(4, 5), F(4, 5))
    with pytest.raises(TypeError):
        cs.conjugate_pair(0.5, F(1, 2))
    with pytest.raises(TypeError):
        cs.majority_value(True)
    with pytest.raises(ValueError):
        cs.partial_transpose(cm.identity(8), 3)
    with pytest.raises(TypeError):
        cs.partial_transpose(cm.identity(8), True)
    with pytest.raises(ValueError):
        cs.partial_transpose(cm.identity(3), 0)
    with pytest.raises(ValueError):
        cs.is_ppt(cm.identity(6))
    with pytest.raises(TypeError):
        cs.y_vector((0, 1, 1))
    with pytest.raises(ValueError):
        cs.tree_effect(cs.MAJORITY, 2)
    with pytest.raises(ValueError):
        cs.tree_effect((g(F(1, 2)), F(1), F(0)), 1)
    with pytest.raises(ValueError):
        cs.tree_effect((g(1), F(3, 2), F(0)), 1)
    with pytest.raises(TypeError):
        cs.tree_gain(g(1), g(0), (g(1), 0.5, F(0)), 1)
    with pytest.raises(ValueError):
        cs.best_tree(g(1), g(0), 1, [])
    with pytest.raises(ValueError):
        cs.best_tree(g(1), g(0), 1, [g(F(1, 2))])
    with pytest.raises(ValueError):
        cs.product_povm([])
    with pytest.raises(ValueError):
        cs.product_povm([[(F(1), (g(1), g(1)))]])
    with pytest.raises(ValueError):
        cs.certificate_sum([])
    with pytest.raises(TypeError):
        cs.certificate_sum([(1, F(1), None, (g(1), g(0)))])
    with pytest.raises(ValueError):
        cs.apply(cm.identity(2), (g(1),))
