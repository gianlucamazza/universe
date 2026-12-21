from fractions import Fraction as F
from itertools import product

import pytest

from universe.effects import diagonal_weight
from universe.epistemology import born
from universe.ontology import State
from universe.ring import Ring, g


def test_additive_on_admissible_sums():
    grid = [F(i, 4) for i in range(5)]
    for p in [F(0), F(9, 25), F(1)]:
        for x, y, u, v in product(grid, repeat=4):
            if x + u <= 1 and y + v <= 1:
                assert diagonal_weight(p, x + u, y + v) == diagonal_weight(
                    p, x, y
                ) + diagonal_weight(p, u, v)


def test_reference_calibration_matches_state():
    ring = Ring(())
    state = State((ring.constant(g(F(3, 5))), ring.constant(g(0, -F(4, 5)))))
    p, q = (weight.evaluate({}).re for weight in born(state))
    assert p == F(9, 25)
    for x, y in product([F(0), F(1, 7), F(4, 9), F(1)], repeat=2):
        assert diagonal_weight(p, x, y) == x * p + y * q


def test_normalization_leaves_projector_free():
    zero, one = F(0), F(1)
    assert diagonal_weight(zero, one, one) == diagonal_weight(one, one, one) == 1
    assert diagonal_weight(zero, one, zero) != diagonal_weight(one, one, zero)


def test_reject_out_of_range_or_inexact():
    for args in [(F(-1), F(0), F(0)), (F(0), F(3, 2), F(0)), (F(1), F(0), F(2))]:
        with pytest.raises(ValueError):
            diagonal_weight(*args)
    with pytest.raises(TypeError):
        diagonal_weight(0.5, F(1), F(0))
