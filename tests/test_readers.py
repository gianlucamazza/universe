from fractions import Fraction as F
from itertools import product

import pytest

from universe.interference import error, overlap, weight
from universe.readers import affinity, joint_table
from universe.ring import g

ZERO = g()
# Vettori razionali normalizzati su quattro parole.
STATES = [
    (g(F(4, 5)), ZERO, ZERO, g(F(3, 5))),
    (g(F(3, 5)), ZERO, ZERO, g(0, F(4, 5))),
    (g(F(1, 2)), g(F(1, 2)), g(0, F(1, 2)), g(F(-1, 2))),
    (g(F(2, 3)), g(F(1, 3)), ZERO, g(0, F(2, 3))),
    (ZERO, g(F(2, 3)), g(F(2, 3)), g(F(1, 3))),
]


def test_joint_bound_dominates_every_gain_and_beats_single_readers():
    for u, v in product(STATES, repeat=2):
        gain = weight(overlap(u, v))
        low, high = affinity(joint_table(u, v, (1, 2)))
        assert gain <= high**2
        for mask in (1, 2):
            single = affinity(joint_table(u, v, (mask,)))
            assert low <= single[1]
            e = error(u, v, mask)
            assert single[0] ** 2 <= 4 * e * (1 - e)


def test_no_accessible_gate_beats_the_hidden_readers():
    # Bit 0 accessibile, bit 1 nascosto: la porta non sposta le masse nascoste.
    x, y = g(F(3, 5)), g(0, F(4, 5))
    gates = [
        ((g(1), ZERO), (ZERO, g(0, -1))),
        ((ZERO, g(1)), (g(1), ZERO)),
        ((x, y), (y, x)),
    ]
    for u, v, w in product(STATES, STATES, gates):
        moved = tuple(
            w[i & 1][0] * v[i & 2] + w[i & 1][1] * v[(i & 2) | 1] for i in range(4)
        )
        table = joint_table(u, v, (2,))
        assert joint_table(u, moved, (2,)) == table
        assert weight(overlap(u, moved)) <= affinity(table)[1] ** 2


def test_equality_needs_aligned_phases():
    u, v = STATES[0], (g(F(3, 5)), ZERO, ZERO, g(0, F(4, 5)))
    high = affinity(joint_table(u, v, (3,)))[1]
    assert weight(overlap(u, v)) == F(288, 625) < high**2 == F(576, 625)
    aligned = (v[0], ZERO, ZERO, v[3] * g(0, -1))
    assert weight(overlap(u, aligned)) == high**2


def test_reject_invalid_inputs():
    with pytest.raises(ValueError):
        joint_table(STATES[0], STATES[1], (4,))
    with pytest.raises(ValueError):
        affinity({0: (F(1), F(1))}, 0)
    with pytest.raises(ValueError):
        affinity({0: (F(-1), F(1))})
