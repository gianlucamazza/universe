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


def tensor(a, b):
    return tuple(x * y for y in b for x in a)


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


def test_three_tables_with_the_same_single_readings():
    noisy, flipped = (g(F(4, 5)), g(F(3, 5))), (g(F(3, 5)), g(F(4, 5)))
    copy = (STATES[0], (g(F(3, 5)), ZERO, ZERO, g(F(4, 5))))
    independent = tensor(noisy, noisy), tensor(flipped, flipped)
    # Terzo bit non letto: 7/25 = |(2+i)/5|² + |(1+i)/5|².
    a, b, c = g(F(2, 5), F(1, 5)), g(F(1, 5), F(1, 5)), g(F(3, 5))
    never_both = (
        (a, c, c, ZERO, b, ZERO, ZERO, ZERO),
        (ZERO, c, c, a, ZERO, ZERO, ZERO, b),
    )
    values = []
    for u, v in (copy, independent, never_both):
        assert error(u, v, 1) == error(u, v, 2) == F(9, 25)
        low, high = affinity(joint_table(u, v, (1, 2)))
        assert low == high
        assert weight(overlap(u, v)) == high**2  # Il limite è raggiunto.
        values.append(high**2)
    assert values == [F(576, 625), F(576, 625) ** 2, F(324, 625)]


def test_parity_has_no_individual_but_full_joint_information():
    h = g(F(1, 2), F(1, 2))
    u, v = (h, ZERO, ZERO, h), (ZERO, h, h, ZERO)
    assert affinity(joint_table(u, v, (1,))) == (1, 1)
    assert affinity(joint_table(u, v, (2,))) == (1, 1)
    assert affinity(joint_table(u, v, (1, 2))) == (0, 0)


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
