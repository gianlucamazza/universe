from fractions import Fraction as F

import pytest


def test_perfect_and_blind_records():
    from universe.observer_information import information

    assert information({0: (F(1), F(0)), 1: (F(0), F(1))}) == 1
    assert information({0: (F(1, 2), F(1, 2)), 1: (F(1, 2), F(1, 2))}) == 0
    noisy = {0: (F(16, 25), F(9, 25)), 1: (F(9, 25), F(16, 25))}
    assert information(noisy) == F(49, 625)


def test_parity_synergy_and_duplicate_redundancy():
    from universe.observer_information import contribution

    parity = {
        (x, y): (F(1, 2), F(0)) if x == y else (F(0), F(1, 2))
        for x in range(2)
        for y in range(2)
    }
    copies = {(0, 0): (F(1), F(0)), (1, 1): (F(0), F(1))}
    assert contribution(parity) == 1
    assert contribution(copies) == 0


def test_reject_negative_and_unnormalized_branches():
    from universe.observer_information import information

    with pytest.raises(ValueError):
        information({0: (F(-1), F(1)), 1: (F(2), F(0))})
    with pytest.raises(ValueError):
        information({0: (F(1), F(0))})


def test_visibility_complementarity_saturates_for_symmetric_reader():
    from universe.interference import overlap
    from universe.observer_information import information
    from universe.readers import joint_table
    from universe.ring import g, norm_sq

    u = [g(F(4, 5)), g(F(3, 5))]
    v = [g(F(3, 5)), g(F(4, 5))]
    assert norm_sq(overlap(u, v)) == F(576, 625)
    assert norm_sq(overlap(u, v)) + information(joint_table(u, v, [1])) == 1


def test_zero_increment_agrees_with_existing_likelihood_ratio_test():
    from itertools import product

    from universe.observer_information import contribution
    from universe.readers import informative

    tables = [w for w in product(range(4), repeat=4) if sum(w) == 3]
    for p, q in product(tables, repeat=2):
        table = {
            (i // 2, i % 2): (F(a, 3), F(b, 3))
            for i, (a, b) in enumerate(zip(p, q, strict=True))
        }
        extra = contribution(table)
        assert 0 <= extra <= 1
        assert (extra > 0) == informative(table)
