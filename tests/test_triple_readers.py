from fractions import Fraction as F

import pytest

from universe.interference import error, overlap
from universe.observer_information import information
from universe.readers import affinity, joint_table
from universe.ring import g
from universe.sampling import adaptive_law, error_weight, mean
from universe.triple_readers import parity_state, parity_table


def test_all_small_rational_errors():
    for den in range(1, 101):
        for num in range(den // 2 + 1):
            e = F(num, den)
            table = parity_table(e)
            assert len(table) == 8
            assert sum(p for p, _ in table.values()) == 1
            assert sum(q for _, q in table.values()) == 1
            assert all(p >= 0 and q >= 0 and p * q == 0 for p, q in table.values())
            assert all(
                p == table[tuple(1 - bit for bit in w)][1]
                for w, (p, _) in table.items()
            )
            for i in range(3):
                assert sum(p for w, (p, _) in table.items() if w[i]) == e
                assert sum(q for w, (_, q) in table.items() if not w[i]) == e
            assert affinity(table) == (F(0), F(0))
            assert information(table) == 1


@pytest.mark.parametrize("e", [F(0), F(1, 100), F(1, 6), F(1, 3), F(9, 25), F(1, 2)])
@pytest.mark.parametrize("readers", [3, 4, 6])
def test_exact_normalized_state(e, readers):
    u, v = parity_state(e, readers)
    assert overlap(u, v) == g()
    table = parity_table(e, readers)
    masks = [1 << i for i in range(readers)]
    actual = joint_table(u, v, masks)
    canonical = {
        tuple(int(bool(z)) for z in key): masses for key, masses in actual.items()
    }
    for key, masses in canonical.items():
        assert masses == table.get(key, (0, 0))
    assert affinity(actual) == (F(0), F(0))
    assert information(actual) == 1
    assert error(u, v, (1 << readers) - 1) == 0
    for i, mask in enumerate(masks):
        assert error(u, v, mask) == e
        assert sum(p for w, (p, _) in table.items() if w[i]) == e
        assert sum(q for w, (_, q) in table.items() if not w[i]) == e


def test_adaptive_phase_identification_is_impossible():
    u, v = parity_state(F(9, 25))
    gain = overlap(u, v)

    def outcomes(z):
        return adaptive_law(lambda h: mean(g(0, 1) if sum(h) % 2 else g(1), gain, z), 5)

    p, q = outcomes(g(1)), outcomes(g(0, 1))
    assert p == q
    assert error_weight(p, q) == 1


@pytest.mark.parametrize("e", [F(-1, 100), F(51, 100)])
def test_bad_errors(e):
    with pytest.raises(ValueError):
        parity_table(e)


@pytest.mark.parametrize("e", [0.0, False, "1/2"])
def test_inexact_errors(e):
    with pytest.raises(TypeError):
        parity_table(e)


@pytest.mark.parametrize("readers", [0, 1, 2, 3.5, True])
def test_bad_readers(readers):
    with pytest.raises(ValueError):
        parity_table(F(9, 25), readers)


def test_same_error_extremes_and_need_for_three_observations():
    e = F(9, 25)
    table = parity_table(e)
    copied = {(0, 0, 0): (1 - e, e), (1, 1, 1): (e, 1 - e)}
    assert affinity(copied) == (F(24, 25), F(24, 25))
    assert affinity(table) == (0, 0)
    for remaining in [(0, 1), (0, 2), (1, 2)]:
        marginal = {}
        for word, (p, q) in table.items():
            key = tuple(word[i] for i in remaining)
            old_p, old_q = marginal.get(key, (0, 0))
            marginal[key] = (old_p + p, old_q + q)
        assert all(p > 0 and q > 0 for p, q in marginal.values())
        assert affinity(marginal)[0] > 0
