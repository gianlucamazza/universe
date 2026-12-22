from fractions import Fraction as F
from itertools import product
from random import Random

import pytest

from universe.shapley_readers import (
    Table,
    copies_and_independent_table,
    copies_table,
    dividends,
    game,
    marginal,
    parity_pair_table,
    shapley_by_dividends,
    shapley_by_last_arrival,
    shapley_by_orders,
    subsets,
)
from universe.triple_readers import parity_table

A2, B2 = F(16, 25), F(9, 25)
INFO = F(49, 625)


def _random_table(rng: Random, n: int) -> Table:
    """Normalized rational branch laws on n bits, with some zero masses."""
    words = list(product((0, 1), repeat=n))
    while True:
        p = [rng.choice((0, 0, 1, 2, 3, 5)) for _ in words]
        q = [rng.choice((0, 0, 1, 2, 3, 5)) for _ in words]
        if sum(p) and sum(q):
            break
    return {
        w: (F(a, sum(p)), F(b, sum(q))) for w, a, b in zip(words, p, q, strict=True)
    }


def _tables() -> list[tuple[int, Table]]:
    rng = Random(20261222)
    return [(n, _random_table(rng, n)) for n in (1, 2, 3, 4) for _ in range(12)]


def test_three_formulas_agree_and_are_efficient():
    for n, table in _tables():
        v = game(table)
        by_orders = shapley_by_orders(v, n)
        assert by_orders == shapley_by_dividends(v, n)
        assert by_orders == shapley_by_last_arrival(v, n)
        assert sum(by_orders) == v(frozenset(range(n)))
        assert v(frozenset()) == 0


def test_information_is_monotone_so_values_are_nonnegative():
    for n, table in _tables():
        v = game(table)
        everyone = frozenset(range(n))
        for s in subsets(everyone):
            assert all(v(t) <= v(s) for t in subsets(s))
        assert all(x >= 0 for x in shapley_by_orders(v, n))


def test_mobius_inversion():
    for n, table in _tables():
        v = game(table)
        d = dividends(v, n)
        for s in subsets(frozenset(range(n))):
            assert sum(d[t] for t in subsets(s)) == v(s)


def test_exchangeable_readers_have_equal_values():
    rng = Random(7)
    for n in (2, 3, 4):
        raw = _random_table(rng, n)
        table = {}
        for w, (p, q) in raw.items():
            swapped = (w[1], w[0], *w[2:])
            table[w] = ((p + raw[swapped][0]) / 2, (q + raw[swapped][1]) / 2)
        values = shapley_by_orders(game(table), n)
        assert values[0] == values[1]


def test_null_reader_gets_zero_but_a_copy_does_not():
    rng = Random(11)
    for n in (1, 2, 3):
        raw = _random_table(rng, n)
        # An extra reader independent of everything, with the same law in both branches.
        coin = {
            (*w, c): (p * F(1 + c, 3), q * F(1 + c, 3))
            for w, (p, q) in raw.items()
            for c in (0, 1)
        }
        assert shapley_by_orders(game(coin), n + 1)[n] == 0
        assert shapley_by_orders(game(coin), n + 1)[:n] == shapley_by_orders(
            game(raw), n
        )
    # A copy never adds information after the original, yet it is not null:
    # the two share what the original had.
    copy = {(*w, w[0]): pq for w, pq in parity_table(F(9, 25)).items()}
    v = game(copy)
    assert v(frozenset({0, 3})) == v(frozenset({0}))
    values = shapley_by_orders(v, 4)
    assert values[0] == values[3] > 0
    assert sum(values) == 1


def test_copies_and_parity_same_value_opposite_dividend():
    copies = game(copies_table(A2, B2))
    parity = game(parity_pair_table(A2, B2))
    both = frozenset({0, 1})
    assert copies(both) == parity(both) == INFO
    assert [copies(frozenset({i})) for i in (0, 1)] == [INFO, INFO]
    assert [parity(frozenset({i})) for i in (0, 1)] == [0, 0]
    assert shapley_by_orders(copies, 2) == [INFO / 2, INFO / 2]
    assert shapley_by_orders(parity, 2) == [INFO / 2, INFO / 2]
    assert dividends(copies, 2)[both] == -INFO
    assert dividends(parity, 2)[both] == INFO


def test_perfect_copies_and_perfect_parity():
    copies = game(copies_table(F(1), F(0)))
    parity = game(parity_pair_table(F(1), F(0)))
    both = frozenset({0, 1})
    assert shapley_by_orders(copies, 2) == shapley_by_orders(parity, 2)
    assert dividends(copies, 2)[both] == -1
    assert dividends(parity, 2)[both] == 1


def test_three_correlated_readers():
    v = game(parity_table(F(9, 25)))
    d = dividends(v, 3)
    assert all(v(frozenset({i})) == INFO for i in range(3))
    pairs = [frozenset(p) for p in ((0, 1), (0, 2), (1, 2))]
    assert all(v(p) == F(49, 400) for p in pairs)
    assert v(frozenset(range(3))) == 1
    assert all(d[p] == F(-343, 10000) for p in pairs)
    assert d[frozenset(range(3))] == F(8677, 10000)
    assert shapley_by_orders(v, 3) == [F(1, 3)] * 3


def test_two_copies_and_an_independent_reader():
    v = game(copies_and_independent_table(F(9, 25)))
    d = dividends(v, 3)
    assert v(frozenset({0, 1})) == INFO
    assert v(frozenset({0, 2})) == v(frozenset(range(3))) == F(49, 337)
    assert d[frozenset({0, 1})] == -INFO
    assert d[frozenset({0, 2})] == d[frozenset({1, 2})] == F(-2401, 210625)
    # A positive third-order dividend with no synergy: only inclusion-exclusion.
    assert d[frozenset(range(3))] == F(2401, 210625)
    assert shapley_by_orders(v, 3) == [
        F(23569, 631875),
        F(23569, 631875),
        F(44737, 631875),
    ]


def test_marginal_rejects_bad_input():
    with pytest.raises(ValueError):
        marginal({(0,): (F(1), F(1)), (0, 1): (F(0), F(0))}, frozenset())
    with pytest.raises(ValueError):
        marginal(copies_table(A2, B2), frozenset({2}))
