from fractions import Fraction as F
from itertools import product

import pytest

from universe.interference import error, overlap
from universe.observer_information import information
from universe.readers import affinity, joint_table
from universe.ring import g
from universe.unequal_readers import (
    maximum_squared,
    maximum_table,
    zero_state,
    zero_table,
)


def check_marginals(table, errors):
    assert len(table) == 2 ** len(errors)
    assert sum(p for p, _ in table.values()) == 1
    assert sum(q for _, q in table.values()) == 1
    for word, (p, q) in table.items():
        assert p >= 0 and q >= 0
        assert p == table[tuple(1 - bit for bit in word)][1]
    for i, e in enumerate(errors):
        assert sum(p for w, (p, _) in table.items() if w[i]) == e
        assert sum(q for w, (_, q) in table.items() if not w[i]) == e


def check_zero(errors):
    table = zero_table(errors)
    check_marginals(table, errors)
    assert all(p * q == 0 for p, q in table.values())
    assert sum(min(p, q) for p, q in table.values()) == 0
    assert affinity(table) == (0, 0)
    assert information(table) == 1


def check_maximum(errors):
    table = maximum_table(errors)
    check_marginals(table, errors)
    e = min(errors)
    anchor = errors.index(e)
    # Certify branch-independent conditional output in each anchor fiber.
    # This proves equality in the affinity data-processing inequality even
    # when the actual square root of e(1-e) is irrational.
    for word, (p, q) in table.items():
        p_anchor = e if word[anchor] else 1 - e
        q_anchor = 1 - p_anchor
        assert p * q_anchor == q * p_anchor
    assert maximum_squared(errors) == 4 * e * (1 - e)
    assert information(table) == (1 - 2 * e) ** 2


def test_exact_grid():
    for den in range(1, 13):
        for errors in product([F(n, den) for n in range(den // 2 + 1)], repeat=3):
            check_zero(errors)
            check_maximum(errors)


@pytest.mark.parametrize(
    "errors",
    [
        (F(1, 2), 0, F(1, 2), F(1, 3)),
        (F(1, 5), F(1, 2), F(1, 9), F(1, 5), F(2, 7)),
        (F(1, 2),) * 6,
        (F(1, 9), F(2, 9), F(1, 3), F(1, 10), F(1, 2)),
    ],
)
def test_extra_readers(errors):
    check_zero(errors)
    check_maximum(errors)


@pytest.mark.parametrize(
    "errors", [(0,), (F(1, 3),), (F(1, 2), F(1, 2)), (F(1, 4), F(1, 3))]
)
def test_maximum_small_dimensions(errors):
    check_maximum(errors)


@pytest.mark.parametrize(
    "errors",
    [
        (F(1, 5), F(1, 4), F(1, 3)),
        (F(1, 2), F(1, 8), F(1, 8)),
        (F(1, 4), F(1, 4), F(1, 4), F(1, 8)),
        (0, F(1, 2), F(1, 3)),
    ],
)
def test_exact_states(errors):
    u, v = zero_state(errors)
    assert overlap(u, v) == g()
    table = joint_table(u, v, [1 << i for i in range(len(errors))])
    canonical = {
        tuple(int(bool(z)) for z in key): masses for key, masses in table.items()
    }
    assert canonical == zero_table(errors)
    for i, e in enumerate(errors):
        assert error(u, v, 1 << i) == e
    assert error(u, v, (1 << len(errors)) - 1) == 0


@pytest.mark.parametrize("fn", [zero_table, maximum_table, maximum_squared])
@pytest.mark.parametrize(
    "bad,exc",
    [
        ((0, 0, F(3, 5)), ValueError),
        ((0, 0, F(-1, 3)), ValueError),
        ((0, 0, 0.1), TypeError),
        ((0, True, 0), TypeError),
        ((), ValueError),
    ],
)
def test_bad_input(fn, bad, exc):
    with pytest.raises(exc):
        fn(bad)


def test_too_few_for_zero():
    with pytest.raises(ValueError):
        zero_table((F(1, 2), F(1, 2)))


def test_mixed_grid():
    from universe.unequal_readers import mixed_table

    for den in range(1, 9):
        for errors in product([F(n, den) for n in range(den // 2 + 1)], repeat=3):
            for d in [F(n, den) for n in range(int(min(errors) * den) + 1)]:
                table = mixed_table(errors, d)
                check_marginals(table, errors)
                assert sum(min(p, q) for p, q in table.values()) == 2 * d
                assert information(table) == (1 - 2 * d) ** 2
                lo, hi = affinity(table)
                assert lo * lo <= 4 * d * (1 - d) <= hi * hi


def test_mixed_extra_and_invalid():
    from universe.unequal_readers import mixed_table

    errors = (F(1, 3), F(1, 4), F(1, 2), F(1, 5), F(1, 6))
    for d in (F(0), F(1, 12), F(1, 6)):
        table = mixed_table(errors, d)
        check_marginals(table, errors)
        assert sum(min(p, q) for p, q in table.values()) == 2 * d
        assert information(table) == (1 - 2 * d) ** 2
    for d in (F(-1, 6), F(1, 5)):
        with pytest.raises(ValueError):
            mixed_table(errors, d)
    with pytest.raises(TypeError):
        mixed_table(errors, 0.1)


def test_two_reader_corners():
    from universe.unequal_readers import two_reader_minimum_table

    for den in range(1, 13):
        for es in product([F(n, den) for n in range(den // 2 + 1)], repeat=2):
            a, b = es
            table = two_reader_minimum_table(es)
            for i, e in enumerate(es):
                assert sum(p for w, (p, _) in table.items() if w[i]) == e
                assert sum(q for w, (_, q) in table.items() if not w[i]) == e
            assert (
                sum(p for p, _ in table.values())
                == sum(q for _, q in table.values())
                == 1
            )
            lo, hi = affinity(table)
            for t, u in product((F(0), min(es)), repeat=2):
                p = (1 - a - b + t, b - t, a - t, t)
                q = (u, a - u, b - u, 1 - a - b + u)
                corner = dict(
                    zip(product((0, 1), repeat=2), zip(p, q, strict=True), strict=True)
                )
                _, bound = affinity(corner)
                assert lo <= bound
                assert hi - lo <= F(4, 10**30)


def test_two_reader_interior():
    """Enumerate interior rational laws, not only the four candidate vertices."""
    from universe.unequal_readers import two_reader_minimum_table

    for den in range(1, 11):
        for a, b in product([F(n, den) for n in range(den // 2 + 1)], repeat=2):
            lo, _ = affinity(two_reader_minimum_table((a, b)))
            correlations = [F(n, den) for n in range(int(min(a, b) * den) + 1)]
            for t, u in product(correlations, repeat=2):
                p = (1 - a - b + t, b - t, a - t, t)
                q = (u, a - u, b - u, 1 - a - b + u)
                law = dict(
                    zip(product((0, 1), repeat=2), zip(p, q, strict=True), strict=True)
                )
                assert all(x >= 0 and y >= 0 for x, y in law.values())
                assert (
                    sum(x for x, _ in law.values())
                    == sum(y for _, y in law.values())
                    == 1
                )
                _, hi = affinity(law)
                assert lo <= hi
