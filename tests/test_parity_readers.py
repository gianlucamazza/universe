"""Noisy parity with fixed marginals for any number of readers.

Mirrors `Universe.ParityReaders`. The joint error is compared with the Bayes
error, computed word by word, and for three readers with every decoder.
"""

from fractions import Fraction as F
from itertools import product

import pytest

from universe.decoder_robustness import (
    bayes_error,
    decoder_error,
    noisy_parity_table,
)
from universe.observer_information import information
from universe.parity_readers import (
    base_error,
    base_law,
    base_table,
    copy_law,
    joint_decoder,
    opposite_parities,
    parity,
    parity_table,
    polarized_wrong_mass,
    reader_errors,
)

GRID = [F(0), F(1, 100), F(1, 5), F(9, 25), F(1, 2)]


@pytest.mark.parametrize("n", [1, 3, 5, 7])
def test_base_law_is_a_law_on_its_parity_class(n):
    """`Universe.ParityReaders.base_sum`, `base_nonneg`, `base_off`."""
    for a in [F(0), F(1, 7), F(9, 25), F(1, 2)]:
        for label in (0, 1):
            law = base_law(n, a, label)
            assert len(law) == 1 << n
            assert sum(law.values()) == 1
            assert all(mass >= 0 for mass in law.values())
            assert all(mass == 0 for w, mass in law.items() if parity(w) != label)


@pytest.mark.parametrize("n", [3, 5, 7])
def test_base_marginals_and_perfect_parity(n):
    """`Universe.ParityReaders.base_single` and `base_parity`."""
    for a in [F(0), F(1, 7), F(9, 25), F(1, 2)]:
        table = base_table(n, a)
        assert reader_errors(table) == [a] * n
        assert decoder_error(table, lambda w: bool(parity(w))) == 0
        assert bayes_error(table) == 0
        assert information(table) == 1


def test_one_reader_is_the_exception():
    """With one reader the class has one word and the reader never errs."""
    low, high = base_law(1, F(1, 3), 0), base_law(1, F(1, 3), 1)
    table = {w: (low[w], high[w]) for w in [(0,), (1,)]}
    assert reader_errors(table) == [F(0)]


def test_three_readers_are_the_earlier_family():
    """For ``n = 3`` the laws are those of `Universe.RedundancyCount.base`."""
    for e, delta in product(GRID, repeat=2):
        if delta <= e:
            assert parity_table(3, e, delta) == noisy_parity_table(e, delta)


@pytest.mark.parametrize("n", [3, 4, 5, 6, 7, 8])
def test_fixed_marginals(n):
    """`Universe.ParityReaders.fixed_marginal_parity_readers`."""
    for e, delta in product(GRID, repeat=2):
        if delta > e:
            with pytest.raises(ValueError):
                parity_table(n, e, delta)
            continue
        table = parity_table(n, e, delta)
        assert len(table) == 1 << n
        assert sum(p for p, _ in table.values()) == 1
        assert sum(q for _, q in table.values()) == 1
        assert all(p >= 0 and q >= 0 for p, q in table.values())
        assert reader_errors(table) == [e] * n
        joint = decoder_error(table, lambda w: joint_decoder(n, w))
        # The Bayes error is an independent oracle: the least mass word by word.
        assert joint == bayes_error(table) == delta
        assert information(table) == (1 - 2 * delta) ** 2
    # Endpoints: a perfect joint decoder, and no information at all.
    perfect = parity_table(n, F(9, 25), F(0))
    assert bayes_error(perfect) == 0 and information(perfect) == 1
    blind = parity_table(n, F(1, 2), F(1, 2))
    assert bayes_error(blind) == F(1, 2) and information(blind) == 0


def test_every_decoder_on_three_readers():
    """No decoder beats the joint parity: all 256 of them."""
    words = list(product((0, 1), repeat=3))
    for e, delta in [(F(9, 25), F(1, 100)), (F(1, 5), F(1, 5)), (F(1, 2), F(0))]:
        table = parity_table(3, e, delta)
        best = None
        for choice in product((0, 1), repeat=8):
            accept = {w for w, c in zip(words, choice, strict=True) if c}
            error = decoder_error(table, accept.__contains__)
            best = error if best is None else min(best, error)
        assert best == delta


def test_five_readers_point():
    """`Universe.ParityReaders.five_readers_point`."""
    a = base_error(F(9, 25), F(1, 100))
    assert (1 - 2 * F(1, 100)) * a == F(9, 25) - F(1, 100)
    table = parity_table(5, F(9, 25), F(1, 100))
    assert reader_errors(table) == [F(9, 25)] * 5
    assert decoder_error(table, lambda w: bool(parity(w))) == F(1, 100)
    assert information(table) == F(49, 50) ** 2


def test_even_readers_copy_the_first_bit():
    """`Universe.ParityReaders.copy`: the first two bits always agree."""
    table = parity_table(4, F(9, 25), F(1, 100))
    assert all(p == q == 0 for w, (p, q) in table.items() if w[0] != w[1])
    # The parity of all four bits is not the joint decoder: it is blind.
    assert decoder_error(table, lambda w: bool(parity(w))) != F(1, 100)
    law = base_law(3, F(1, 4), 1)
    assert sum(copy_law(law).values()) == 1


def laws_on_parity_classes(n, steps):
    """Every pair of laws with masses in multiples of ``1/steps``, the first
    on even words and the second on odd words."""
    words = list(product((0, 1), repeat=n))
    even = [w for w in words if parity(w) == 0]
    odd = [w for w in words if parity(w) == 1]

    def compositions(total, parts):
        if parts == 1:
            yield (total,)
            return
        for first in range(total + 1):
            for rest in compositions(total - first, parts - 1):
                yield (first, *rest)

    for ps in compositions(steps, len(even)):
        for qs in compositions(steps, len(odd)):
            table = {w: (F(0), F(0)) for w in words}
            for w, k in zip(even, ps, strict=True):
                table[w] = (F(k, steps), F(0))
            for w, k in zip(odd, qs, strict=True):
                table[w] = (F(0), F(k, steps))
            yield table


@pytest.mark.parametrize("n,steps", [(2, 4), (4, 1)])
def test_even_parity_obstruction_exhaustive(n, steps):
    """`Universe.ParityReaders.even_parity_obstruction` on every law of a grid
    and every polarity; the bound is attained."""
    least = None
    for table in laws_on_parity_classes(n, steps):
        assert opposite_parities(table)
        for polarity in product((0, 1), repeat=n):
            total = polarized_wrong_mass(table, polarity)
            assert total >= 1
            least = total if least is None else min(least, total)
    assert least == 1


def test_odd_parity_has_no_obstruction():
    """With an odd number of readers all the errors can vanish together."""
    table = base_table(3, F(0))
    assert opposite_parities(table)
    assert polarized_wrong_mass(table, (0, 0, 0)) == 0
    # On two readers the least sum is one: errors 1/4 each at best.
    two = {
        (0, 0): (F(1), F(0)),
        (1, 1): (F(0), F(0)),
        (0, 1): (F(0), F(1, 2)),
        (1, 0): (F(0), F(1, 2)),
    }
    assert opposite_parities(two)
    assert polarized_wrong_mass(two, (0, 0)) == 1
    assert reader_errors(two) == [F(1, 4), F(1, 4)]


def test_invalid_input():
    with pytest.raises(ValueError):
        base_law(4, F(1, 4), 0)
    with pytest.raises(ValueError):
        base_law(3, F(3, 5), 0)
    with pytest.raises(ValueError):
        base_law(3, F(1, 4), 2)
    with pytest.raises(TypeError):
        base_law(3, 0.25, 0)
    with pytest.raises(TypeError):
        base_law(True, F(1, 4), 0)
    with pytest.raises(ValueError):
        parity_table(2, F(1, 4), F(0))
    with pytest.raises(ValueError):
        base_error(F(1, 4), F(1, 2))
    with pytest.raises(ValueError):
        joint_decoder(3, (0, 1))
    with pytest.raises(ValueError):
        polarized_wrong_mass(base_table(3, F(0)), (0, 1))
