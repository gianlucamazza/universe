"""An even number of readers and the parity of all the bits.

Mirrors `Universe.EvenReaders`. The errors are recomputed with the generic
decoder and Bayes errors, and the obstruction is checked by enumeration of
every pair of laws on a grid and on random laws built to make the parity
optimal. The floor is compared with the least equal error found by
enumerating the symmetric laws, with the wrong masses summed word by word.
"""

import random
from fractions import Fraction as F
from itertools import product

import pytest

from universe.decoder_robustness import bayes_error, decoder_error
from universe.even_readers import (
    base_table,
    compatible,
    even_table,
    floor,
    hole,
    parity_optimal,
    tally,
)
from universe.observer_information import information
from universe.parity_readers import (
    opposite_parities,
    parity,
    parity_table,
    polarized_wrong_mass,
    reader_errors,
)

TINY = F(1, 10**6)
DELTAS = [F(0), F(1, 100), F(1, 5), F(2, 5), F(1, 2)]


def parity_error(table):
    return decoder_error(table, lambda w: bool(parity(w)))


@pytest.mark.parametrize("n", [2, 4, 6, 8])
def test_base_laws(n):
    """`Universe.EvenReaders.witness_single`, `witness_parity`, `hole_parity`."""
    for j in range(n):
        assert len(hole(n, j)) == n and parity(hole(n, j)) == 1
        assert [i for i in range(n) if hole(n, j)[i] == 0] == [j]
    for lam in (F(0), F(1, 3), F(1)):
        table = base_table(n, lam)
        assert opposite_parities(table)
        assert parity_error(table) == 0 == bayes_error(table)
        assert reader_errors(table) == [(lam + F(1, n)) / 2] * n
        assert information(table) == 1


@pytest.mark.parametrize("n", [2, 4, 6, 8])
def test_fixed_marginals_with_the_parity_of_all_bits(n):
    """`Universe.EvenReaders.noisy_parity_even_all`."""
    for delta in DELTAS:
        least = floor(n, delta)
        # At the floor the witness meets the obstruction with equality; the
        # wrong masses are summed over the table, reader by reader.
        tight = even_table(n, least, delta)
        assert parity_optimal(tight) and bayes_error(tight) == delta
        assert polarized_wrong_mass(tight, (0,) * n) == 1 + (n - 1) * 2 * delta
        for e in {least, (least + F(1, 2)) / 2, F(1, 2)}:
            table = even_table(n, e, delta)
            assert reader_errors(table) == [e] * n
            # The Bayes error, word by word, is the independent control.
            assert parity_error(table) == delta == bayes_error(table)
            assert parity_optimal(table)
            assert information(table) == (1 - 2 * delta) ** 2
            # The table is a witness for ``e``; with every bit flipped the
            # same table is a witness for ``1 - e``.
            flipped = [decoder_error(table, lambda w, i=i: not w[i]) for i in range(n)]
            assert flipped == [1 - e] * n
            assert compatible(n, e, delta) and compatible(n, 1 - e, delta)
            assert polarized_wrong_mass(table, (0,) * n) == 2 * n * e
            assert polarized_wrong_mass(table, (1,) * n) == 2 * n * (1 - e)
        if delta < F(1, 2):
            assert not compatible(n, least - TINY, delta)
            assert not compatible(n, 1 - least + TINY, delta)
            with pytest.raises(ValueError):
                even_table(n, least - TINY, delta)


def tables_on_grid(n, steps):
    """Every pair of laws on ``n`` bits with masses multiple of ``1/steps``."""
    words = list(product((0, 1), repeat=n))

    def compositions(total, parts):
        if parts == 1:
            yield (total,)
            return
        for first in range(total + 1):
            for rest in compositions(total - first, parts - 1):
                yield (first, *rest)

    laws = [[F(k, steps) for k in ks] for ks in compositions(steps, len(words))]
    for ps in laws:
        for qs in laws:
            yield dict(zip(words, zip(ps, qs, strict=True), strict=True))


def test_obstruction_exhaustive_on_two_readers():
    """`Universe.EvenReaders.even_optimal_obstruction` on every pair of laws
    of a grid and every polarity; the bound is attained, and the equal errors
    found are exactly those of `even_parity_errors_iff`."""
    n, attained, equal = 2, set(), set()
    for table in tables_on_grid(n, 4):
        if not parity_optimal(table):
            continue
        w = 2 * parity_error(table)
        assert parity_error(table) == bayes_error(table)
        for polarity in product((0, 1), repeat=n):
            total = polarized_wrong_mass(table, polarity)
            assert total == tally(table, polarity)
            assert total >= 1 + (n - 1) * w
            if total == 1 + (n - 1) * w:
                attained.add(w)
            errors = [
                decoder_error(table, lambda x, i=i, s=s: bool(x[i] ^ s))
                for i, s in enumerate(polarity)
            ]
            if len(set(errors)) == 1:
                assert compatible(n, errors[0], w / 2)
                equal.add((errors[0], w / 2))
    assert attained == {F(k, 4) for k in range(5)}
    # Every compatible pair is found when the joint error is on the grid of
    # the masses; the other witnesses need finer masses.
    grid = [F(k, 8) for k in range(9)]
    coarse = [F(0), F(1, 4), F(1, 2)]
    assert {(e, d) for e, d in equal if d in coarse} == {
        (e, d) for e in grid for d in coarse if compatible(n, e, d)
    }


def wrong_masses(table, n):
    """The wrong masses of the ``n`` readers, each deciding the second branch
    on its own bit, and of the parity of all the bits: summed word by word,
    with none of the package decoders."""
    readers, joint = [F(0)] * n, F(0)
    for word, (p, q) in table.items():
        for i in range(n):
            readers[i] += p if word[i] == 1 else q
        joint += p if sum(word) % 2 == 1 else q
    return readers, joint


def symmetric_tables(n, steps):
    """Every pair of laws on ``n`` bits that are invariant under the
    permutations of the bits, with the mass of each weight class a multiple
    of ``1/steps``."""
    words = list(product((0, 1), repeat=n))
    sizes = [sum(1 for w in words if sum(w) == k) for k in range(n + 1)]

    def compositions(total, parts):
        if parts == 1:
            yield (total,)
            return
        for first in range(total + 1):
            for rest in compositions(total - first, parts - 1):
                yield (first, *rest)

    classes = list(compositions(steps, n + 1))
    for ps in classes:
        for qs in classes:
            # The parity is optimal: Q <= P on even weights, P <= Q on odd.
            if any(
                (q > p) if k % 2 == 0 else (p > q)
                for k, (p, q) in enumerate(zip(ps, qs, strict=True))
            ):
                continue
            yield {
                w: (
                    F(ps[sum(w)], steps * sizes[sum(w)]),
                    F(qs[sum(w)], steps * sizes[sum(w)]),
                )
                for w in words
            }


@pytest.mark.parametrize("n,steps", [(2, 12), (4, 6)])
def test_floor_is_the_least_equal_error_by_enumeration(n, steps):
    """`Universe.EvenReaders.even_parity_errors_iff`, the necessity, without
    the formula on both sides. On the laws invariant under the permutations
    of the bits all the readers err alike; among those with the parity
    optimal, the least and the largest error found at each joint error are
    compared with `floor`, and no law lies outside."""
    least, largest, seen = {}, {}, 0
    for table in symmetric_tables(n, steps):
        readers, joint = wrong_masses(table, n)
        # Optimality, independently: the parity reaches the Bayes error.
        assert sum(min(p, q) for p, q in table.values()) == joint
        assert len(set(readers)) == 1
        e, delta = readers[0] / 2, joint / 2
        seen += 1
        # The obstruction itself, 1 + (n - 1) W <= n m, in wrong masses.
        assert 1 + (n - 1) * joint <= n * readers[0]
        assert 1 + (n - 1) * joint <= n * (2 - readers[0])
        assert compatible(n, e, delta) and compatible(n, 1 - e, delta)
        least[delta] = min(e, least.get(delta, e))
        largest[delta] = max(e, largest.get(delta, e))
    assert seen > 100
    # Every joint error of the grid is found, and the extremes are the floor.
    assert set(least) == {F(k, 2 * steps) for k in range(steps + 1)}
    for delta in least:
        assert least[delta] == floor(n, delta)
        assert largest[delta] == 1 - floor(n, delta)
    # Below the floor nothing was found, so `compatible` refuses rightly.
    for delta in least:
        if delta < F(1, 2):
            assert not compatible(n, least[delta] - TINY, delta)
            assert not compatible(n, largest[delta] + TINY, delta)


@pytest.mark.parametrize("n", [2, 4, 6])
def test_optimality_cannot_be_dropped(n):
    """Without optimality only ``1 - W`` is left: the parity errs with mass
    ``W`` and the readers' wrong masses sum to ``1 - W < 1 + (n - 1) W``."""
    if n == 2:
        for table in tables_on_grid(2, 4):
            w = 2 * parity_error(table)
            for polarity in product((0, 1), repeat=2):
                assert polarized_wrong_mass(table, polarity) >= 1 - w
    words = list(product((0, 1), repeat=n))
    for w in (F(1, 100), F(1, 4), F(1, 2), F(3, 4), F(1)):
        # P on 0..0; Q with mass W on 1..1 and (1 - W)/n on each word with a
        # single zero.
        table = {word: (F(0), F(0)) for word in words}
        table[(0,) * n] = (F(1), F(0))
        table[(1,) * n] = (F(0), w)
        for j in range(n):
            table[tuple(int(i != j) for i in range(n))] = (F(0), (1 - w) / n)
        readers, joint = wrong_masses(table, n)
        # Reader i errs only on the word whose zero is at i.
        assert readers == [(1 - w) / n] * n and joint == w
        assert sum(readers) == 1 - w < 1 + (n - 1) * w
        # The package agrees, and the parity is not optimal: the two laws
        # have disjoint supports.
        assert 2 * parity_error(table) == w
        assert polarized_wrong_mass(table, (0,) * n) == 1 - w
        assert not parity_optimal(table) and bayes_error(table) == 0
        assert sum(min(p, q) for p, q in table.values()) == 0 < joint


def random_optimal_table(rng, n):
    """Two random laws for which the parity of all the bits is optimal."""
    words = list(product((0, 1), repeat=n))
    high = {w: rng.randint(0, 5) for w in words}
    low = {w: rng.randint(0, high[w]) for w in words}
    p = {w: high[w] if parity(w) == 0 else low[w] for w in words}
    q = {w: low[w] if parity(w) == 0 else high[w] for w in words}
    total = max(sum(p.values()), sum(q.values()), 1)
    # Top up each law on its own parity class: the dominance is kept.
    p[(0,) * n] += total - sum(p.values())
    q[hole(n, 0)] += total - sum(q.values())
    return {w: (F(p[w], total), F(q[w], total)) for w in words}


@pytest.mark.parametrize("n", [2, 4, 6])
def test_obstruction_on_random_optimal_laws(n):
    rng = random.Random(8900 + n)
    for _ in range(40):
        table = random_optimal_table(rng, n)
        assert parity_optimal(table)
        w = 2 * parity_error(table)
        assert parity_error(table) == bayes_error(table)
        for _ in range(8):
            polarity = tuple(rng.randint(0, 1) for _ in range(n))
            total = polarized_wrong_mass(table, polarity)
            assert total == tally(table, polarity)
            assert total >= 1 + (n - 1) * w
            # The same sum word by word, with no package decoder, against the
            # floor: the mean error of the readers is never below it.
            explicit = sum(
                (p if word[i] ^ s else q)
                for word, (p, q) in table.items()
                for i, s in enumerate(polarity)
            )
            assert explicit == total
            assert explicit / (2 * n) >= floor(n, w / 2)
            # The floor against the errors of the single readers, computed
            # with the generic decoder: no reader set stays below it, none
            # above its mirror, and equal errors are compatible ones.
            errors = [
                decoder_error(table, lambda x, i=i, s=s: bool(x[i] ^ s))
                for i, s in enumerate(polarity)
            ]
            assert max(errors) >= floor(n, w / 2)
            assert min(errors) <= 1 - floor(n, w / 2)
            if len(set(errors)) == 1:
                assert compatible(n, errors[0], w / 2)


def test_odd_readers_have_no_floor():
    """With an odd number of readers every ``e >= delta`` is reached, below
    the even floor (`Universe.ParityReaders.fixed_marginal_parity_odd`)."""
    delta = F(1, 100)
    table = parity_table(5, delta, delta)
    assert reader_errors(table) == [delta] * 5
    assert floor(4, delta) == F(53, 400) > delta
    # `Universe.EvenReaders.four_readers_point`.
    assert compatible(4, F(53, 400), delta)
    assert not compatible(4, F(13, 100), delta)
    four = even_table(4, F(53, 400), delta)
    assert reader_errors(four) == [F(53, 400)] * 4 and parity_error(four) == delta


def test_invalid_input():
    with pytest.raises(ValueError):
        base_table(3, F(1, 4))
    with pytest.raises(ValueError):
        base_table(0, F(1, 4))
    with pytest.raises(ValueError):
        base_table(4, F(5, 4))
    with pytest.raises(TypeError):
        base_table(4, 0.25)
    with pytest.raises(TypeError):
        base_table(True, F(1, 4))
    with pytest.raises(ValueError):
        floor(4, F(3, 5))
    with pytest.raises(ValueError):
        even_table(4, F(3, 5), F(1, 100))
    with pytest.raises(TypeError):
        compatible(4, 0.3, F(1, 100))
    with pytest.raises(ValueError):
        hole(4, 4)
    with pytest.raises(ValueError):
        tally(base_table(2, F(0)), (0, 0, 0))
