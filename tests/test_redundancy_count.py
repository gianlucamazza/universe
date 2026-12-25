"""Exact redundancy counts by enumeration, the two-state cut, noisy parity.

Mirrors `Universe.RedundancyCount`.
"""

import random
from fractions import Fraction as F
from itertools import product

import pytest

from universe import block_effects
from universe import effects_dimension as dim
from universe.redundancy_count import (
    block_masks,
    certified_gain,
    cut_effect,
    fixed_marginal,
    fragment_error,
    gain2,
    gap,
    helstrom,
    inner,
    layout,
    packing,
    predicted_count,
    reachable,
    reads,
    reduced,
    redundancy,
    state,
    submasks,
    sufficient,
    threshold,
)
from universe.ring import Gauss, norm_sq

AMPLITUDES = [(F(4, 5), F(3, 5)), (F(1), F(0)), (F(12, 13), F(-5, 13)), (F(3), F(1))]
TINY = F(1, 10**6)


def compositions(m):
    if m == 0:
        yield ()
        return
    for first in range(1, m + 1):
        for rest in compositions(m - first):
            yield (first, *rest)


def errors(a, b):
    """Boundary errors: around the threshold and around one half."""
    t = threshold(a, b)
    values = {F(0), t, t - TINY, t + TINY, F(1, 2), F(1, 2) - TINY, F(3, 5)}
    return sorted(e for e in values if e >= 0)


def test_blocks_and_layout():
    assert block_masks((2, 2, 1)) == [0b00011, 0b01100, 0b10000]
    assert layout((2, 2, 1), 0b10000) == ((2, 2, 0), (0, 0, 1))
    assert layout((2, 2, 1), 0b00101) == ((1, 1, 1), (1, 1, 0))
    assert layout((3,), 0b111) == ((0,), (3,))
    assert submasks(0b101) == [0b000, 0b001, 0b100, 0b101]


@pytest.mark.parametrize("m", [1, 2, 3, 4])
def test_reduced_matrix_is_the_layout_matrix(m):
    """`Universe.RedundancyCount.reduced_entry` on every mask."""
    a, b = F(4, 5), F(3, 5)
    for sizes in compositions(m):
        psi = state(sizes, a, b)
        blocks = block_masks(sizes)
        for mask in range(1 << m):
            hidden, visible = layout(sizes, mask)
            positional = reduced(psi, m, mask)
            inside = submasks(mask)
            # The word of each block, bits in increasing index.
            words = []
            for x in inside:
                word = []
                for block in blocks:
                    bits = [i for i in range(m) if block >> i & 1 and mask >> i & 1]
                    word.append(tuple(x >> i & 1 for i in bits))
                words.append(tuple(word))
            cs = block_effects.configs(visible)
            by_layout = block_effects.reduced(a, b, hidden, visible)
            order = [cs.index(w) for w in words]
            assert sorted(order) == list(range(len(cs)))
            for i, j in product(range(len(inside)), repeat=2):
                assert positional[i][j] == by_layout[order[i]][order[j]]


@pytest.mark.parametrize("m", [1, 2, 3, 4])
def test_every_fragment_error(m):
    """`Universe.RedundancyCount.reads_iff`: b^2/(a^2+b^2) or one half."""
    for a, b in AMPLITUDES:
        for sizes in compositions(m):
            for mask in range(1, 1 << m):
                error = fragment_error(sizes, a, b, mask)
                whole = any(mask & block == block for block in block_masks(sizes))
                assert error == (threshold(a, b) if whole else F(1, 2))
                for eps in errors(a, b):
                    assert reads(sizes, a, b, eps, mask) == (
                        eps >= F(1, 2) or error <= eps
                    )


@pytest.mark.parametrize("m", [1, 2, 3, 4])
def test_count_by_enumeration(m):
    """`Universe.RedundancyCount.redundancy_count` on every composition."""
    for a, b in AMPLITUDES:
        for sizes in compositions(m):
            for eps in errors(a, b):
                assert redundancy(sizes, a, b, eps) == predicted_count(sizes, a, b, eps)


def test_copies_against_parity_and_unequal_blocks():
    a, b = F(4, 5), F(3, 5)
    t = threshold(a, b)
    assert t == F(9, 25)
    # Copies: every qubit is a block. Parity: one block. Same visibility.
    assert redundancy((1, 1, 1, 1, 1), a, b, t) == 5
    assert redundancy((5,), a, b, t) == 1
    # `Universe.RedundancyCount.count_point`.
    assert redundancy((2, 2, 1), a, b, F(8, 25)) == 0
    assert redundancy((2, 2, 1), a, b, t) == 3
    assert redundancy((2, 2, 1), a, b, F(1, 2)) == 5
    assert redundancy((2, 2, 1), a, b, F(1, 2) - TINY) == 3
    assert redundancy((3, 1), a, b, t) == 2
    assert redundancy((1, 3), a, b, t - TINY) == 0
    # One bit from each pair is blind; the last block alone reads.
    assert fragment_error((2, 2, 1), a, b, 0b00101) == F(1, 2)
    assert fragment_error((2, 2, 1), a, b, 0b10000) == t
    assert sufficient((2, 1), a, b, t) == [0b011, 0b100, 0b101, 0b110, 0b111]


def test_equal_amplitudes_have_empty_middle_range():
    """V = 1: the threshold is one half and nothing reads below it."""
    for a, b in [(F(1), F(1)), (F(2), F(-2))]:
        assert threshold(a, b) == F(1, 2)
        for sizes in [(1,), (2, 1), (1, 1, 1)]:
            m = sum(sizes)
            assert redundancy(sizes, a, b, F(1, 2) - TINY) == 0
            assert redundancy(sizes, a, b, F(1, 2)) == m
            assert predicted_count(sizes, a, b, F(1, 2) - TINY) == 0
            for mask in range(1, 1 << m):
                assert fragment_error(sizes, a, b, mask) == F(1, 2)


def test_orthogonal_branches_start_at_zero():
    """V = 0: the count is the number of blocks already at error zero."""
    assert threshold(F(1), F(0)) == 0
    assert redundancy((2, 1, 1), F(1), F(0), F(0)) == 3
    assert predicted_count((2, 1, 1), F(1), F(0), F(0)) == 3


def test_projector_certificate():
    # diag(2, -1): accept the first word.
    d = [[F(2), F(0)], [F(0), F(-1)]]
    assert certified_gain(d, [True, False]) == 2
    assert certified_gain(d, [False, True]) is None
    assert certified_gain(d, [True, True]) is None
    # A projector that does not commute proves nothing.
    x = [[F(0), F(1)], [F(1), F(0)]]
    assert certified_gain(x, [True, False]) is None
    with pytest.raises(ValueError):
        certified_gain(d, [True])


def test_packing_and_invalid_input():
    assert packing([]) == 0
    assert packing([3, 5, 6]) == 1
    assert packing([3, 1, 2, 4]) == 3
    with pytest.raises(ValueError):
        packing([0])
    for sizes in [(), (0,), (2, -1)]:
        with pytest.raises(ValueError):
            block_masks(sizes)
    with pytest.raises(TypeError):
        block_masks((True,))
    with pytest.raises(ValueError):
        layout((2,), 4)
    with pytest.raises(TypeError):
        layout((2,), True)
    with pytest.raises(TypeError):
        state((1,), 0.5, F(1))
    with pytest.raises(ValueError):
        threshold(F(1), F(2))
    with pytest.raises(ValueError):
        threshold(F(0), F(0))
    with pytest.raises(ValueError):
        reduced([F(1)], 2, 1)


def random_vector(rng, n):
    while True:
        v = tuple(Gauss(F(rng.randint(-3, 3)), F(rng.randint(-3, 3))) for _ in range(n))
        if dim.norm(v) > 0:
            return v


def random_effect(rng, n):
    """A convex mixture of rays and their complements: always an effect."""
    e = dim.zero(n)
    weights = [F(rng.randint(0, 4)) for _ in range(3)]
    total = sum(weights) or F(1)
    for w in weights:
        ray = dim.ray_effect(random_vector(rng, n))
        if rng.random() < 0.5:
            ray = dim.complement(ray)
        e = dim.add(e, dim.scale(w / total, ray))
    return e


@pytest.mark.parametrize("n", [2, 4, 8])
def test_two_state_cut(n):
    """`Universe.RedundancyCount.two_state_cut` and `two_state_upper`."""
    rng = random.Random(89 + n)
    for _ in range(6):
        u, v = random_vector(rng, n), random_vector(rng, n)
        scale = dim.norm(u) * dim.norm(v)
        delta = gap(u, v)
        assert delta >= 0
        for _ in range(4):
            e = random_effect(rng, n)
            assert dim.is_effect(e)
            assert gain2(e, u, v) ** 2 <= scale * delta
        for t in [F(0), F(1, 7), F(1, 2), F(9, 10), F(1)]:
            e = cut_effect(u, v, t)
            assert (e is not None) == (t * t * scale <= delta) == reachable(u, v, t)
            if e is not None:
                assert dim.is_effect(e)
                assert gain2(e, u, v) == t * scale


def test_helstrom_effect_boundary():
    """Valid exactly up to ``4 mu^2 nu nu' gap <= 1``."""
    one, zero = Gauss(F(1)), Gauss()
    u = (one, zero, zero, zero)
    v = (Gauss(F(3)), zero, zero, Gauss(F(4)))
    assert norm_sq(inner(u, v)) == 9 and gap(u, v) == 16
    # nu nu' gap = 25 * 16 = 400, so the largest mu is 1/40.
    assert dim.is_effect(helstrom(F(1, 40), u, v))
    assert not dim.is_effect(helstrom(F(1, 40) + TINY, u, v))
    assert gain2(helstrom(F(1, 40), u, v), u, v) ** 2 == 25 * 16
    # The maximum t = 4/5 is rational: V^2 = 9/25.
    assert reachable(u, v, F(4, 5)) and not reachable(u, v, F(4, 5) + TINY)


def test_bell_point():
    """`Universe.RedundancyCount.bell_point`: V^2 = 1/2 on two qubits."""
    one, zero = Gauss(F(1)), Gauss()
    u = (one, zero, zero, zero)
    v = (one, zero, zero, one)
    scale = dim.norm(u) * dim.norm(v)
    assert scale == 2 and gap(u, v) == 1
    # Error eps is reached when the gain 1 - 2 eps is.
    assert reachable(u, v, 1 - 2 * F(3, 20))
    assert not reachable(u, v, 1 - 2 * F(7, 50))
    assert cut_effect(u, v, F(7, 10)) is not None
    assert cut_effect(u, v, F(18, 25)) is None
    with pytest.raises(ValueError):
        reachable(u, v, F(-1))
    with pytest.raises(ValueError):
        reachable(u, (zero, zero, zero, zero), F(0))


def test_block_states_as_two_pure_states():
    """On the whole environment the block threshold is the two-state cut."""
    a, b = F(4, 5), F(3, 5)
    for sizes in [(1,), (2, 1), (1, 1, 1)]:
        u = tuple(Gauss(x) for x in state(sizes, a, b))
        v = tuple(Gauss(x) for x in state(sizes, b, a))
        scale = dim.norm(u) * dim.norm(v)
        eps = threshold(a, b)
        # The largest normalized gain is 1 - 2 eps = (a^2 - b^2)/(a^2 + b^2).
        assert (1 - 2 * eps) ** 2 * scale == gap(u, v)


def test_hadamard_gives_ghz_blocks():
    """A Hadamard gate on every qubit turns the block state into GHZ blocks.

    The result is ``a [|0..0> + |1..1>]^r + b [|0..0> - |1..1>]^r`` over the
    blocks, the Shor-code state of Riedel (2017) when the blocks are equal.
    The transform is the unnormalized one, so everything stays rational.
    """
    a, b = F(4, 5), F(3, 5)
    for sizes in [(1,), (3,), (2, 2), (3, 3, 3), (2, 2, 1), (1, 3), (1, 1, 1)]:
        m = sum(sizes)
        psi = state(sizes, a, b)
        blocks = block_masks(sizes)
        scale = 1 << (m - len(sizes))
        for y in range(1 << m):
            got = sum((-1) ** (x & y).bit_count() * amp for x, amp in enumerate(psi))
            parts = [y & block for block in blocks]
            if all(
                part in (0, block) for part, block in zip(parts, blocks, strict=True)
            ):
                ones = sum(part != 0 for part in parts)
                want = scale * (a + (-1) ** ones * b)
            else:
                want = 0
            assert got == want


def test_fixed_marginal_parity():
    """`Universe.RedundancyCount.fixed_marginal_parity`."""
    grid = [F(0), F(1, 100), F(1, 5), F(9, 25), F(1, 2)]
    for e, delta in product(grid, repeat=2):
        if delta > e:
            with pytest.raises(ValueError):
                fixed_marginal(e, delta)
            continue
        single, joint, bayes, info = fixed_marginal(e, delta)
        assert single == [e, e, e]
        assert joint == bayes == delta
        assert info == (1 - 2 * delta) ** 2
    # Endpoints: a perfect joint decoder, and no information at all.
    assert fixed_marginal(F(9, 25), F(0))[1:] == (F(0), F(0), F(1))
    assert fixed_marginal(F(1, 2), F(1, 2))[1:] == (F(1, 2), F(1, 2), F(0))
