"""Independent partial traces of block-parity states, by brute enumeration.

Mirrors `Universe.BlockStates`: a configuration lists the bits of each block,
its amplitude depends only on the block parities, and the reduced entry is the
sum over every hidden word of the product of the two amplitudes.
"""

from fractions import Fraction as F
from itertools import product

import pytest

from universe.block_records import block_records
from universe.ring import Gauss

AMPLITUDES = [(F(4, 5), F(3, 5)), (F(1), F(0))]
# (visible bits, hidden bits) per block; every block of the first list hides a bit.
BLIND = [((1,), (1,)), ((1, 0), (1, 1)), ((1, 1, 0), (1, 1, 1)), ((0, 2), (2, 1))]
# At least one block is fully visible.
READABLE = [
    ((2, 1), (0, 0)),
    ((1, 1), (1, 0)),
    ((2, 1, 1), (0, 1, 0)),
    ((1, 2, 1), (1, 0, 0)),
    # A complete block can coexist with entirely inaccessible blocks.
    ((1, 0), (0, 2)),
    ((0, 2, 0), (1, 0, 2)),
    ((0, 1, 1), (2, 0, 1)),
]


def amp(a, b, config):
    parities = [sum(block) % 2 for block in config]
    if not any(parities):
        return a
    return b if all(parities) else F(0)


def words(sizes):
    """Every assignment of one word of the given length to each block."""
    return list(product(*(list(product((0, 1), repeat=n)) for n in sizes)))


def entry(a, b, hidden, xs, ys):
    total = F(0)
    for hs in words(hidden):
        left = [x + h for x, h in zip(xs, hs, strict=True)]
        right = [y + h for y, h in zip(ys, hs, strict=True)]
        total += amp(a, b, left) * amp(a, b, right)
    return total


def response(a, b, hidden, weight, cs):
    return sum(weight(x, y) * entry(a, b, hidden, x, y) for x in cs for y in cs)


def code(config):
    return int("1" + "".join(str(bit) for block in config for bit in block), 2)


WEIGHTS = [
    lambda x, y: F(code(x) * 7 - code(y) * 3, 5),
    lambda x, y: F(1) if x == y and code(x) % 3 == 0 else F(0),
    lambda x, y: F((code(x) ^ (5 * code(y))) % 11 - 4, 1 + code(x) % 4),
]


@pytest.mark.parametrize("a,b", AMPLITUDES)
@pytest.mark.parametrize("visible,hidden", BLIND)
def test_reduced_blind(a, b, visible, hidden):
    cs = words(visible)
    for xs in cs:
        for ys in cs:
            assert entry(a, b, hidden, xs, ys) == entry(b, a, hidden, xs, ys)
    scale = 2 ** (sum(visible) + sum(hidden) - len(hidden))
    total = sum(entry(a, b, hidden, x, x) for x in cs)
    assert total == scale * (a * a + b * b) == scale
    for weight in WEIGHTS:
        ru = response(a, b, hidden, weight, cs)
        rv = response(b, a, hidden, weight, cs)
        assert ru == rv
        assert (total - ru) + rv == total
        # Normalized: the two errors always add up to one, so the mean is 1/2.
        assert ((1 - ru / scale) + rv / scale) / 2 == F(1, 2)


@pytest.mark.parametrize("a,b", AMPLITUDES)
@pytest.mark.parametrize("visible,hidden", READABLE)
def test_full_block_reads(a, b, visible, hidden):
    cs = words(visible)
    assert any(
        entry(a, b, hidden, xs, ys) != entry(b, a, hidden, xs, ys)
        for xs in cs
        for ys in cs
    )
    j = hidden.index(0)
    scale = 2 ** (sum(visible) + sum(hidden) - len(hidden))
    even = odd = F(0)
    for xs in cs:
        mass = entry(a, b, hidden, xs, xs)
        if sum(xs[j]) % 2 == 0:
            assert mass == a * a * entry(F(1), F(0), hidden, xs, xs)
            even += mass
        else:
            assert mass == b * b * entry(F(0), F(1), hidden, xs, xs)
            odd += mass
        flipped = tuple((1 - x[0], *x[1:]) if x else x for x in xs)
        assert entry(F(0), F(1), hidden, flipped, flipped) == entry(
            F(1), F(0), hidden, xs, xs
        )
        if sum(xs[j]) % 2 == 0:
            assert entry(a, b, hidden, flipped, flipped) == b * b * entry(
                F(1), F(0), hidden, xs, xs
            )
    # Reading the parity of the visible block errs with probability b².
    assert (even / scale, odd / scale) == (a * a, b * b)


@pytest.mark.parametrize("a,b", AMPLITUDES)
@pytest.mark.parametrize("visible,hidden", BLIND + READABLE)
def test_matches_block_records(a, b, visible, hidden):
    """The same reduced matrix from the normalized states of the library."""
    sizes = tuple(v + h for v, h in zip(visible, hidden, strict=True))
    scale = 2 ** (sum(sizes) - len(sizes))

    def index(vis, hid):
        word, offset = 0, 0
        for x, h in zip(vis, hid, strict=True):
            for bit in x + h:
                word |= bit << offset
                offset += 1
        return word

    for branch, (p, q) in zip(
        block_records(sizes, a, b), [(a, b), (b, a)], strict=True
    ):
        for xs in words(visible):
            for ys in words(visible):
                rho = Gauss()
                for hs in words(hidden):
                    s = branch.get(index(xs, hs), Gauss())
                    t = branch.get(index(ys, hs), Gauss())
                    rho = rho + s * t.conj()
                assert rho == Gauss(entry(p, q, hidden, xs, ys) / scale)
