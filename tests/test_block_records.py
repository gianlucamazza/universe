"""Small, independent partial traces and exhaustive fragment packings."""

from fractions import Fraction as F
from itertools import combinations

import pytest

from universe.block_records import block_records, packing
from universe.observer_information import information
from universe.ring import Gauss, norm_sq


def marginal(state, mask):
    out = {}
    for x, s in state.items():
        for y, t in state.items():
            if (x ^ y) & ~mask == 0:
                key = (x & mask, y & mask)
                out[key] = out.get(key, Gauss()) + s * t.conj()
    return out


def partitions(m):
    # All ordered compositions, using every possible set of cuts.
    for r in range(1, m + 1):
        for cuts in combinations(range(1, m), r - 1):
            edges = (0, *cuts, m)
            yield tuple(edges[i + 1] - edges[i] for i in range(r))


@pytest.mark.parametrize("m", range(1, 6))
@pytest.mark.parametrize("a,b", [(F(1), F(0)), (F(4, 5), F(3, 5))])
def test_spectrum(m, a, b):
    for sizes in partitions(m):
        u, v = block_records(sizes, a, b)
        assert len(u) == len(v) == 2 ** (m - len(sizes) + 1)
        assert sum(map(norm_sq, u.values())) == sum(map(norm_sq, v.values())) == 1
        assert sum((u[x].conj() * v[x] for x in u), Gauss()) == Gauss(2 * a * b)
        assert (
            information({x: (norm_sq(u[x]), norm_sq(v[x])) for x in u})
            == (a * a - b * b) ** 2
        )
        good = []
        for mask in range(1, 1 << m):
            p, q = marginal(u, mask), marginal(v, mask)
            error = sum(min(p[x, x].re, q[x, x].re) for x, y in p if x == y) / 2
            start = 0
            whole = False
            for width in sizes:
                block = ((1 << width) - 1) << start
                whole |= mask & block == block
                start += width
            assert (p != q) == whole
            assert error == (b * b if whole else F(1, 2))
            if error <= b * b:
                good.append(mask)
        assert packing(good) == len(sizes)


def test_invalid_and_overlapping():
    for sizes in [(), (0,), (-1, 2)]:
        with pytest.raises(ValueError):
            block_records(sizes, F(1), F(0))
    for a, b in [(F(1), F(1)), (F(0), F(1)), (F(4, 5), F(-3, 5))]:
        with pytest.raises(ValueError):
            block_records((2,), a, b)
    assert packing([]) == 0
    assert packing([3, 5, 6]) == 1
    assert packing([3, 1, 2, 1]) == 2
    with pytest.raises(ValueError):
        packing([0])
