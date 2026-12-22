from fractions import Fraction as F
from itertools import combinations

import pytest

from universe.access_records import encode, local_mask
from universe.block_records import packing
from universe.observer_information import information
from universe.ring import Gauss, norm_sq


def trace(state, mask):
    rho = {}
    for x, s in state.items():
        for y, t in state.items():
            if (x ^ y) & ~mask == 0:
                k = x & mask, y & mask
                rho[k] = rho.get(k, Gauss()) + s * t.conj()
    return rho


def families():
    for k in range(1, 8):
        for edges in combinations(range(1, 8), k):
            if all(x & y not in (x, y) for x, y in combinations(edges, 2)):
                yield edges


@pytest.mark.parametrize("a,b", [(F(1), F(0)), (F(4, 5), F(3, 5))])
def test_all_three_observer_families(a, b):
    # All 18 nonconstant monotone Boolean functions on 3 labelled variables.
    assert len(list(families())) == 18
    for edges in families():
        ports, u, v = encode(3, edges, a, b)
        assert sum(map(norm_sq, u.values())) == sum(map(norm_sq, v.values())) == 1
        assert sum((u[x].conj() * v[x] for x in u), Gauss()) == Gauss(2 * a * b)
        assert (
            information({x: (norm_sq(u[x]), norm_sq(v[x])) for x in u})
            == (a * a - b * b) ** 2
        )
        good = []
        for group in range(8):
            mask = local_mask(ports, group)
            p, q = trace(u, mask), trace(v, mask)
            error = sum(min(p[x, x].re, q[x, x].re) for x, y in p if x == y) / 2
            authorized = any(group & e == e for e in edges)
            assert (p != q) == authorized
            assert error == (b * b if authorized else F(1, 2))
            if error < F(1, 2):
                good.append(group)
        assert packing(good) == packing(edges)


def test_overlaps_are_not_extra_observers():
    ports, _, _ = encode(3, (3, 5, 6), F(4, 5), F(3, 5))
    assert tuple(x.bit_count() for x in ports) == (2, 2, 2)
    assert local_mask(ports, 7) == 63
    assert packing((3, 5, 6)) == 1
    for edges in [(), (0,), (-1,), (8,), (1, 1), (1, 3)]:
        with pytest.raises(ValueError):
            encode(3, edges, F(1), F(0))
    for group in [-1, 8]:
        with pytest.raises(ValueError):
            local_mask(ports, group)


@pytest.mark.parametrize(
    "a,b", [(F(1), F(0)), (F(4, 5), F(3, 5)), (F(12, 13), F(5, 13))]
)
def test_three_level_witness(a, b):
    # Cleve-Gottesman-Lo rows 0,1. Two-bit slots, level 3 unused.
    # Common amplitude 1/sqrt(3) is removed before computing the trace.
    rows = [
        {i | (((i + j) % 3) << 2) | (((i + 2 * j) % 3) << 4) for i in range(3)}
        for j in (0, 1)
    ]
    assert rows[0].isdisjoint(rows[1])
    u = {x: Gauss((a, b)[j]) for j, row in enumerate(rows) for x in row}
    v = {x: Gauss((b, a)[j]) for j, row in enumerate(rows) for x in row}
    assert sum(map(norm_sq, u.values())) == sum(map(norm_sq, v.values())) == 3
    assert sum((u[x].conj() * v[x] for x in u), Gauss()) == Gauss(6 * a * b)
    for i in range(3):
        single = 3 << (2 * i)
        assert trace(u, single) == trace(v, single)
        pair = 63 ^ single
        p, q = trace(u, pair), trace(v, pair)
        assert sum(min(p[x, x].re, q[x, x].re) for x, y in p if x == y) / 6 == b * b
        assert {x & pair for x in rows[0]}.isdisjoint(x & pair for x in rows[1])
