from fractions import Fraction as Q
from itertools import product

import pytest

from universe.fragment_criterion import gain, witness


def test_exhaustive_supports():
    # Tutte le coppie ordinate fino a due siti. A tre siti, tutti i
    # supporti disgiunti, cioè tutti i record globalmente perfetti.
    count = 0
    for sites in range(4):
        dim = 1 << sites
        masks = range(dim)
        vectors = [u for u in product((0, 1), repeat=dim) if any(u)]
        for u, v in product(vectors, repeat=2):
            if sites == 3 and any(x and y for x, y in zip(u, v, strict=True)):
                continue
            perfect = [
                f
                for f in masks
                if {i & f for i in masks if u[i]}.isdisjoint(
                    j & f for j in masks if v[j]
                )
            ]
            viable = {d for d in masks if gain(u, v, d) > 0}
            for access in masks:
                hits = all(access & f for f in perfect)
                assert hits == any(not (d & ~access) for d in viable)
                d = witness(u, v, access)
                assert (d is not None) == hits
                if d is not None:
                    assert not (d & ~access) and d in viable
                count += 1
    assert count == 1 + 9 * 2 + 225 * 4 + 6050 * 8


def test_one_disjoint_record_two_different_costs():
    u = (1, 0, 0, 0, 0, 0, 0, 0)
    bit = (0, 1, 0, 0, 0, 0, 0, 0)
    triangle = (0, 0, 0, Q(1, 3), 0, Q(2, 3), Q(2, 3), 0)
    assert sum(x * x for x in triangle) == 1
    assert witness(u, bit, 1) == 1
    for site in (1, 2, 4):
        assert witness(u, triangle, site) is None
        pair = 7 ^ site
        assert witness(u, triangle, pair) == pair
        assert 0 < gain(u, triangle, pair) < 1
    assert max(gain(u, triangle, d) for d in range(8)) == Q(2, 3)


def test_no_intervention_and_invalid_inputs():
    assert witness((1, 0), (1, 0), 0) == 0
    assert witness((1, 0), (0, 1), 0) is None
    for bad in ((-1, 1), (0, 0), (0.5, 1), (1,), (1, 1, 1), ()):
        with pytest.raises(ValueError):
            witness((1, 0), bad, 1)
    with pytest.raises(ValueError):
        gain((1, 0), (1, 0), 2)
