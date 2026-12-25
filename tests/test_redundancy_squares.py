"""The redundancy count for amplitudes given by their squares.

Mirrors `Universe.RedundancySquares`. The amplitudes are symbols of the ring
``Q[a, b] / (a^2 - A, b^2 - B)``, so nothing is rounded when they are
irrational, and the count is a maximum over all masks.
"""

import random
from fractions import Fraction as F

import pytest

from universe.redundancy_count import fragment_error, reduced, redundancy, state
from universe.redundancy_squares import (
    SYMBOL_A,
    SYMBOL_B,
    Surd,
    error_sq,
    fragment_error_sq,
    predicted_count_sq,
    redundancy_profile_sq,
    redundancy_sq,
    symbolic_error,
    symbolic_reduced,
    symbolic_state,
    threshold_sq,
)

# (A, B): no rational a for 2; neither rational for (3, 2); a rational pair;
# orthogonal branches; equal squares.
SQUARES = [
    (F(2), F(1)),
    (F(3), F(2)),
    (F(16, 25), F(9, 25)),
    (F(5), F(0)),
    (F(2), F(2)),
]
TINY = F(1, 10**6)


def compositions(m):
    if m == 0:
        yield ()
        return
    for first in range(1, m + 1):
        for rest in compositions(m - first):
            yield (first, *rest)


def errors(big, small):
    t = threshold_sq(big, small)
    values = {F(0), t, t - TINY, t + TINY, F(1, 2), F(1, 2) - TINY, F(3, 5)}
    return sorted(e for e in values if e >= 0)


def test_ring_of_symbols():
    big, small = F(2), F(3)
    a, b = SYMBOL_A, SYMBOL_B
    assert a.times(a, big, small) == Surd(one=big)
    assert b.times(b, big, small) == Surd(one=small)
    ab = a.times(b, big, small)
    assert ab == Surd(ab_part=F(1)) == b.times(a, big, small)
    assert ab.times(ab, big, small) == Surd(one=big * small)
    assert a.times(ab, big, small) == Surd(b_part=big)
    assert b.times(ab, big, small) == Surd(a_part=small)
    # Associativity and distributivity on random elements.
    rng = random.Random(89)
    for _ in range(50):
        x, y, z = (Surd(*(F(rng.randint(-3, 3)) for _ in range(4))) for _ in range(3))
        assert x.times(y, big, small).times(z, big, small) == x.times(
            y.times(z, big, small), big, small
        )
        assert x.times(y + z, big, small) == x.times(y, big, small) + x.times(
            z, big, small
        )
        assert x.times(y, big, small) == y.times(x, big, small)
    assert not ab.is_rational() and Surd(one=F(2)).is_rational()


@pytest.mark.parametrize("m", [1, 2, 3])
def test_reduced_matrix_is_squares_plus_cross_term(m):
    """`Universe.RedundancySquares.reduced_squares`: ``A E + B O + ab X``."""
    for big, small in SQUARES:
        for sizes in compositions(m):
            even = state(sizes, F(1), F(0))
            odd = state(sizes, F(0), F(1))
            both = state(sizes, F(1), F(1))
            for mask in range(1 << m):
                rho = symbolic_reduced(symbolic_state(sizes), m, mask, big, small)
                e, o = reduced(even, m, mask), reduced(odd, m, mask)
                x = reduced(both, m, mask)
                for i in range(len(rho)):
                    for j in range(len(rho)):
                        want = Surd(
                            one=big * e[i][j] + small * o[i][j],
                            ab_part=x[i][j] - e[i][j] - o[i][j],
                        )
                        assert rho[i][j] == want
                    # `cross_mass`: no symbol on the diagonal.
                    assert rho[i][i].is_rational()


@pytest.mark.parametrize("m", [1, 2, 3])
def test_error_sum_has_no_symbol(m):
    """`Universe.RedundancySquares.symbolic_error` on random weights."""
    rng = random.Random(8900 + m)
    for big, small in SQUARES:
        for sizes in compositions(m):
            for mask in range(1 << m):
                n = 1 << mask.bit_count()
                for _ in range(3):
                    weight = [
                        [F(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(n)]
                        for _ in range(n)
                    ]
                    got = symbolic_error(sizes, big, small, mask, weight)
                    assert got == Surd(one=error_sq(sizes, big, small, mask, weight))


@pytest.mark.parametrize("m", [1, 2, 3, 4])
def test_every_fragment_error(m):
    """`Universe.RedundancySquares.reads_iff_sq`: ``B / (A + B)`` or one half."""
    for big, small in SQUARES:
        for sizes in compositions(m):
            blocks = [((1 << n) - 1) << sum(sizes[:k]) for k, n in enumerate(sizes)]
            for mask in range(1, 1 << m):
                whole = any(mask & block == block for block in blocks)
                want = threshold_sq(big, small) if whole else F(1, 2)
                assert fragment_error_sq(sizes, big, small, mask) == want


@pytest.mark.parametrize("m", [1, 2, 3, 4])
def test_count_by_enumeration(m):
    """`Universe.RedundancySquares.redundancy_count_squares`."""
    for big, small in SQUARES:
        for sizes in compositions(m):
            grid = errors(big, small)
            assert redundancy_profile_sq(sizes, big, small, grid) == [
                predicted_count_sq(sizes, big, small, eps) for eps in grid
            ]


def test_irrational_count_point():
    """`Universe.RedundancySquares.irrational_count_point`: ``a^2 = 2``."""
    big, small = F(2), F(1)
    assert threshold_sq(big, small) == F(1, 3)
    assert redundancy_sq((2, 2, 1), big, small, F(33, 100)) == 0
    assert redundancy_sq((2, 2, 1), big, small, F(1, 3)) == 3
    assert redundancy_sq((2, 2, 1), big, small, F(1, 2) - TINY) == 3
    assert redundancy_sq((2, 2, 1), big, small, F(1, 2)) == 5
    assert fragment_error_sq((2, 2, 1), big, small, 0b00101) == F(1, 2)
    assert fragment_error_sq((2, 2, 1), big, small, 0b10000) == F(1, 3)
    # The reduced matrix of the whole environment does contain the symbol ab.
    rho = symbolic_reduced(symbolic_state((1,)), 1, 1, big, small)
    assert rho[0][1] == Surd(ab_part=F(1))


def test_rational_amplitudes_are_a_special_case():
    """`Universe.RedundancySquares.count_squares`."""
    a, b = F(4, 5), F(-3, 5)
    for sizes in [(1,), (2, 1), (1, 1, 1), (2, 2)]:
        m = sum(sizes)
        for mask in range(1, 1 << m):
            assert fragment_error_sq(sizes, a * a, b * b, mask) == fragment_error(
                sizes, a, b, mask
            )
        for eps in errors(a * a, b * b):
            assert redundancy_sq(sizes, a * a, b * b, eps) == redundancy(
                sizes, a, b, eps
            )


def test_invalid_input():
    with pytest.raises(ValueError):
        threshold_sq(F(1), F(2))
    with pytest.raises(ValueError):
        threshold_sq(F(0), F(0))
    with pytest.raises(ValueError):
        threshold_sq(F(1), F(-1))
    with pytest.raises(TypeError):
        threshold_sq(0.5, F(0))
    with pytest.raises(ValueError):
        fragment_error_sq((1,), F(0), F(0), 1)
    with pytest.raises(ValueError):
        symbolic_reduced([], 1, 1, F(1), F(1))
    with pytest.raises(ValueError):
        symbolic_error((1,), F(2), F(1), 1, [[F(1)]])
    with pytest.raises(ValueError):
        error_sq((1,), F(2), F(1), 1, [[F(1)]])
