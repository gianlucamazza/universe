"""Exact controls for extremal selection, including cases outside its hypotheses."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt


def test_extremal_selection_with_multiplicities():
    for roots in product(range(-2, 3), repeat=4):
        values = sorted(roots, reverse=True)
        for k in range(1, len(values)):
            sums = [
                sum(values[j] for j in indices)
                for indices in combinations(range(len(values)), k)
            ]
            assert sum(values[:k]) == max(sums)
            assert (sums.count(max(sums)) == 1) == (values[k - 1] > values[k])


def test_rational_two_by_two():
    # For A=[[a,b],[c,d]], the top projector is
    # I/2 + (2A-tr(A)I)/(2 sqrt(discriminant)).
    # A nonzero rational numerator over sqrt(D) is rational iff D is square.
    for a, b, c, d in product(range(-3, 4), repeat=4):
        disc = (a - d) ** 2 + 4 * b * c
        if disc <= 0:
            continue

        def square(q):
            return (
                isqrt(q.numerator) ** 2 == q.numerator
                and isqrt(q.denominator) ** 2 == q.denominator
            )

        rational = all(square(Q(z * z, 4 * disc)) for z in [a - d, 2 * b, 2 * c, d - a])
        assert rational == (isqrt(disc) ** 2 == disc)


def test_wrong_subset_and_tied_cut():
    # diag(H+5I,H), H=[[0,2],[1,0]]. The largest and smallest roots sum
    # to 5 but their projector has entry sqrt(2)/2. Pairs encode a+b sqrt(2).
    ordered = [(5, 1), (5, -1), (0, 1), (0, -1)]
    assert tuple(sum(x) for x in zip(ordered[0], ordered[-1], strict=True)) == (5, 0)
    # P+ = (2I + sqrt(2) H)/4. Its two algebraic conjugates are
    # complementary rank-one projections, not defined over the rationals.
    H = ((0, 2), (1, 0))
    identity = ((1, 0), (0, 1))

    def mul(A, B):
        return tuple(
            tuple(sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2))
            for i in range(2)
        )

    def scale(a, M):
        return tuple(tuple(a * x for x in row) for row in M)

    def add(A, B):
        return tuple(
            tuple(x + y for x, y in zip(u, v, strict=True))
            for u, v in zip(A, B, strict=True)
        )

    for sign in (-1, 1):
        R, S = scale(Q(1, 2), identity), scale(Q(sign, 4), H)
        assert add(mul(R, R), scale(2, mul(S, S))) == R
        assert add(mul(R, S), mul(S, R)) == S
        assert mul(H, R) == scale(2 * sign, S)
        assert mul(H, S) == scale(sign, R)
        assert S[0][1] == Q(sign, 2)
    # At a tie A=identity the projector onto (1,sqrt(2)) has rational trace 1
    # but nonzero sqrt(2) coefficients in both off-diagonal entries.
    R = scale(Q(1, 3), ((1, 0), (0, 2)))
    S = scale(Q(1, 3), ((0, 1), (1, 0)))
    assert add(mul(R, R), scale(2, mul(S, S))) == R
    assert add(mul(R, S), mul(S, R)) == S
    assert R[0][0] + R[1][1] == 1 and S[0][1] != 0
