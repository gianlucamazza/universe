"""Exact field reconstruction without numerical eigenvectors."""

from fractions import Fraction as Q


def multiply(x, y):
    # Basis 1, sqrt(2), sqrt(3), sqrt(6). Common bits give rational factors.
    result = [0] * 4
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            common = i & j
            result[i ^ j] += a * b * (2 if common & 1 else 1) * (3 if common & 2 else 1)
    return tuple(result)


def test_trace_generates_both_radicals():
    t = (0, 1, 1, 0)
    cube = multiply(t, multiply(t, t))
    assert tuple(Q(y - 9 * x, 2) for x, y in zip(t, cube, strict=True)) == (0, 1, 0, 0)
    assert tuple(Q(11 * x - y, 2) for x, y in zip(t, cube, strict=True)) == (0, 0, 1, 0)


def test_oblique_projector_in_trace_field():
    # A=[[0,2],[1,0]], P=I/2+A sqrt(2)/4. Recover sqrt(2) as tr(AP).
    half = (Q(1, 2), 0, 0, 0)
    upper = (0, Q(1, 2), 0, 0)
    lower = (0, Q(1, 4), 0, 0)
    p = [[half, upper], [lower, half]]
    for i in range(2):
        for j in range(2):
            assert (
                tuple(
                    sum(pair)
                    for pair in zip(
                        multiply(p[i][0], p[0][j]),
                        multiply(p[i][1], p[1][j]),
                        strict=True,
                    )
                )
                == p[i][j]
            )
    assert tuple(2 * x + y for x, y in zip(lower, upper, strict=True)) == (0, 1, 0, 0)
