"""Check the doubled projector on exact singular and full-rank controls."""

from fractions import Fraction as Q
from itertools import product


def add(a, b):
    return [
        [x + y for x, y in zip(r, s, strict=True)] for r, s in zip(a, b, strict=True)
    ]


def scale(k, a):
    return [[k * x for x in r] for r in a]


def mul(a, b):
    return [
        [sum(x * y for x, y in zip(r, s, strict=True)) for s in zip(*b, strict=True)]
        for r in a
    ]


def block(a, b, c, d):
    return [x + y for x, y in zip(a + c, b + d, strict=True)]


def test_regularization_and_cut():
    eye = [[1, 0], [0, 1]]
    zero = scale(0, eye)
    for x, y in product(range(-2, 3), repeat=2):
        if not (x or y):
            continue
        p = scale(Q(1, x * x + y * y), [[x * x, x * y], [x * y, y * y]])
        q = add(eye, scale(-1, p))
        for a, b in product([0, Q(1, 3), 2], repeat=2):
            root = add(scale(a, p), scale(b, q))
            kernel = add(scale(int(a == 0), p), scale(int(b == 0), q))
            lifted = add(root, kernel)
            inverse = add(scale(Q(1) / (a or 1), p), scale(Q(1) / (b or 1), q))
            assert mul(lifted, lifted) == add(mul(root, root), kernel)
            t = block(zero, eye, mul(lifted, lifted), zero)
            top = scale(Q(1, 2), block(eye, inverse, lifted, eye))
            assert mul(top, top) == top and mul(top, t) == mul(t, top)
            assert sum(mul(t, top)[i][i] for i in range(4)) == (a or 1) + (b or 1)
            corner = [r[:2] for r in top[2:]]
            assert add(scale(2, corner), scale(-1, kernel)) == root
