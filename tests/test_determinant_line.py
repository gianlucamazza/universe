"""Exact controls for the sign choice used by Descent.Line."""

from fractions import Fraction
from itertools import permutations, product


def test_trace_fixes_every_nonzero_sign():
    for roots in product([0, Fraction(1, 3), Fraction(2, 3)], repeat=3):
        for perm in set(permutations(roots)):
            for signs in product([-1, 1], repeat=3):
                other = tuple(x * s for x, s in zip(perm, signs, strict=True))
                assert (sum(other) == sum(roots)) == (perm == other)


def test_trace_without_positivity_is_ambiguous():
    assert sum((1, -1)) == sum((-1, 1))
    assert tuple(x * x for x in (1, -1)) == tuple(x * x for x in (-1, 1))
