from fractions import Fraction as Q

import pytest

from universe.local_recovery import signal, strings
from universe.ring import g, norm_sq
from universe.visibility_bounds import direct
from universe.visibility_search import beat_threshold, phase, search

ZERO, ONE, H = g(), g(1), g(Q(1, 2), Q(1, 2))
U = (H, ZERO, ZERO, H)
V = (g(Q(1, 3)), ZERO, ZERO, g(Q(2, 3), Q(2, 3)))


def test_cut_and_better_gate_for_each_rational_threshold():
    assert max(norm_sq(signal(U, V, x, z)) for x, z in strings(1)) == Q(13, 18)
    for q in (Q(-1), Q(0), Q(13, 18), Q(4, 5), Q("0.814269680527354455")):
        for _ in range(3):
            w = beat_threshold(q)
            assert w is not None
            b = direct(U, V, 1, w).verify(U, V, 1)
            assert q < b.lower
            assert (b.lower - Q(1, 2)) ** 2 < Q(8, 81)
            q = b.lower
    for q in (Q("0.814269680527354456"), Q(5, 6), Q(1)):
        assert beat_threshold(q) is None


def test_independent_interval_brackets_irrational_cut():
    result = search(U, V, 1).verify(U, V, 1)
    assert Q(1, 2) < result.lower
    assert (result.lower - Q(1, 2)) ** 2 < Q(8, 81) < (result.upper - Q(1, 2)) ** 2
    assert 0 < result.gap < Q(1, 10**18)
    assert beat_threshold(result.lower) is not None
    assert beat_threshold(result.upper) is None


def test_exact_entangled_optimum_and_zero_cross_matrix():
    a, b = g(Q(3, 5)), g(Q(4, 5))
    u, v = (a, ZERO, ZERO, b), (b, ZERO, ZERO, g(0, 1) * a)
    bounds = search(u, v, 1).verify(u, v, 1)
    assert bounds.lower == bounds.upper == Q(576, 625)
    u, v = (ONE, ZERO), (ZERO, ONE)
    assert search(u, v, 0).verify(u, v, 0).upper == 0
    assert search(u, v, 1).verify(u, v, 1).lower > 1 - Q(1, 10**9)


def test_sparse_access_against_explicit_gate_on_full_register():
    u = [g(Q(i, 2)) for i in (0, 1, 1, 0, 1, 0, 0, -1)]
    v = [g(0, Q(i, 2)) for i in (1, 0, 1, 0, 0, 1, 0, 1)]
    for mask in (1, 3, 5, 6):
        result = search(u, v, mask)
        b = result.verify(u, v, mask)
        words = [i for i in range(8) if i & mask == i]
        out = [ZERO] * 8
        for k in range(8):
            row = result.gate[words.index(k & mask)]
            out[k] = sum(
                (x * v[(k & ~mask) | j] for x, j in zip(row, words, strict=True)), ZERO
            )
        assert signal(u, out, 0, 0) == b.gain
        best = max(norm_sq(signal(u, v, x, z)) for x, z in strings(mask))
        assert best <= b.upper <= 1
        assert b.gap < Q(1, 10**8)


def test_invalid_precision_and_inexact_inputs():
    for bits in (True, 1, 3.5):
        with pytest.raises(ValueError):
            search(U, V, 1, bits=bits)
    for fun in (phase, beat_threshold):
        with pytest.raises(ValueError):
            fun(0.5)
    with pytest.raises(ValueError):
        search(U, V, 4)
    with pytest.raises(ValueError):
        search(U, (ONE, ONE, ZERO, ZERO), 1)
