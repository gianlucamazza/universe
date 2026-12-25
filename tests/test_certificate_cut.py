"""Rational upper certificates close to the cut, against independent checks."""

from fractions import Fraction as F
from math import isqrt
from random import Random

import pytest

from universe.certificate_cut import (
    above,
    cost,
    numer,
    scale,
    terms,
    threshold_certificate,
)
from universe.ring import g, norm_sq
from universe.visibility_bounds import Certificate
from universe.visibility_optimum import det_norm, frobenius, visibility_sq
from universe.visibility_rational_cut import below, threshold_gate

ZERO = ((g(), g()), (g(), g()))
ATTAINED = ((g(F(12, 25)), g()), (g(), g(0, F(12, 25))))
IRRATIONAL = ((g(F(1, 6), F(-1, 6)), g()), (g(), g(F(2, 3))))
OBSTRUCTED = ((g(F(1, 4), F(1, 4)), g(F(-1, 4))), (g(F(1, 4)), g(F(1, 4), F(-1, 4))))
RANK_ONE = ((g(1, 1), g(1)), (g(), g()))
ALL = [ZERO, ATTAINED, IRRATIONAL, OBSTRUCTED, RANK_ONE]
IDENTITY = ((g(1), g()), (g(), g(1)))


def _random_matrix(rng):
    return tuple(
        tuple(
            g(
                F(rng.randint(-9, 9), rng.randint(1, 9)),
                F(rng.randint(-9, 9), rng.randint(1, 9)),
            )
            for _ in range(2)
        )
        for _ in range(2)
    )


def _oracle(m, ts):
    """Rebuild the matrix and both costs with plain rationals, no package code."""
    rebuilt = [[[F(0), F(0)] for _ in range(2)] for _ in range(2)]
    a = b = F(0)
    for t in ts:
        assert type(t.d) is F and t.d > 0
        a += t.d * sum(z.re * z.re + z.im * z.im for z in t.x)
        b += t.d * sum(z.re * z.re + z.im * z.im for z in t.y)
        for i, x in enumerate(t.x):
            for j, y in enumerate(t.y):
                rebuilt[i][j][0] += t.d * (x.re * y.re + x.im * y.im)
                rebuilt[i][j][1] += t.d * (x.re * y.im - x.im * y.re)
    assert all(
        rebuilt[i][j] == [m[i][j].re, m[i][j].im] for i in range(2) for j in range(2)
    )
    return a * b


@pytest.mark.parametrize("m", ALL)
def test_terms_rebuild_the_matrix_and_cost_formula(m):
    f, d = frobenius(m), det_norm(m)
    for s in (F(1, 1000), F(1, 3), F(1), F(7, 2), F(10**12 + 1, 10**12)):
        ts = terms(m, s)
        assert len(ts) == 4
        total = _oracle(m, ts)
        assert total == cost(ts) == (f + 2 * s) * (2 * d + s * f) / scale(m, s)
        # Cost at most F + 2s exactly when D <= s².
        assert (total <= f + 2 * s) == (d <= s * s)
        assert Certificate(IDENTITY, ts).verify_matrix(m).upper == total


def test_numer_inverts_the_shifted_gram():
    # (G G† + s) N = Δ G, entry by entry, with plain Gaussian arithmetic.
    rng = Random(3)
    for _ in range(60):
        m, s = _random_matrix(rng), F(rng.randint(1, 20), rng.randint(1, 20))
        n, delta = numer(m, s), scale(m, s)
        for i in range(2):
            for j in range(2):
                acc = g(s) * n[i][j]
                for k in range(2):
                    for col in range(2):
                        acc += m[i][col] * m[k][col].conj() * n[k][j]
                assert acc == g(delta) * m[i][j]


@pytest.mark.parametrize("m", ALL)
@pytest.mark.parametrize("scale_", [10, 10**6, 10**30])
def test_certificate_and_gate_bracket_the_supremum(m, scale_):
    f, d = frobenius(m), det_norm(m)
    root = F(isqrt(d.numerator * scale_ * scale_ // d.denominator), scale_)
    lo, hi = f + 2 * root - F(1, scale_), f + 2 * root + F(2, scale_)
    gate, ts = threshold_gate(m, lo), threshold_certificate(m, hi)
    assert gate is not None and ts is not None
    bounds = Certificate(gate, ts).verify_matrix(m)
    assert lo < bounds.lower <= bounds.upper < hi
    assert bounds.upper == _oracle(m, ts)
    assert bounds.gap < F(3, scale_)
    assert threshold_certificate(m, lo) is None


@pytest.mark.parametrize(
    "m,bound",
    [(ZERO, F(0)), (ATTAINED, F(576, 625)), (OBSTRUCTED, F(3, 4)), (RANK_ONE, F(3))],
)
def test_equality_is_in_neither_cut(m, bound):
    assert not above(m, bound) and not below(m, bound)
    assert threshold_certificate(m, bound) is None
    ts = threshold_certificate(m, bound + F(1, 10**9))
    assert ts is not None and bound <= _oracle(m, ts) < bound + F(1, 10**9)


def test_random_matrices_cuts_and_no_gap():
    rng = Random(541)
    for _ in range(120):
        m = _random_matrix(rng)
        f, d = frobenius(m), det_norm(m)
        root = F(isqrt(d.numerator * 10**16 // d.denominator), 10**8)
        for q in (f - 1, f, f + root, f + 2 * root, f + 2 * root + F(1, 10**7), f + 9):
            assert not (below(m, q) and above(m, q))
            ts = threshold_certificate(m, q)
            assert (ts is not None) == above(m, q)
            if ts is not None:
                assert _oracle(m, ts) < q
        # No rational gap: for q1 < q2 a gate beats q1 or a certificate is under q2.
        q1 = f + 2 * root + F(rng.randint(-5, 5), 10**6)
        q2 = q1 + F(1, 10**9)
        gate, ts = threshold_gate(m, q1), threshold_certificate(m, q2)
        assert gate is not None or ts is not None
        if gate is not None and ts is not None:
            assert visibility_sq(gate, m) <= _oracle(m, ts)


def test_every_enumerated_gate_is_under_every_certificate():
    # Independent family: all unitaries with entries in Z[i]/5.
    units = [
        g(F(a, 5), F(b, 5))
        for a in range(-5, 6)
        for b in range(-5, 6)
        if a * a + b * b <= 25
    ]
    columns = [(x, z) for x in units for z in units if norm_sq(x) + norm_sq(z) == 1]
    gates = [
        ((x, y), (z, w))
        for x, z in columns
        for y, w in columns
        if (x.conj() * y + z.conj() * w).is_zero()
    ]
    assert len(gates) == 1440
    for m in ALL:
        f, d = frobenius(m), det_norm(m)
        ts = terms(m, F(isqrt(d.numerator * 10**8 // d.denominator) + 1, 10**4))
        top = _oracle(m, ts)
        assert all(visibility_sq(w, m) <= top for w in gates)
        assert top <= f + 2 * F(isqrt(d.numerator * 10**8 // d.denominator) + 1, 10**4)


def test_lean_bracket_of_the_irrational_supremum():
    # Universe.CertificateCut.irrational_bracket
    assert (frobenius(IRRATIONAL), det_norm(IRRATIONAL)) == (F(1, 2), F(2, 81))
    ts = terms(IRRATIONAL, F(79, 500))
    assert _oracle(IRRATIONAL, ts) <= F(102, 125)
    gate = threshold_gate(IRRATIONAL, F(81, 100))
    assert gate is not None
    assert F(81, 100) < visibility_sq(gate, IRRATIONAL) <= _oracle(IRRATIONAL, ts)


def test_validation():
    with pytest.raises(ValueError):
        terms(ATTAINED, 0)
    with pytest.raises(ValueError):
        terms(ATTAINED, F(-1, 2))
    with pytest.raises(TypeError):
        terms(ATTAINED, 0.5)
    with pytest.raises(TypeError):
        above(ATTAINED, 0.5)
    with pytest.raises(ValueError):
        threshold_certificate(((g(),),), F(1))
