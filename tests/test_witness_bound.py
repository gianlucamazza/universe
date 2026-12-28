"""Proved size bounds of the explicit witnesses, against independent checks."""

from fractions import Fraction as F
from math import isqrt
from random import Random

import pytest

from universe.ring import g
from universe.witness_bound import (
    certificate_bound,
    certificate_height,
    gate_bound,
    gate_height,
    height,
    integer_form,
    point,
    small_certificate,
    small_gate,
)
from universe.witness_size import certificate_bits, gate_bits

ZERO = ((g(), g()), (g(), g()))
ATTAINED = ((g(F(12, 25)), g()), (g(), g(0, F(12, 25))))
IRRATIONAL = ((g(F(1, 6), F(-1, 6)), g()), (g(), g(F(2, 3))))
OBSTRUCTED = ((g(F(1, 4), F(1, 4)), g(F(-1, 4))), (g(F(1, 4)), g(F(1, 4), F(-1, 4))))
RANK_ONE = ((g(1, 1), g(1)), (g(), g()))
NAMED = {
    "attained": ATTAINED,
    "irrational": IRRATIONAL,
    "obstructed": OBSTRUCTED,
    "rank one": RANK_ONE,
}
ALL = [ZERO, *NAMED.values()]

# digits -> (certificate bits, gate bits) of the largest integer, as produced.
MEASURED = {
    "attained": {10: (86, 1), 20: (152, 1), 40: (285, 1), 80: (551, 1)},
    "irrational": {10: (71, 289), 20: (142, 540), 40: (275, 1088), 80: (529, 2149)},
    "obstructed": {10: (75, 213), 20: (141, 413), 40: (274, 810), 80: (540, 1605)},
    "rank one": {10: (67, 61), 20: (133, 131), 40: (266, 265), 80: (532, 535)},
}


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


def _invariants(m):
    """F and D from the eight rational coordinates, without the package."""
    (a, b), (c, d) = (((z.re, z.im) for z in row) for row in m)
    f = sum(x * x + y * y for x, y in (a, b, c, d))
    re = a[0] * d[0] - a[1] * d[1] - b[0] * c[0] + b[1] * c[1]
    im = a[0] * d[1] + a[1] * d[0] - b[0] * c[1] - b[1] * c[0]
    return f, re * re + im * im


def _supremum_bracket(m, digits):
    """Rationals lo ≤ F + 2√D ≤ hi, from an integer square root."""
    f, d = _invariants(m)
    scale = 10**digits
    low = isqrt(d.numerator * scale * scale // d.denominator)
    return f + F(2 * low, scale), f + F(2 * (low + 1), scale)


def _cost(m, ts):
    """Rebuild the matrix and both costs with plain rationals."""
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


def _gain(m, w):
    """Check unitarity entry by entry and return |Σ Wᵢⱼ Gᵢⱼ|²."""
    for j in range(2):
        for k in range(2):
            re = sum(
                w[i][j].re * w[i][k].re + w[i][j].im * w[i][k].im for i in range(2)
            )
            im = sum(
                w[i][j].re * w[i][k].im - w[i][j].im * w[i][k].re for i in range(2)
            )
            assert (re, im) == (int(j == k), 0)
    re = sum(
        w[i][j].re * m[i][j].re - w[i][j].im * m[i][j].im
        for i in range(2)
        for j in range(2)
    )
    im = sum(
        w[i][j].re * m[i][j].im + w[i][j].im * m[i][j].re
        for i in range(2)
        for j in range(2)
    )
    return re * re + im * im


def _check(m, n):
    """Every clause of the two Lean statements, with independent arithmetic."""
    scale, bound = integer_form(m)
    f, d = _invariants(m)
    sigma, ts = small_certificate(m, n)
    cost = _cost(m, ts)
    assert sigma >= 0 and sigma * sigma <= d
    assert cost <= f + 2 * sigma + F(2, n)
    assert certificate_height(ts) <= certificate_bound(scale, bound, n)
    witness = small_gate(m, n)
    gain = _gain(m, witness.gate)
    rho, r = witness.rho, witness.r
    assert rho >= 0 and r >= 0
    assert d < (rho + F(1, n)) ** 2
    assert f + 2 * rho < (r + F(1, n)) ** 2
    assert r * r <= gain <= cost
    assert gate_height(witness.gate) <= gate_bound(bound, n)
    # Consequence of the clauses: the bracket closes like 1/N.
    assert cost - gain < F(4 + 2 * r, n) + F(1, n * n)
    return gain, cost


def test_height_and_integer_form():
    assert height(F(0)) == 1 and height(F(-8, 3)) == 8 and height(F(1, 1024)) == 1024
    assert integer_form(ZERO) == (1, 1)
    assert integer_form(ATTAINED) == (25, 12)
    assert integer_form(OBSTRUCTED) == (4, 1)
    assert integer_form(((g(F(1, 2), F(-5, 3)), g(7)), (g(), g(0, F(1, 4))))) == (
        12,
        84,
    )


def test_height_against_an_independent_gcd():
    # Mirror of Universe.WitnessBound.height_reduced: the height is that of
    # the reduced fraction, with the gcd computed here by Euclid on plain
    # integers.
    def euclid(a, b):
        while b:
            a, b = b, a % b
        return a

    rng = Random(3)
    reducible = 0
    for _ in range(300):
        p, q = rng.randint(-500, 500), rng.randint(1, 500)
        d = euclid(abs(p), q)
        reducible += d > 1
        assert height(F(p, q)) == max(abs(p) // d, q // d) <= max(abs(p), q)
    assert reducible > 50


@pytest.mark.parametrize("m", ALL)
@pytest.mark.parametrize("n", [1, 2, 7, 10**3, 10**12, 10**40])
def test_statements_on_fixed_matrices(m, n):
    _check(m, n)


def test_statements_on_random_matrices():
    rng = Random(90)
    seen_non_diagonal = 0
    for _ in range(150):
        m = _random_matrix(rng)
        seen_non_diagonal += not (m[0][1].is_zero() and m[1][0].is_zero())
        for n in (1, 3, 10**6):
            _check(m, n)
    assert seen_non_diagonal > 140


@pytest.mark.parametrize("m", ALL)
def test_bracket_contains_the_supremum(m):
    lo, hi = _supremum_bracket(m, 60)
    for digits in (1, 6, 30):
        gain, cost = _check(m, 10**digits)
        assert gain <= hi and lo <= cost
        assert cost - gain < F(12, 10**digits)


def test_exact_gate_when_the_root_is_rational():
    # det = 144i/625: the integer roots are exact and the gate has entries 0, ±1, ±i.
    for n in (1, 10, 10**9):
        witness = small_gate(ATTAINED, n)
        assert gate_height(witness.gate) == 1
        assert _gain(ATTAINED, witness.gate) == F(576, 625)
    lo, hi = _supremum_bracket(ATTAINED, 20)
    assert lo == F(576, 625) < hi


@pytest.mark.parametrize("name", sorted(MEASURED))
def test_recorded_sizes_and_tightness(name):
    m = NAMED[name]
    scale, bound = integer_form(m)
    for digits, expected in MEASURED[name].items():
        n = 10**digits
        ts = small_certificate(m, n)[1]
        produced = certificate_height(ts).bit_length()
        gate = gate_height(small_gate(m, n).gate).bit_length()
        assert (produced, gate) == expected
        # The certificate bound is tight up to a constant factor below 2³².
        proved = certificate_bound(scale, bound, n).bit_length()
        assert 0 <= proved - produced <= 32
        assert gate <= gate_bound(bound, n).bit_length()


def test_gate_exponent_is_reached():
    # On the irrational example the gate grows like N⁸, the proved exponent.
    _, bound = integer_form(IRRATIONAL)
    for digits in (10, 20, 40, 80, 160):
        n = 10**digits
        gate = gate_height(small_gate(IRRATIONAL, n).gate).bit_length()
        assert 0 <= gate_bound(bound, n).bit_length() - gate <= 64


def test_against_the_measured_construction():
    # Certificates are always smaller than those of the square separator.
    # Gates are smaller in two cases and larger in the obstructed one.
    for name, m in NAMED.items():
        for digits in (10, 20, 40):
            n = 10**digits
            new = certificate_height(small_certificate(m, n)[1]).bit_length()
            assert new < certificate_bits(m, digits)
            gate = gate_height(small_gate(m, n).gate).bit_length()
            old = gate_bits(m, digits)
            if name in ("attained", "irrational", "rank one"):
                assert gate < old
            else:
                assert gate > old


def test_point():
    rng = Random(5)
    zero = F(0)
    assert point(zero, zero, zero, zero, zero) == (g(1), g())
    for _ in range(300):
        a, b, c, d = (F(rng.randint(-9, 9), rng.randint(1, 9)) for _ in range(4))
        norm = a * a + b * b + c * c + d * d
        r = F(isqrt(int(norm * 400)), 20)
        assert r * r <= norm
        x, y = point(a, b, c, d, r)
        assert x.re**2 + x.im**2 + y.re**2 + y.im**2 == 1
        assert r <= a * x.re + b * x.im + c * y.re + d * y.im
        flat = point(a, b, zero, zero, zero)
        assert flat[1] == g()


def test_validation():
    for bad in (0, -1, True, 1.5, "3"):
        with pytest.raises(ValueError):
            small_certificate(ATTAINED, bad)
        with pytest.raises(ValueError):
            small_gate(ATTAINED, bad)
    three = tuple(tuple(g() for _ in range(3)) for _ in range(3))
    floats = ((g(), g()), (g(), type(g())(0.5, 0)))
    for bad_matrix in (three, floats, ((g(),), (g(),)), ()):
        with pytest.raises(ValueError):
            integer_form(bad_matrix)
        with pytest.raises(ValueError):
            small_gate(bad_matrix, 3)
        with pytest.raises(ValueError):
            small_certificate(bad_matrix, 3)
