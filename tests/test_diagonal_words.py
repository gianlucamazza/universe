"""Diagonal cross matrices on any number of words, against independent checks."""

from fractions import Fraction as F
from itertools import permutations, product
from math import isqrt
from random import Random

import pytest

from universe import diagonal_words as dw
from universe.ring import Gauss, g
from universe.visibility_bounds import Certificate

THREE = (g(1), g(1, 1), g(2))  # supremum (3 + √2)², irrational
UNITS = (g(1), g(0, 1), g(2))  # supremum 16, attained
ROOTS = (g(1, 1), g(1, 1), g(2, 2))  # every modulus irrational, supremum 32
FOUR = (g(F(3, 5), F(4, 5)), g(), g(1, 2), g(F(1, 3)))  # supremum (4/3 + √5)²
ZERO = (g(), g(), g())
ALL = [THREE, UNITS, ROOTS, FOUR, ZERO]

# The twelve units of ℤ[i]/5.
UNIT_PHASES = [
    (F(a, 5), F(b, 5))
    for a in range(-5, 6)
    for b in range(-5, 6)
    if a * a + b * b == 25
]


def _norm(z):
    return z.re * z.re + z.im * z.im


def _oracle_below_three(a, b, c, q):
    """Is q < (√a + √b + √c)²? Exact, by repeated squaring, rationals only."""
    if q < 0:
        return True
    if q <= c:  # √q ≤ √c ≤ the sum, with equality only if a = b = 0
        return q < c or a + b > 0
    # √a + √b > √q − √c > 0  ⟺  2√(ab) + 2√(qc) > q + c − a − b
    s = q + c - a - b
    if s < 0:
        return True
    # ⟺  8√(abqc) > s² − 4ab − 4qc
    u = s * s - 4 * a * b - 4 * q * c
    if u < 0:
        return True
    return 64 * a * b * q * c > u * u


def _oracle_bracket(norms, digits):
    """Integer square roots at 10^digits, written with plain integers."""
    scale = 10**digits
    lo = hi = 0
    for a in norms:
        root = isqrt(a.numerator * scale * scale // a.denominator)
        lo += root
        hi += root + 1
    return F(lo * lo, scale * scale), F(hi * hi, scale * scale)


def _oracle_terms(entries, ts):
    """Rebuild the matrix and both costs with plain rationals, no package code."""
    n = len(entries)
    rebuilt = [[[F(0), F(0)] for _ in range(n)] for _ in range(n)]
    a = b = F(0)
    for t in ts:
        assert type(t.d) is F and t.d > 0
        a += t.d * sum(_norm(z) for z in t.x)
        b += t.d * sum(_norm(z) for z in t.y)
        for i, x in enumerate(t.x):
            for j, y in enumerate(t.y):
                rebuilt[i][j][0] += t.d * (x.re * y.re + x.im * y.im)
                rebuilt[i][j][1] += t.d * (x.re * y.im - x.im * y.re)
    for i in range(n):
        for j in range(n):
            want = entries[i] if i == j else g()
            assert rebuilt[i][j] == [want.re, want.im]
    return a * b


def _unitary(w):
    n = len(w)
    for i in range(n):
        for j in range(n):
            re = sum(
                w[k][i].re * w[k][j].re + w[k][i].im * w[k][j].im for k in range(n)
            )
            im = sum(
                w[k][i].re * w[k][j].im - w[k][i].im * w[k][j].re for k in range(n)
            )
            if (re, im) != (int(i == j), 0):
                return False
    return True


def _gain_sq(w, entries):
    re = sum(w[i][i].re * z.re - w[i][i].im * z.im for i, z in enumerate(entries))
    im = sum(w[i][i].re * z.im + w[i][i].im * z.re for i, z in enumerate(entries))
    return re * re + im * im


def test_diag_round_trip_and_rejections():
    assert dw.diagonal(dw.diag(THREE)) == THREE
    assert dw.diag(()) == () and dw.diagonal(()) == ()
    not_diagonal = ((g(1), g(0, 1)), (g(), g(1)))
    with pytest.raises(ValueError):
        dw.diagonal(not_diagonal)
    with pytest.raises(ValueError):
        dw.diagonal(((g(1), g()),))
    with pytest.raises(TypeError):
        dw.diagonal([[g(1)]])
    with pytest.raises(TypeError):
        dw.diag((1, 2))
    with pytest.raises(TypeError):
        dw.diag((g(1), Gauss(0.5, 0)))
    with pytest.raises(TypeError):
        dw.lower([g(1)], 3)
    for bad in (0, -1, 1.5, True):
        with pytest.raises(ValueError):
            dw.lower(THREE, bad)
    with pytest.raises(TypeError):
        dw.below(THREE, 0.5, 10)
    with pytest.raises(TypeError):
        dw.threshold_gate(THREE, True)
    with pytest.raises(ValueError):
        dw.phase(g(1), 2)
    with pytest.raises(ValueError):
        dw.phase(g(1), F(-1, 2))
    with pytest.raises(ValueError):
        dw.terms(THREE, (F(1), F(0), F(1)))
    with pytest.raises(ValueError):
        dw.terms(THREE, (F(1), F(1)))
    with pytest.raises(ValueError):
        dw.gain(dw.diag((g(1),)), THREE)


@pytest.mark.parametrize("entries", ALL)
def test_approximations_bracket_each_modulus(entries):
    for n in (1, 2, 7, 1000):
        for z, r, s in zip(
            entries, dw.lower(entries, n), dw.upper(entries, n), strict=True
        ):
            a = _norm(z)
            assert 0 <= r <= s <= r + F(1, n)
            assert r * r <= a <= s * s
            assert a < (r + F(1, n)) ** 2
            assert s == 0 or (s - F(1, n)) ** 2 < a
            assert (r * n).denominator == 1 and (s * n).denominator == 1


@pytest.mark.parametrize("entries", [THREE, UNITS, ROOTS, ZERO])
def test_three_word_cut_matches_exact_oracle(entries):
    a, b, c = (_norm(z) for z in entries)
    rng = Random(90)
    thresholds = [F(rng.randint(-40, 900), rng.randint(1, 40)) for _ in range(200)]
    thresholds += [F(0), F(16), F(32), F(97, 5), F(98, 5)]
    for q in thresholds:
        want = _oracle_below_three(a, b, c, q)
        w = dw.threshold_gate(entries, q)
        assert (w is not None) == want
        if w is not None:
            assert _unitary(w) and q < _gain_sq(w, entries)
        ts = dw.threshold_certificate(entries, q)
        if ts is not None:
            assert not want and _oracle_terms(entries, ts) < q
        # No rational gap: one of the two exists unless q is the supremum.
        if w is None and ts is None:
            best = dw.maximum(entries)
            assert best is not None and best.value == q


@pytest.mark.parametrize("entries", ALL)
@pytest.mark.parametrize("digits", [1, 6, 30])
def test_bracket_is_narrower_than_the_precision(entries, digits):
    norms = [_norm(z) for z in entries]
    lo, hi = _oracle_bracket(norms, digits + 3)
    assert lo <= hi and hi - lo < F(1, 10**digits)
    step = F(1, 10**digits)
    w = dw.threshold_gate(entries, lo - step)
    ts = dw.threshold_certificate(entries, hi + step)
    assert w is not None and ts is not None
    low, high = _gain_sq(w, entries), _oracle_terms(entries, ts)
    assert lo - step < low <= high < hi + step
    assert high - low < 3 * step
    bound = Certificate(w, ts).verify_matrix(dw.diag(entries))
    assert (bound.lower, bound.upper) == (low, high)
    assert dw.cost(ts) == high


def test_package_bracket_agrees_with_integer_oracle():
    for entries in ALL:
        norms = [_norm(z) for z in entries]
        for digits in (0, 2, 9):
            lo, hi = dw.bracket(entries, 10**digits)
            olo, ohi = _oracle_bracket(norms, digits)
            assert lo == olo and hi <= ohi
            n = 10**digits
            step = F(1, 7 * n * n)
            # `below` against the integer oracle, on both sides of its edge.
            for q in (olo - 1, olo - step, olo, olo + step, ohi, ohi + 1):
                assert dw.below(entries, q, n) == (q < olo)
            # `above` is sound against the oracle: never at or under its
            # lower edge, always beyond its upper edge.
            assert not dw.above(entries, olo, n)
            assert dw.above(entries, ohi + step, n) and dw.above(entries, ohi + 1, n)
            if len(entries) != 3:
                continue
            # With three words the exact cut by squaring decides the truth:
            # a witness below or above is never wrong.
            a, b, c = norms
            rng = Random(91 + digits)
            width = ohi - olo
            around = [olo + width * F(rng.randint(-40, 80), 40) for _ in range(40)]
            fired = [0, 0]
            for q in around:
                truth = _oracle_below_three(a, b, c, q)
                if dw.below(entries, q, n):
                    assert truth
                    fired[0] += 1
                if dw.above(entries, q, n):
                    assert not truth
                    fired[1] += 1
            assert min(fired) > 0


def test_phase_cases():
    for z in (g(3, -4), g(F(-1, 3), F(2, 7)), g(0, -2), g(1, 1)):
        a = _norm(z)
        for r in (F(0), F(1, 9), F(1, 2) * isqrt(a.__floor__())):
            w = dw.phase(z, r)
            assert _norm(w) == 1
            assert w.re * z.re - w.im * z.im >= r
    # The boundary case r² = |z|²: the phase turns z onto the positive axis.
    w = dw.phase(g(3, -4), 5)
    assert (w.re, w.im) == (F(3, 5), F(4, 5)) and w * g(3, -4) == g(5)
    assert dw.phase(g(), 0) == g(1) and dw.phase(g(-2, 1), 0) == g(-1)


def test_maximum_criterion():
    best = dw.maximum(UNITS)
    assert best is not None
    assert best.value == 16 and best.rho == (F(1, 4), F(1, 4), F(1, 2))
    assert _unitary(best.gate) and _gain_sq(best.gate, UNITS) == 16
    # Irrational moduli with rational ratios: the value 32 is 4² + 4².
    best = dw.maximum(ROOTS)
    assert best is not None
    assert best.value == 32 and best.rho == (F(1, 4), F(1, 4), F(1, 2))
    assert _unitary(best.gate) and _gain_sq(best.gate, ROOTS) == 32
    # Strict obstructions: a ratio of squared moduli is not a rational square.
    assert dw.maximum(THREE) is None
    assert dw.maximum(FOUR) is None
    assert dw.maximum((g(1), g(), g(1, 1))) is None
    # Zero entries are allowed, the zero matrix has the trivial maximum.
    best = dw.maximum((g(), g(0, 3), g(4)))
    assert best is not None and best.value == 49 and best.rho == (0, F(3, 7), F(4, 7))
    zero = dw.maximum(ZERO)
    assert zero is not None and zero.value == 0 and _gain_sq(zero.gate, ZERO) == 0
    assert dw.maximum(()) == dw.Maximum(F(0), (), ())


def test_maximum_matches_independent_criterion():
    """The criterion decided with integers: a·b must be a rational square."""

    def square(q):
        n, d = q.numerator, q.denominator
        return n >= 0 and isqrt(n) ** 2 == n and isqrt(d) ** 2 == d

    rng = Random(7)
    seen = set()
    for _ in range(400):
        entries = tuple(
            g(rng.randint(-3, 3), rng.randint(-3, 3)) for _ in range(rng.randint(1, 4))
        )
        norms = [_norm(z) for z in entries if _norm(z) != 0]
        want = all(square(a * norms[0]) for a in norms)
        best = dw.maximum(entries)
        assert (best is not None) == want
        seen.add(want)
        if best is not None and norms:
            assert sum(best.rho) == 1 and all(p >= 0 for p in best.rho)
            for z, p in zip(entries, best.rho, strict=True):
                assert _norm(z) == best.value * p * p
            assert _unitary(best.gate)
            assert _gain_sq(best.gate, entries) == best.value
            # At the maximum neither a better gate nor a cheaper certificate.
            assert dw.threshold_gate(entries, best.value) is None
            assert dw.threshold_certificate(entries, best.value) is None
            exact = dw.terms(entries, best.rho)
            assert _oracle_terms(entries, exact) == best.value
    assert seen == {True, False}


@pytest.mark.parametrize("entries", [THREE, UNITS, ROOTS])
def test_no_monomial_gate_exceeds_the_certificates(entries):
    """10368 unitaries: permutations times phases in ℤ[i]/5."""
    norms = [_norm(z) for z in entries]
    _, hi = _oracle_bracket(norms, 8)
    ts = dw.threshold_certificate(entries, hi + 1)
    assert ts is not None
    ceiling = _oracle_terms(entries, ts)
    best_value = dw.maximum(entries)
    top = F(0)
    count = 0
    for perm in permutations(range(3)):
        for phases in product(UNIT_PHASES, repeat=3):
            w = tuple(
                tuple(g(*phases[i]) if perm[i] == j else g() for j in range(3))
                for i in range(3)
            )
            count += 1
            assert _unitary(w)
            value = _gain_sq(w, entries)
            assert value <= ceiling
            top = max(top, value)
    assert count == 10368
    if best_value is not None:
        assert top <= best_value.value
    else:
        # A finite search stays strictly below every certificate.
        assert top < ceiling
    if entries is UNITS:
        assert top == 16


def test_strict_obstruction_every_gate_is_improved():
    """Lean: Universe.DiagonalWords.Example.no_maximum and improvable."""
    assert dw.maximum(THREE) is None
    value = F(0)
    for _ in range(6):
        w = dw.threshold_gate(THREE, value)
        assert w is not None and _unitary(w)
        better = _gain_sq(w, THREE)
        assert better > value
        value = better
    lo, hi = _oracle_bracket([_norm(z) for z in THREE], 6)
    assert value < hi


def test_lean_bracket_example():
    """Lean: Universe.DiagonalWords.Example.bracket and attained."""
    r = (F(1), F(141, 100), F(2))
    s = (F(1), F(71, 50), F(2))
    assert all(x * x <= _norm(z) <= y * y for z, x, y in zip(THREE, r, s, strict=True))
    w = dw.gate(THREE, r)
    assert _unitary(w) and _gain_sq(w, THREE) > F(97, 5)
    ts = dw.terms(THREE, s)
    assert _oracle_terms(THREE, ts) < F(98, 5)
    assert dw.threshold_gate(THREE, F(97, 5)) is not None
    assert dw.threshold_certificate(THREE, F(98, 5)) is not None
    assert dw.threshold_gate(THREE, F(98, 5)) is None
    assert dw.threshold_certificate(THREE, F(97, 5)) is None
    best = dw.maximum(UNITS)
    assert best is not None and best.value == 16


def test_four_words_and_one_word():
    lo, hi = _oracle_bracket([_norm(z) for z in FOUR], 12)
    w = dw.threshold_gate(FOUR, lo - F(1, 10**9))
    ts = dw.threshold_certificate(FOUR, hi + F(1, 10**9))
    assert w is not None and ts is not None and len(ts) == 4
    assert _unitary(w)
    assert _gain_sq(w, FOUR) <= _oracle_terms(FOUR, ts)
    assert _oracle_terms(FOUR, ts) - _gain_sq(w, FOUR) < F(3, 10**9)
    # One word: the supremum |g|² is always attained.
    one = (g(2, -1),)
    best = dw.maximum(one)
    assert best is not None and best.value == 5 and best.rho == (1,)
    assert dw.threshold_gate(one, 5) is None
    assert dw.threshold_gate(one, F(49, 10)) is not None
    assert dw.threshold_certificate(one, F(51, 10)) is not None
