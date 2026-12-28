"""Rank-one cross matrices in any dimension, against independent oracles.

The oracles below use pairs of fractions and integers only, with none of the
package arithmetic:

- the value t as the squared Frobenius norm, which for a matrix whose 2×2
  minors all vanish is the squared trace norm;
- Fermat's criterion for sums of two rational squares, by trial division;
- exact unitarity and gain, recomputed entry by entry;
- an exhaustive search over every 3×3 unitary whose first row has entries in
  ℤ[i]/5, built here by a reflection.

A finite search bounds nothing from above. It checks that no enumerated gate
exceeds t and that t is missed when the criterion fails.
"""

from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random

import pytest

from universe.rank_one import (
    exchange,
    factor,
    gain,
    identity,
    is_unitary,
    maximum_gate,
    outer,
    threshold_gate,
    value,
)
from universe.ring import Gauss, g

Q = tuple[F, F]


def q(z) -> Q:
    assert type(z.re) is F and type(z.im) is F
    return (z.re, z.im)


def qmul(a: Q, b: Q) -> Q:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def qadd(a: Q, b: Q) -> Q:
    return (a[0] + b[0], a[1] + b[1])


def qconj(a: Q) -> Q:
    return (a[0], -a[1])


def qnorm(a: Q) -> F:
    return a[0] * a[0] + a[1] * a[1]


ZERO: Q = (F(0), F(0))
ONE: Q = (F(1), F(0))


def plain(m):
    return [[q(z) for z in row] for row in m]


def oracle_value(m) -> F:
    """Squared Frobenius norm, after checking that every 2×2 minor vanishes."""
    p = plain(m)
    n = len(p)
    for i, k in product(range(n), repeat=2):
        for j, h in product(range(n), repeat=2):
            assert qmul(p[i][j], p[k][h]) == qmul(p[i][h], p[k][j])
    return sum((qnorm(z) for row in p for z in row), F(0))


def oracle_two_squares(t: F) -> bool:
    """Fermat: n/d is a sum of two rational squares iff every prime ≡ 3 mod 4
    divides n·d to an even power."""
    if t < 0:
        return False
    n = t.numerator * t.denominator
    if n == 0:
        return True
    p = 2
    while p * p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if p % 4 == 3 and e % 2 == 1:
            return False
        p += 1
    return n % 4 != 3


def oracle_unitary(w) -> bool:
    p = plain(w)
    n = len(p)
    for i, j in product(range(n), repeat=2):
        s = ZERO
        for k in range(n):
            s = qadd(s, qmul(qconj(p[k][i]), p[k][j]))
        if s != (ONE if i == j else ZERO):
            return False
    return True


def oracle_gain(w, m) -> F:
    pw, pm = plain(w), plain(m)
    s = ZERO
    for i, j in product(range(len(pm)), repeat=2):
        s = qadd(s, qmul(pw[i][j], pm[i][j]))
    return qnorm(s)


HALVES = outer((g(1), g(), g()), (g(F(1, 2)),) * 3)  # Universe.RankOne.three_quarters
MIXED3 = outer((g(1, 1), g(0, 2), g(F(1, 2))), (g(2, -1), g(2), g(0, F(1, 3))))
MIXED4 = outer(
    (g(1, 1), g(0, 2), g(3), g(F(1, 2))),
    (g(2, -1), g(1), g(0, F(1, 3)), g(1, 1)),
)
OBSTRUCTED4 = outer((g(1), g(1), g(1), g()), (g(F(1, 2)), g(), g(), g(0, F(1, 2))))
ZERO3 = outer((g(),) * 3, (g(1), g(2), g(3)))
CASES = [HALVES, MIXED3, MIXED4, OBSTRUCTED4, ZERO3]


def _random_rank_one(rng, n):
    def entry():
        return g(
            F(rng.randint(-4, 4), rng.randint(1, 3)),
            F(rng.randint(-4, 4), rng.randint(1, 3)),
        )

    return outer(tuple(entry() for _ in range(n)), tuple(entry() for _ in range(n)))


def test_examples_are_not_diagonal_and_have_the_stated_values():
    for m in (MIXED3, MIXED4, OBSTRUCTED4):
        n = len(m)
        assert any(not m[i][j].is_zero() for i in range(n) for j in range(n) if i != j)
    assert value(HALVES) == oracle_value(HALVES) == F(3, 4)
    assert value(MIXED3) == oracle_value(MIXED3) == F(1025, 18)
    assert value(MIXED4) == oracle_value(MIXED4) == F(4453, 36)
    assert value(OBSTRUCTED4) == oracle_value(OBSTRUCTED4) == F(3, 2)
    assert value(ZERO3) == 0


@pytest.mark.parametrize("m", CASES)
def test_factor_rebuilds_the_matrix(m):
    x, y = factor(m)
    assert outer(x, y) == m
    assert plain(m) == [[qmul(qconj(q(a)), q(b)) for b in y] for a in x]


@pytest.mark.parametrize("m", CASES)
def test_maximum_exists_exactly_when_the_value_is_a_norm(m):
    t = oracle_value(m)
    w = maximum_gate(m)
    assert (w is not None) == oracle_two_squares(t)
    if w is not None:
        assert oracle_unitary(w) and oracle_gain(w, m) == t


def test_expected_verdicts():
    assert maximum_gate(HALVES) is None  # 3/4
    assert maximum_gate(OBSTRUCTED4) is None  # 3/2
    assert maximum_gate(MIXED3) is not None  # 1025/18 = 2·5²·41/6²
    assert maximum_gate(MIXED4) is not None  # 4453/36, 4453 = 61·73
    assert maximum_gate(ZERO3) == identity(3)


def test_random_matrices_agree_with_fermat():
    rng = Random(90)
    seen = {True: 0, False: 0}
    for _ in range(150):
        n = rng.choice((2, 3, 4))
        m = _random_rank_one(rng, n)
        t = oracle_value(m)
        assert value(m) == t
        w = maximum_gate(m)
        verdict = oracle_two_squares(t)
        seen[verdict] += 1
        assert (w is not None) == verdict
        if w is not None:
            assert oracle_unitary(w) and oracle_gain(w, m) == t
        # The identity never exceeds t.
        assert oracle_gain(identity(n), m) <= t
    assert min(seen.values()) >= 20


@pytest.mark.parametrize("m", [HALVES, MIXED3, MIXED4, OBSTRUCTED4])
def test_threshold_gates_come_arbitrarily_close(m):
    t = oracle_value(m)
    for k in (1, 6, 30):
        w = threshold_gate(m, t - F(1, 10**k))
        assert w is not None and oracle_unitary(w)
        got = oracle_gain(w, m)
        assert t - F(1, 10**k) < got <= t
        if not oracle_two_squares(t):
            assert got < t
    assert threshold_gate(m, t) is None
    assert threshold_gate(m, t + 1) is None
    assert threshold_gate(m, -1) is not None


def test_threshold_edge_cases():
    assert threshold_gate(ZERO3, 0) is None
    assert threshold_gate(ZERO3, F(-1, 2)) is not None
    one = ((g(1, 2),),)
    assert value(one) == 5 and threshold_gate(one, 5) is None
    assert threshold_gate(one, 4) == identity(1)
    assert oracle_gain(maximum_gate(one), one) == 5


def _gaussian_integers(norm):
    r = isqrt(norm) + 1
    return [
        (a, b)
        for a in range(-r, r + 1)
        for b in range(-r, r + 1)
        if a * a + b * b == norm
    ]


def _unit_rows(den):
    """Every (a, b, c) of Gaussian integers with |a|² + |b|² + |c|² = den²."""
    total = den * den
    by_norm = {k: _gaussian_integers(k) for k in range(total + 1)}
    for na in range(total + 1):
        for nb in range(total + 1 - na):
            yield from product(by_norm[na], by_norm[nb], by_norm[total - na - nb])


def _reflection(row: list[Q]) -> list[list[Q]] | None:
    """A unitary whose first row is `row`, by a reflection written here.

    U = 1 − w w†/⟨w, e₀⟩ with w = e₀ − conj(row) sends e₀ to conj(row), and then
    U† has first row `row`. Returns None when the row is already e₀.
    """
    target = [qconj(z) for z in row]
    w = [
        qadd((ONE if i == 0 else ZERO), (-target[i][0], -target[i][1]))
        for i in range(3)
    ]
    d = qconj(w[0])
    if d == ZERO:
        return None
    k = (d[0] / qnorm(d), -d[1] / qnorm(d))
    u = [
        [
            qadd(
                ONE if i == j else ZERO,
                tuple(-c for c in qmul(qmul(w[i], qconj(w[j])), k)),
            )
            for j in range(3)
        ]
        for i in range(3)
    ]
    return [[qconj(u[j][i]) for j in range(3)] for i in range(3)]


def test_exhaustive_search_stays_strictly_below_three_quarters():
    pm = plain(HALVES)
    best, count = F(0), 0
    for row in _unit_rows(5):
        w = _reflection([(F(a, 5), F(b, 5)) for a, b in row])
        if w is None:
            continue
        count += 1
        # Unitarity, with the arithmetic of this file.
        for i, j in product(range(3), repeat=2):
            s = ZERO
            for k in range(3):
                s = qadd(s, qmul(qconj(w[k][i]), w[k][j]))
            assert s == (ONE if i == j else ZERO)
        s = ZERO
        for i, j in product(range(3), repeat=2):
            s = qadd(s, qmul(w[i][j], pm[i][j]))
        best = max(best, qnorm(s))
    assert count == 7811
    assert best == F(73, 100) < F(3, 4)
    # The threshold gate of the package does better than the whole family.
    w = threshold_gate(HALVES, F(74, 100))
    assert w is not None and F(74, 100) < oracle_gain(w, HALVES) < F(3, 4)


def test_exchange():
    a = (g(1, 1), g(0, 2), g(3))
    b = (g(3), g(1, -1), g(2))
    u = exchange(a, b)
    assert oracle_unitary(u) and is_unitary(u)
    image = []
    for row in u:
        s = ZERO
        for z, c in zip(row, a, strict=True):
            s = qadd(s, qmul(q(z), q(c)))
        image.append(s)
    assert image == [q(z) for z in b]
    assert exchange(a, a) == identity(3)
    with pytest.raises(ValueError):
        exchange(a, (g(1), g(), g()))
    with pytest.raises(ValueError):
        exchange(a, (g(1), g()))


def oracle_inner(x, w, y) -> Q:
    """⟨x, W y⟩ = Σᵢ conj(xᵢ) (W y)ᵢ, on pairs of fractions."""
    total = ZERO
    for xi, row in zip(x, plain(w), strict=True):
        image = ZERO
        for entry, yj in zip(row, y, strict=True):
            image = qadd(image, qmul(entry, q(yj)))
        total = qadd(total, qmul(qconj(q(xi)), image))
    return total


def test_gain_is_the_inner_product():
    """`gain(W, outer(x, y)) = ⟨x, W y⟩`, for the vectors that built the
    matrix and for those returned by `factor`."""
    rng = Random(5)

    def entry():
        return g(
            F(rng.randint(-4, 4), rng.randint(1, 3)),
            F(rng.randint(-4, 4), rng.randint(1, 3)),
        )

    e1 = (g(1), g(), g())
    gates = [
        identity(3),
        exchange(e1, (g(F(3, 5)), g(0, F(4, 5)), g())),
        exchange(e1, (g(), g(F(5, 13)), g(0, F(-12, 13)))),
        exchange((g(1, 1), g(0, 2), g(3)), (g(3), g(1, -1), g(2))),
        # Not unitary: the identity is bilinear and needs no gate.
        tuple(tuple(g(i + 1, j - i) for j in range(3)) for i in range(3)),
    ]
    distinct = set()
    for _ in range(20):
        x = tuple(entry() for _ in range(3))
        y = tuple(entry() for _ in range(3))
        m = outer(x, y)
        fx, fy = factor(m)
        maximal = maximum_gate(m)
        for w in gates + ([maximal] if maximal is not None else []):
            value_ = q(gain(w, m))
            assert value_ == oracle_inner(x, w, y)
            assert value_ == oracle_inner(fx, w, fy)
            assert qnorm(value_) == oracle_gain(w, m)
            distinct.add(value_)
    assert len(distinct) > 60


def test_malformed_inputs():
    rank_two = ((g(1), g()), (g(), g(1)))
    not_square = ((g(1), g()),)
    for bad in (rank_two, ((g(1), g(2)), (g(2), g(5)))):
        for f in (factor, value, maximum_gate):
            with pytest.raises(ValueError):
                f(bad)
        with pytest.raises(ValueError):
            threshold_gate(bad, 0)
    for bad in (not_square, (), ((1, 0), (0, 0)), [[g(1)]], ((Gauss(1.0, 0.0),),)):
        for f in (factor, value, maximum_gate, is_unitary):
            with pytest.raises(ValueError):
                f(bad)
    with pytest.raises(ValueError):
        outer((g(1),), (g(1), g(2)))
    with pytest.raises(ValueError):
        gain(identity(2), HALVES)
    for bad in (0.5, True, "1"):
        with pytest.raises(TypeError):
            threshold_gate(HALVES, bad)
    assert not is_unitary(((g(1), g(1)), (g(), g(1))))
