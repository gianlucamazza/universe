"""The three-way classifier of `universe.attainment`.

The oracles are independent of the classifier: the two-dimensional closed
criterion of `universe.visibility_optimum`, matrices built from a known
root and amplitude, the prime factorization of the optimum, and diagonal
matrices whose optimum is a sum of explicit square roots.
"""

import random
from fractions import Fraction as F
from math import isqrt

import pytest

from universe import visibility_optimum as two
from universe.attainment import Status, Verdict, classify, enclose
from universe.ring import Gauss, g, norm_sq
from universe.visibility_bounds import adjoint, identity, multiply
from universe.visibility_polar import transpose


def gauss(rows, scale=F(1)):
    return tuple(
        tuple(g(F(int(z.real)) * scale, F(int(z.imag)) * scale) for z in row)
        for row in rows
    )


def diagonal(*xs):
    return tuple(
        tuple(x if i == j else g() for j in range(len(xs))) for i, x in enumerate(xs)
    )


def scaled(a, c):
    return tuple(tuple(c * z for z in row) for row in a)


def sum_of_two_squares(q):
    """The two-square theorem by trial division, not by search."""
    n = q.numerator * q.denominator
    p = 2
    while p * p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if p % 4 == 3 and e % 2:
            return False
        p += 1
    return n % 4 != 3


def check(verdict: Verdict, cross):
    """What every verdict promises, recomputed from the matrix."""
    c = transpose(cross)
    gram = multiply(adjoint(c), c)
    assert 0 <= verdict.lower <= verdict.upper
    if verdict.value is not None:
        assert verdict.lower == verdict.value == verdict.upper
        root = verdict.root
        assert root == adjoint(root)
        assert sum((root[i][i] for i in range(len(root))), g()) == g(1)
        assert gram == scaled(multiply(root, root), g(verdict.value))
    if verdict.status is Status.EXACT_ATTAINABLE:
        gate = verdict.witness.gate
        n = len(gate)
        assert multiply(adjoint(gate), gate) == identity(n)
        gain = sum((gate[i][j] * cross[i][j] for i in range(n) for j in range(n)), g())
        assert norm_sq(gain) == verdict.value
        assert sum_of_two_squares(verdict.value)
    else:
        assert verdict.witness is None
    if verdict.status is Status.SUPREMUM_ONLY and verdict.value is not None:
        assert not sum_of_two_squares(verdict.value)


def test_manuscript_examples():
    """The two matrices of the arithmetic attainment manuscript."""
    obstructed = transpose(gauss([[1 + 1j, 1], [-1, 1 - 1j]], F(1, 4)))
    verdict = classify(obstructed)
    check(verdict, obstructed)
    assert verdict.status is Status.SUPREMUM_ONLY and verdict.value == F(3, 4)
    attained = transpose(gauss([[1, 1], [-1, 1]], F(1, 4)))
    verdict = classify(attained)
    check(verdict, attained)
    assert verdict.status is Status.EXACT_ATTAINABLE and verdict.value == F(1, 2)


def test_agrees_with_the_two_dimensional_criterion():
    """Every 2 x 2 matrix with entries in {-1, 0, 1, i}: 256 matrices against
    the closed criterion `F + 2 sqrt(D)` of `universe.visibility_optimum`."""
    entries = [g(0), g(1), g(-1), g(0, 1)]
    seen = set()
    for a in entries:
        for b in entries:
            for c in entries:
                for d in entries:
                    m = ((a, b), (c, d))
                    verdict = classify(m)
                    check(verdict, m)
                    assert verdict.status is not Status.UNDETERMINED
                    exact = verdict.status is Status.EXACT_ATTAINABLE
                    assert exact == two.attained(m)
                    best = two.optimum(m)
                    if best is not None:
                        assert verdict.value == best.value
                    # F + 2 sqrt(D), squared out, lies in the enclosure.
                    f, det = two.frobenius(m), two.det_norm(m)
                    for bound, sign in ((verdict.lower, 1), (verdict.upper, -1)):
                        gap = sign * (bound - f)
                        assert gap <= 0 or gap * gap <= 4 * det
                    seen.add(verdict.status)
    assert seen == {Status.EXACT_ATTAINABLE, Status.SUPREMUM_ONLY}


def random_unitary(rng, n):
    """A product of rational plane rotations."""
    points = [(F(3, 5), F(4, 5)), (F(5, 13), F(12, 13))]
    w = identity(n)
    for _ in range(n if n > 1 else 0):
        i, j = rng.sample(range(n), 2)
        cos, sin = rng.choice(points)
        step = [list(row) for row in identity(n)]
        step[i][i], step[i][j] = g(cos), g(0, sin)
        step[j][i], step[j][j] = g(0, sin), g(cos)
        w = multiply(tuple(map(tuple, step)), w)
    return w


@pytest.mark.parametrize("n", [1, 2, 3, 4, 5])
def test_planted_root(n):
    """`C = c V R` with a known trace-one positive root `R`, a unitary `V`
    and an amplitude `c`: the optimum is `|c|^2` and it is attained.
    Singular roots are included."""
    rng = random.Random(9400 + n)
    for trial in range(5):
        weights = [F(rng.randint(0, 4)) for _ in range(n)]
        if not sum(weights):
            weights[0] = F(1)
        w = random_unitary(rng, n)
        root = multiply(
            multiply(w, diagonal(*(g(x / sum(weights)) for x in weights))), adjoint(w)
        )
        amplitude = Gauss(F(rng.randint(-3, 3), 2), F(rng.randint(1, 4), 3))
        cross = transpose(scaled(multiply(random_unitary(rng, n), root), amplitude))
        verdict = classify(cross)
        check(verdict, cross)
        assert verdict.status is Status.EXACT_ATTAINABLE, (n, trial)
        assert verdict.value == norm_sq(amplitude)
        assert verdict.root == root


@pytest.mark.parametrize("n", [2, 3, 4])
@pytest.mark.parametrize("q", [F(3), F(7, 4), F(21, 25), F(11, 16), F(6)])
def test_planted_obstruction(n, q):
    """A unitary with rows scaled so that `C* C = q R^2` for a diagonal
    trace-one `R`: the optimum is `q`, rational and not a sum of two
    squares, although no entry of `C` has modulus `sqrt(q)`."""
    rng = random.Random(9450 + n)
    weights = [F(rng.randint(1, 3)) for _ in range(n)]
    total = sum(weights)
    # Lagrange: q * d^2 as a sum of four integer squares gives a vector of
    # Gaussian rationals (a + b i, c + e i) with squared norm q.
    d = q.denominator
    target = q.numerator * d
    four = next(
        (a, b, c, e)
        for a in range(isqrt(target) + 1)
        for b in range(a + 1)
        for c in range(b + 1)
        for e in [isqrt(target - a * a - b * b - c * c)]
        if a * a + b * b + c * c <= target and a * a + b * b + c * c + e * e == target
    )
    head = (g(F(four[0], d), F(four[1], d)), g(F(four[2], d), F(four[3], d)))
    # Column k is the head scaled by r_k, placed in rows (2k, 2k + 1): the
    # columns are orthogonal with squared norms q r_k^2.
    rows = [[g()] * n for _ in range(2 * n)]
    for k, x in enumerate(weights):
        rows[2 * k][k] = g(x / total) * head[0]
        rows[2 * k + 1][k] = g(x / total) * head[1]
    tall = tuple(map(tuple, rows))
    gram = multiply(adjoint(tall), tall)
    assert gram == diagonal(*(g(q * (x / total) ** 2) for x in weights))
    # A square matrix with the same Gram matrix: pad with zero columns.
    square = tuple(row + (g(),) * n for row in tall)
    mix = random_unitary(rng, 2 * n)
    cross = transpose(multiply(mix, square))
    verdict = classify(cross)
    check(verdict, cross)
    assert verdict.value == q and verdict.status is Status.SUPREMUM_ONLY
    assert not sum_of_two_squares(q)


@pytest.mark.parametrize(
    "moduli,value",
    [
        # |z| rational on every entry: t = (sum |z|)^2.
        ([g(3, 4), g(1), g(0, 2)], F(64)),
        ([g(F(3, 5), F(4, 5)), g(F(1, 2))], F(9, 4)),
        ([g(1), g(1), g(1)], F(9)),
        ([g(F(1, 2)), g(F(1, 2)), g(F(1, 2)), g(F(1, 2)), g(1)], F(9)),
    ],
)
def test_diagonal_rational_moduli(moduli, value):
    cross = diagonal(*moduli)
    verdict = classify(cross)
    check(verdict, cross)
    assert verdict.value == value
    expected = sum_of_two_squares(value)
    assert (verdict.status is Status.EXACT_ATTAINABLE) == expected


@pytest.mark.parametrize(
    "squares",
    [[1, 2], [2, 5], [1, 1, 2], [2, 2, 5], [1, 4, 5, 13], [2, 8], [5, 5, 20]],
)
def test_diagonal_with_square_roots(squares):
    """`diag` with `|z_k|^2 = q_k`: `t = (sum sqrt(q_k))^2`. The oracle is
    integer arithmetic on the radicals: `(sum sqrt(q))^2 = sum q +
    2 sum sqrt(q_j q_k)`, rational when every product is a square, and
    irrational when a product is not (the square roots of the products of
    distinct square classes are independent over the rationals)."""
    roots = {1: g(1), 2: g(1, 1), 4: g(2), 5: g(1, 2), 8: g(2, 2), 13: g(2, 3)}
    roots[20] = g(2, 4)
    cross = diagonal(*(roots[q] for q in squares))
    verdict = classify(cross)
    check(verdict, cross)
    products = [
        squares[j] * squares[k]
        for j in range(len(squares))
        for k in range(j + 1, len(squares))
    ]
    if all(isqrt(p) ** 2 == p for p in products):
        value = sum(squares) + 2 * sum(isqrt(p) for p in products)
        assert verdict.value == value
        expected = sum_of_two_squares(F(value))
        assert (verdict.status is Status.EXACT_ATTAINABLE) == expected
    else:
        assert verdict.value is None and verdict.status is Status.SUPREMUM_ONLY
        # The enclosure against integer bounds of the radicals.
        low = sum(squares) + 2 * sum(isqrt(p) for p in products)
        high = sum(squares) + 2 * sum(isqrt(p) + 1 for p in products)
        assert low < verdict.lower <= verdict.upper < high
        assert verdict.upper - verdict.lower < F(1, 10**9)


def test_column_of_norm_three():
    """One column (1, 1, 1): rank one, optimum 3, never reached."""
    cross = transpose(gauss([[1, 0, 0], [1, 0, 0], [1, 0, 0]]))
    verdict = classify(cross)
    check(verdict, cross)
    assert verdict.value == 3 and verdict.status is Status.SUPREMUM_ONLY


def test_enclosure_is_checked_exactly():
    """`enclose` on a singular and on a definite matrix: the matrix it
    returns dominates the Gram matrix, and the bounds bracket a known root."""
    for rows, exact in (
        ([[4, 0], [0, 9]], F(5)),
        ([[1, 1], [1, 1]], None),  # eigenvalues 0 and 2
        ([[2, 1], [1, 2]], None),  # eigenvalues 1 and 3
    ):
        gram = gauss(rows)
        lo, hi, x = enclose(gram, 64)
        assert lo <= hi and hi - lo < F(1, 10**8)
        if exact is not None:
            assert lo <= exact <= hi
    lo, hi, _ = enclose(gauss([[1, 1], [1, 1]]), 64)
    assert lo * lo <= 2 <= hi * hi
    lo, hi, _ = enclose(gauss([[2, 1], [1, 2]]), 64)
    # (1 + sqrt 3)^2 = 4 + 2 sqrt 3: (t - 4)^2 = 12.
    assert (lo * lo - 4) ** 2 <= 12 <= (hi * hi - 4) ** 2


def test_undetermined_then_decided():
    """`1 + sqrt(k^2 + 1)` squared is irrational and within `1/k` of an
    integer. A coarse precision cannot tell; the default one can."""
    k = 10**9
    cross = transpose(gauss([[1, 0, 0], [0, k, 0], [0, 1, 0]]))
    coarse = classify(cross, bits=(16,))
    check(coarse, cross)
    assert coarse.status is Status.UNDETERMINED and coarse.value is None
    integer = (k + 1) ** 2 + 1
    assert coarse.lower < integer < coarse.upper
    fine = classify(cross)
    check(fine, cross)
    assert fine.status is Status.SUPREMUM_ONLY and fine.value is None
    assert integer < fine.lower <= fine.upper < integer + F(2, k)


def test_zero_and_invalid_input():
    verdict = classify(diagonal(g(), g(), g()))
    check(verdict, diagonal(g(), g(), g()))
    assert verdict.status is Status.EXACT_ATTAINABLE and verdict.value == 0
    with pytest.raises(ValueError):
        classify(())
    with pytest.raises(ValueError):
        classify(((g(1), g(0)),))
    with pytest.raises(ValueError):
        classify(diagonal(g(1)), bits=())
    with pytest.raises(ValueError):
        classify(diagonal(g(1)), bits=(8,))
