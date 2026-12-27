"""Independent oracles for the exact witnesses of the rational optimum.

Nothing here reuses the arithmetic of `universe.visibility_optimum` or
`universe.visibility_polar`. Three oracles, all in integers and fractions:

- the squared trace norm t as the largest root of the polynomial whose roots are
  (±σ₁ ± σ₂ ± …)², written from the coefficients of the characteristic polynomial
  of C*C, for dimensions two and three;
- Fermat's criterion for sums of two rational squares, by trial division;
- exhaustive search over finite families of unitaries with entries in ℚ(i).

A finite search bounds nothing from above: it only checks that no enumerated gate
exceeds t, that t is met when a witness exists, and that it is missed otherwise.
"""

from fractions import Fraction as F
from itertools import product
from math import lcm

import pytest

from universe.ring import g
from universe.triple_readers import _amplitudes
from universe.visibility_optimum import optimum, two_squares
from universe.visibility_polar import certify

Z = tuple[int, int]  # a Gaussian integer
Q = tuple[F, F]  # a Gaussian rational


def zmul(a: Z, b: Z) -> Z:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def qmul(a: Q, b: Q) -> Q:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def qadd(a: Q, b: Q) -> Q:
    return (a[0] + b[0], a[1] + b[1])


def qconj(a: Q) -> Q:
    return (a[0], -a[1])


def q(re=0, im=0) -> Q:
    return (F(re), F(im))


def matmul(a, b):
    n = len(a)
    out = []
    for i in range(n):
        row = []
        for j in range(n):
            s = q()
            for k in range(n):
                s = qadd(s, qmul(a[i][k], b[k][j]))
            row.append(s)
        out.append(tuple(row))
    return tuple(out)


def dagger(a):
    n = len(a)
    return tuple(tuple(qconj(a[j][i]) for j in range(n)) for i in range(n))


def transposed(a):
    return tuple(zip(*a, strict=True))


def eye(n):
    return tuple(tuple(q(int(i == j)) for j in range(n)) for i in range(n))


def embed(block, at, n=3):
    """A 2×2 block on the coordinates `at`, identity elsewhere."""
    out = [list(row) for row in eye(n)]
    for i, r in enumerate(at):
        for j, c in enumerate(at):
            out[r][c] = block[i][j]
    return tuple(map(tuple, out))


def to_universe(a):
    return tuple(tuple(g(z[0], z[1]) for z in row) for row in a)


def from_universe(a):
    return tuple(tuple((F(z.re), F(z.im)) for z in row) for row in a)


# Oracle 1: the squared trace norm through squares.


def _det(a) -> Q:
    if len(a) == 2:
        x = qmul(a[0][0], a[1][1])
        y = qmul(a[0][1], a[1][0])
        return (x[0] - y[0], x[1] - y[1])
    total = q()
    for j in range(3):
        minor = tuple(tuple(r[k] for k in range(3) if k != j) for r in a[1:])
        term = qmul(a[0][j], _det(minor))
        sign = -1 if j % 2 else 1
        total = (total[0] + sign * term[0], total[1] + sign * term[1])
    return total


def _real(z: Q) -> F:
    assert z[1] == 0
    return z[0]


def spectrum_data(cross) -> tuple[F, F, F]:
    """tr A, the sum of the principal 2×2 minors of A and det A, for A = C*C."""
    c = transposed(cross)
    a = matmul(dagger(c), c)
    n = len(a)
    p1 = sum((_real(a[i][i]) for i in range(n)), F())
    if n == 2:
        return p1, _real(_det(a)), F()
    minors = F()
    for i, j in ((0, 1), (0, 2), (1, 2)):
        minors += _real(_det(((a[i][i], a[i][j]), (a[j][i], a[j][j]))))
    return p1, minors, _real(_det(a))


def shifted(cross, t: F) -> list[F]:
    """Coefficients in x of r(t + x), r having roots (±σ₁ ± σ₂ ± …)², all real.

    Dimension two: r(s) = (s − F)² − 4D. Dimension three, with e₂ = (s − tr A)/2:
    r(s) = (e₂² − c₂)² − 4 s det A.
    """
    p1, c2, d = spectrum_data(cross)
    if len(cross) == 2:
        return [(t - p1) ** 2 - 4 * c2, 2 * (t - p1), F(1)]
    # e2(x)² − c2 = (x + t − p1)²/4 − c2 = x²/4 + u x/2 + u²/4 − c2, with u = t − p1.
    u = t - p1
    inner = [u * u / 4 - c2, u / 2, F(1, 4)]
    square = [F()] * 5
    for i, a in enumerate(inner):
        for j, b in enumerate(inner):
            square[i + j] += a * b
    square[0] -= 4 * t * d
    square[1] -= 4 * d
    return square


def is_trace_norm_sq(cross, t: F) -> bool:
    """t is the largest root: r(t) = 0 and r(t + x) has no sign change."""
    coefficients = shifted(cross, t)
    return coefficients[0] == 0 and all(c >= 0 for c in coefficients)


# Oracle 2: Fermat's criterion.


def fermat(value: F) -> bool:
    """A rational is a sum of two rational squares iff no prime ≡ 3 (mod 4)
    divides numerator times denominator to an odd power."""
    if value < 0:
        return False
    n = value.numerator * value.denominator
    if n == 0:
        return True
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


def is_square(value: F) -> bool:
    if value < 0:
        return False
    for part in (value.numerator, value.denominator):
        r = round(part**0.5)
        if not any((r + k) ** 2 == part for k in (-1, 0, 1)):
            return False
    return True


# Oracle 3: finite families of unitaries over ℚ(i), kept as integers over d.


def gaussian_integers(norm: int) -> list[Z]:
    r = int(norm**0.5) + 1
    return [
        (x, y)
        for x in range(-r, r + 1)
        for y in range(-r, r + 1)
        if x * x + y * y == norm
    ]


def family_two(d: int) -> list[tuple[Z, Z, Z, Z]]:
    """Every 2×2 unitary with entries in ℤ[i]/d, as numerators (w00, w01, w10, w11)."""
    units = [
        (a, c)
        for na in range(d * d + 1)
        for a in gaussian_integers(na)
        for c in gaussian_integers(d * d - na)
    ]
    out = []
    for a, c in units:
        for b, e in units:
            x, y = zmul((a[0], -a[1]), b), zmul((c[0], -c[1]), e)
            if x[0] + y[0] == 0 and x[1] + y[1] == 0:
                out.append((a, b, c, e))
    return out


FAMILY_5 = family_two(5)
FAMILY_10 = family_two(10)


def best_two(cross, family, d: int) -> F:
    """Largest squared gain |Σ Wᵢⱼ Gᵢⱼ|² over the family."""
    scale = lcm(*(x.denominator for row in cross for z in row for x in z))
    m = [
        (int(z[0] * scale), int(z[1] * scale))
        for row in cross
        for z in row  # row-major, like the family
    ]
    best = 0
    for w in family:
        re = im = 0
        for a, b in zip(w, m, strict=True):
            re += a[0] * b[0] - a[1] * b[1]
            im += a[0] * b[1] + a[1] * b[0]
        best = max(best, re * re + im * im)
    return F(best, (scale * d) ** 2)


def is_unitary(w) -> bool:
    return matmul(dagger(w), w) == eye(len(w))


def gain_sq(w, cross) -> F:
    n = len(w)
    total = q()
    for i in range(n):
        for j in range(n):
            total = qadd(total, qmul(w[i][j], cross[i][j]))
    return total[0] ** 2 + total[1] ** 2


ROTATIONS = (
    ((q(1), q()), (q(), q(1))),
    ((q(), q(1)), (q(1), q())),
    ((q(F(3, 5)), q(F(-4, 5))), (q(F(4, 5)), q(F(3, 5)))),
    ((q(F(4, 5)), q(F(-3, 5))), (q(F(3, 5)), q(F(4, 5)))),
    ((q(F(3, 5)), q(0, F(4, 5))), (q(0, F(4, 5)), q(F(3, 5)))),
    ((q(F(4, 5)), q(0, F(3, 5))), (q(0, F(3, 5)), q(F(4, 5)))),
)
PHASES = (q(1), q(0, 1), q(-1), q(0, -1), q(F(3, 5), F(4, 5)), q(F(4, 5), F(3, 5)))


def family_three():
    """D · R₁₂ · R₂₃ · R₁₂ with small blocks: 7776 unitaries, global phase fixed."""
    for a, b, c in product(ROTATIONS, repeat=3):
        core = matmul(matmul(embed(a, (0, 1)), embed(b, (1, 2))), embed(c, (0, 1)))
        for u, v in product(PHASES, repeat=2):
            yield tuple(
                tuple(qmul(phase, z) for z in row)
                for phase, row in zip((q(1), u, v), core, strict=True)
            )


def best_three(cross) -> F:
    scale = lcm(*(x.denominator for row in cross for z in row for x in z))
    m = [[(int(z[0] * scale), int(z[1] * scale)) for z in row] for row in cross]
    best = 0
    for a, b, c in product(ROTATIONS, repeat=3):
        core = matmul(matmul(embed(a, (0, 1)), embed(b, (1, 2))), embed(c, (0, 1)))
        # Row sums before the diagonal phases, as integers over 125.
        rows = []
        for i in range(3):
            re = im = 0
            for j in range(3):
                w = (int(core[i][j][0] * 125), int(core[i][j][1] * 125))
                re += w[0] * m[i][j][0] - w[1] * m[i][j][1]
                im += w[0] * m[i][j][1] + w[1] * m[i][j][0]
            rows.append((re, im))
        for u, v in product(PHASES, repeat=2):
            pu = (int(u[0] * 5), int(u[1] * 5))
            pv = (int(v[0] * 5), int(v[1] * 5))
            x, y = zmul(pu, rows[1]), zmul(pv, rows[2])
            re = 5 * rows[0][0] + x[0] + y[0]
            im = 5 * rows[0][1] + x[1] + y[1]
            best = max(best, re * re + im * im)
    return F(best, (scale * 625) ** 2)


# Fixtures: cross matrices, none diagonal unless said.

HALF = F(1, 2)
QUARTER = F(1, 4)
# K*K = (3/16)·1: an invertible 2×2 block whose optimum 3/4 is not a norm.
K = ((q(QUARTER, QUARTER), q(QUARTER)), (q(-QUARTER), q(QUARTER, -QUARTER)))
# A positive, non-diagonal, trace-one root over ℚ(i).
ROOT_2 = ((q(F(2, 3)), q(F(1, 6), F(1, 6))), (q(F(1, 6), F(-1, 6)), q(F(1, 3))))
ROOT_2_SINGULAR = ((q(F(4, 5)), q(0, F(2, 5))), (q(0, F(-2, 5)), q(F(1, 5))))


def scaled(a, c: Q):
    return tuple(tuple(qmul(c, z) for z in row) for row in a)


def direct_sum(a, b):
    n, m = len(a), len(b)
    out = [[q()] * (n + m) for _ in range(n + m)]
    for i in range(n):
        for j in range(n):
            out[i][j] = a[i][j]
    for i in range(m):
        for j in range(m):
            out[n + i][n + j] = b[i][j]
    return tuple(map(tuple, out))


def test_oracles_on_known_values():
    # diag(σ₁, σ₂): (σ₁ + σ₂)², with the other root (σ₁ − σ₂)² rejected.
    cross = ((q(2), q()), (q(), q(1)))
    assert is_trace_norm_sq(cross, F(9))
    assert not is_trace_norm_sq(cross, F(1))
    assert not is_trace_norm_sq(cross, F(10))
    cross3 = ((q(3), q(), q()), (q(), q(2), q()), (q(), q(), q(1)))
    assert is_trace_norm_sq(cross3, F(36))
    for wrong in (F(16), F(4), F(0), F(35), F(37)):
        assert not is_trace_norm_sq(cross3, wrong)
    assert [n for n in range(13) if fermat(F(n))] == [0, 1, 2, 4, 5, 8, 9, 10]
    assert fermat(F(9, 2)) and not fermat(F(3, 4)) and not fermat(F(3, 16))
    assert (len(FAMILY_5), len(FAMILY_10)) == (1440, 4320)
    assert all(
        is_unitary(
            tuple(
                tuple(q(F(z[0], 5), F(z[1], 5)) for z in w[i : i + 2]) for i in (0, 2)
            )
        )
        for w in FAMILY_5[::97]
    )
    assert all(is_unitary(w) for i, w in enumerate(family_three()) if i % 389 == 0)


def test_two_squares_matches_fermat():
    for n in range(0, 80):
        for d in range(1, 30):
            value = F(n, d)
            c = two_squares(value)
            assert (c is not None) == fermat(value), value
            if c is not None:
                assert F(c.re) ** 2 + F(c.im) ** 2 == value


def _small_matrices():
    entries = [q(), q(1), q(0, 1), q(HALF), q(HALF, HALF), q(F(1, 3), F(-2, 3))]
    for a, b, c, d in product(entries, repeat=4):
        yield ((a, b), (c, d))


def test_two_words_against_closed_form_and_search():
    """All 1296 cross matrices on a small grid, most of them not diagonal."""
    attained = missed = irrational = 0
    for index, cross in enumerate(_small_matrices()):
        p1, det_norm, _ = spectrum_data(cross)
        found = optimum(to_universe(cross))
        if not is_square(det_norm):
            # t = F + 2√D is irrational: no rational gate can reach it.
            assert found is None
            irrational += 1
            continue
        delta = F(round(det_norm.numerator**0.5), round(det_norm.denominator**0.5))
        assert delta * delta == det_norm
        t = p1 + 2 * delta
        assert is_trace_norm_sq(cross, t)
        assert (found is not None) == fermat(t), cross
        if found is None:
            missed += 1
        else:
            attained += 1
            gate = from_universe(found.gate)
            assert found.value == t
            assert is_unitary(gate)
            assert gain_sq(gate, cross) == t
        if index % 7 == 0:
            best = best_two(cross, FAMILY_5, 5)
            assert best <= t
            if found is None:
                assert best < t
    assert attained > 300 and missed > 50 and irrational > 300


@pytest.mark.parametrize(
    "amplitude", [q(F(2, 7), F(3, 7)), q(1), q(F(1, 2), F(-1, 2)), q(F(3, 5), F(4, 5))]
)
def test_two_words_search_meets_the_optimum(amplitude):
    """C = V*(cR) with V in the family: the search finds exactly |c|²."""
    t = amplitude[0] ** 2 + amplitude[1] ** 2
    for index in (11, 407, 902, 1290, 1433):
        w = FAMILY_5[index]
        v = tuple(
            tuple(q(F(z[0], 5), F(z[1], 5)) for z in w[i : i + 2]) for i in (0, 2)
        )
        for root in (ROOT_2, ROOT_2_SINGULAR):
            c = matmul(dagger(v), scaled(root, amplitude))
            cross = transposed(c)
            assert is_trace_norm_sq(cross, t)
            assert best_two(cross, FAMILY_5, 5) == t
            found = optimum(to_universe(cross))
            assert found is not None and found.value == t
            assert gain_sq(from_universe(found.gate), cross) == t
            polar = certify(to_universe(cross), to_universe(root), t)
            assert polar is not None and polar.verify(to_universe(cross)) == t
            assert is_unitary(from_universe(polar.gate))
            assert gain_sq(from_universe(polar.gate), cross) == t


def test_two_words_strict_obstructions():
    """Invertible and not diagonal: t = 3/16 is rational and no gate reaches it."""
    for root in (ROOT_2, ROOT_2_SINGULAR):
        c = matmul(K, root)
        cross = transposed(c)
        t = F(3, 16)
        assert is_trace_norm_sq(cross, t)
        assert not fermat(t)
        assert optimum(to_universe(cross)) is None
        assert certify(to_universe(cross), to_universe(root), t) is None
        best = best_two(cross, FAMILY_10, 10)
        assert F(9, 10) * t < best < t
    # A wrong value is a malformed certificate, not an obstruction.
    with pytest.raises(ValueError):
        certify(
            to_universe(transposed(matmul(K, ROOT_2))), to_universe(ROOT_2), F(1, 4)
        )


def test_irrational_supremum_has_no_witness():
    """The cut example: sup = 1/2 + 2√2/9 is a root of r but not a rational."""
    cut = ((q(F(1, 6), F(-1, 6)), q()), (q(), q(F(2, 3))))
    v = ((q(F(3, 5)), q(0, F(4, 5))), (q(0, F(4, 5)), q(F(3, 5))))
    for cross in (cut, transposed(matmul(v, transposed(cut)))):
        p1, det_norm, _ = spectrum_data(cross)
        assert (p1, det_norm) == (HALF, F(2, 81))
        assert not is_square(det_norm)
        assert optimum(to_universe(cross)) is None
        best = best_two(cross, FAMILY_10, 10)
        # best < 1/2 + 2√2/9, through squares.
        assert best > p1 and (best - p1) ** 2 < 4 * det_norm


def _three_examples():
    root = direct_sum(ROOT_2, ((q(),),))
    full = (
        (q(HALF), q(F(1, 8), F(1, 8)), q()),
        (q(F(1, 8), F(-1, 8)), q(F(1, 4)), q(0, F(1, 8))),
        (q(), q(0, F(-1, 8)), q(F(1, 4))),
    )
    gates = [w for i, w in enumerate(family_three()) if i % 1291 == 5]
    return root, full, gates


def test_three_words_search_meets_the_optimum():
    singular, full, gates = _three_examples()
    amplitude = q(F(2, 5), F(-1, 5))
    t = F(1, 5)
    assert len(gates) == 7
    for v in gates:
        for root in (singular, full):
            c = matmul(dagger(v), scaled(root, amplitude))
            cross = transposed(c)
            assert any(cross[i][j] != q() for i in range(3) for j in range(3) if i != j)
            assert is_trace_norm_sq(cross, t)
            assert best_three(cross) == t
            polar = certify(to_universe(cross), to_universe(root), t)
            assert polar is not None and polar.verify(to_universe(cross)) == t
            gate = from_universe(polar.gate)
            assert is_unitary(gate) and gain_sq(gate, cross) == t


def test_three_words_strict_obstructions():
    """Singular 3×3 matrices with rational optimum 3/16 or 3/4 and no maximum."""
    singular, _, gates = _three_examples()
    block = direct_sum(K, ((q(1),),))
    for v in gates[:3]:
        c = matmul(v, matmul(block, singular))
        cross = transposed(c)
        t = F(3, 16)
        assert is_trace_norm_sq(cross, t) and not fermat(t)
        assert certify(to_universe(cross), to_universe(singular), t) is None
        assert best_three(cross) < t
    # Rank one, the example of the note: one column (1/2, 1/2, 1/2).
    rank_one = ((q(HALF),) * 3, (q(),) * 3, (q(),) * 3)
    unit = direct_sum(((q(1),),), ((q(), q()), (q(), q())))
    assert is_trace_norm_sq(rank_one, F(3, 4)) and not fermat(F(3, 4))
    assert certify(to_universe(rank_one), to_universe(unit), F(3, 4)) is None
    assert best_three(rank_one) < F(3, 4)


def test_three_words_zero_and_odd_invertible():
    zero = ((q(),) * 3,) * 3
    third = scaled(eye(3), q(F(1, 3)))
    assert is_trace_norm_sq(zero, F(0))
    witness = certify(to_universe(zero), to_universe(third), F(0))
    assert witness is not None and witness.verify(to_universe(zero)) == 0
    assert best_three(zero) == 0
    # Odd dimension, invertible: a rational optimum is a norm (det argument).
    _, full, gates = _three_examples()
    for amplitude in (q(1), q(F(1, 2), F(1, 2)), q(F(2, 3), F(1, 3))):
        t = amplitude[0] ** 2 + amplitude[1] ** 2
        cross = transposed(matmul(dagger(gates[1]), scaled(full, amplitude)))
        assert _det(cross) != q()
        assert is_trace_norm_sq(cross, t) and fermat(t)
        assert certify(to_universe(cross), to_universe(full), t) is not None


def test_even_dimension_direct_sum_obstruction():
    """Two copies of the invertible block: t = 3/4 in dimension four, no maximum."""
    c = direct_sum(matmul(K, ROOT_2), matmul(K, ROOT_2))
    root = scaled(direct_sum(ROOT_2, ROOT_2), q(HALF))
    cross = to_universe(transposed(c))
    assert not fermat(F(3, 4))
    assert certify(cross, to_universe(root), F(3, 4)) is None
    with pytest.raises(ValueError):
        certify(cross, to_universe(root), F(3, 16))


def test_record_law_needs_an_ancilla():
    """Mass 3/4: no single amplitude over ℚ(i), two with an unread bit."""
    assert two_squares(F(3, 4)) is None and not fermat(F(3, 4))
    a, b = _amplitudes(F(3, 4))
    assert F(a.re) ** 2 + F(a.im) ** 2 + F(b.re) ** 2 + F(b.im) ** 2 == F(3, 4)
    for n in range(0, 40):
        for d in range(1, 12):
            a, b = _amplitudes(F(n, d))
            total = F(a.re) ** 2 + F(a.im) ** 2 + F(b.re) ** 2 + F(b.im) ** 2
            assert total == F(n, d)
