"""Block records against random rational effects, and thresholds as cuts.

Mirrors `Universe.BlockEffects`.
"""

import random
from fractions import Fraction as F
from itertools import product

import pytest

from universe.block_effects import (
    accept,
    configs,
    cut_effect,
    distance_sq,
    error_sum,
    gain,
    gram_effect,
    is_effect,
    is_psd,
    lower_bound,
    optimum,
    parity_effect,
    reachable,
    reaches,
    reduced,
    response,
    trace,
    two_state_gap,
    valid,
)
from universe.block_records import block_records
from universe.ring import Gauss, norm_sq

AMPLITUDES = [(F(4, 5), F(3, 5)), (F(1), F(0)), (F(12, 13), F(-5, 13)), (F(3), F(1))]
# (hidden bits, visible bits) per block.
BLIND = [((1,), (1,)), ((1, 1), (1, 0)), ((1, 1, 1), (1, 1, 0)), ((2, 1), (0, 2))]
READABLE = [
    ((0,), (1,)),
    ((0, 0), (2, 1)),
    ((1, 0), (1, 1)),
    ((0, 2), (1, 0)),
    ((2, 2, 0), (0, 0, 1)),
    ((1, 0, 0), (1, 2, 1)),
    ((1, 0, 2), (0, 2, 0)),
]


def rational(rng):
    return F(rng.randint(-6, 6), rng.randint(1, 5))


def effects(n, rng, count=12):
    """Random rational effects: Gram matrices, their complements, mixtures."""
    out = [
        [[F(0)] * n for _ in range(n)],
        [[F(int(i == j)) for j in range(n)] for i in range(n)],
    ]
    while len(out) < count:
        rows = [[rational(rng) for _ in range(n)] for _ in range(rng.randint(1, n))]
        if all(x == 0 for row in rows for x in row):
            continue
        m = gram_effect(rows)
        out.append(m)
        out.append([[F(int(i == j)) - m[i][j] for j in range(n)] for i in range(n)])
        k = rng.randrange(n)
        mixed = [[m[i][j] / 2 for j in range(n)] for i in range(n)]
        mixed[k][k] += F(1, 2)
        out.append(mixed)
    return out


def test_effects_are_effects():
    rng = random.Random(1)
    for m in effects(4, rng):
        assert is_effect(m)
    assert not is_psd([[F(1), F(2)], [F(2), F(1)]])
    assert not is_effect([[F(2), F(0)], [F(0), F(0)]])
    assert not is_psd([[F(0), F(1)], [F(1), F(1)]])


@pytest.mark.parametrize("a,b", AMPLITUDES)
@pytest.mark.parametrize("hidden,visible", BLIND + READABLE)
def test_difference_and_bound(a, b, hidden, visible):
    """entry_diff, trace_split and every_effect, on every layout."""
    rng = random.Random(hash((hidden, visible)) & 0xFFFF)
    u, v = reduced(a, b, hidden, visible), reduced(b, a, hidden, visible)
    even = reduced(F(1), F(0), hidden, visible)
    odd = reduced(F(0), F(1), hidden, visible)
    n = len(u)
    assert is_psd(even) and is_psd(odd)
    for i, j in product(range(n), repeat=2):
        assert u[i][j] - v[i][j] == (a * a - b * b) * (even[i][j] - odd[i][j])
    assert trace(u) == a * a * trace(even) + b * b * trace(odd)
    assert trace(even) == trace(odd) >= 1
    low = lower_bound(a, b, hidden, visible)
    best = optimum(a, b, hidden, visible)
    assert low <= best
    for m in effects(n, rng):
        assert 0 <= response(m, u) <= trace(u)
        assert response(m, u) - response(m, v) <= (a * a - b * b) * trace(even)
        assert error_sum(m, u, v) >= best >= low


@pytest.mark.parametrize("a,b", AMPLITUDES)
@pytest.mark.parametrize("hidden,visible", READABLE)
def test_whole_block(a, b, hidden, visible):
    """whole_block: the parity of a visible block is optimal among effects."""
    u, v = reduced(a, b, hidden, visible), reduced(b, a, hidden, visible)
    mass = trace(reduced(F(1), F(0), hidden, visible))
    assert trace(u) == (a * a + b * b) * mass
    assert optimum(a, b, hidden, visible) == lower_bound(a, b, hidden, visible)
    for j, k in enumerate(hidden):
        if k == 0:
            m = parity_effect(visible, j)
            assert is_effect(m)
            assert error_sum(m, u, v) == 2 * b * b * mass
    eps = b * b / (a * a + b * b)
    assert reaches(a, b, eps)
    assert reaches(a, b, F(1, 2))
    if eps > 0:
        assert not reaches(a, b, eps * F(99, 100))


@pytest.mark.parametrize("a,b", AMPLITUDES)
@pytest.mark.parametrize("hidden,visible", BLIND)
def test_blind_fragment(a, b, hidden, visible):
    """blind_fragment: every weight, effect or not, errs the whole mass."""
    rng = random.Random(7)
    u, v = reduced(a, b, hidden, visible), reduced(b, a, hidden, visible)
    assert u == v
    n = len(u)
    assert optimum(a, b, hidden, visible) == trace(u)
    for m in effects(n, rng):
        assert error_sum(m, u, v) == trace(u)
    wild = [[rational(rng) for _ in range(n)] for _ in range(n)]
    assert error_sum(wild, u, v) == trace(u)


def test_regression_points():
    """single_block_point and blind_point."""
    a, b = F(4, 5), F(3, 5)
    u, v = reduced(a, b, (2, 2, 0), (0, 0, 1)), reduced(b, a, (2, 2, 0), (0, 0, 1))
    assert trace(u) == 4
    assert error_sum(parity_effect((0, 0, 1), 2), u, v) == F(72, 25)
    assert optimum(a, b, (2, 2, 0), (0, 0, 1)) == F(72, 25)
    assert optimum(a, b, (1, 1, 1), (1, 1, 0)) == 4
    assert reaches(a, b, F(9, 25)) and not reaches(a, b, F(35, 100))
    with pytest.raises(ValueError):
        optimum(b, a, (0,), (1,))
    with pytest.raises(ValueError):
        reduced(a, b, (0, 1), (0, 1))
    with pytest.raises(ValueError):
        reaches(a, b, F(3, 5))


def test_matches_block_records():
    """The reduced matrix agrees with the m-qubit states of block_records."""
    a, b = F(4, 5), F(3, 5)
    sizes = (2, 2, 1)
    u, _ = block_records(sizes, a, b)
    # Unnormalized amplitudes: block_records carries ((1+i)/2)^(m-r).
    scale = 2 ** (sum(sizes) - len(sizes))
    hidden = (0, 0, 0)
    rho = reduced(a, b, hidden, sizes)
    cs = configs(sizes)
    for i, x in enumerate(cs):
        word, offset = 0, 0
        for block in x:
            for bit in block:
                word |= bit << offset
                offset += 1
        assert rho[i][i] == scale * norm_sq(u.get(word, Gauss()))
    assert trace(rho) == scale


def dot(u, v):
    return sum((x.conj() * y for x, y in zip(u, v, strict=True)), Gauss())


def test_two_state_bound():
    """Random Gauss states and complex effects in dimension 2 to 4."""
    rng = random.Random(11)

    def gauss():
        return Gauss(rational(rng), rational(rng))

    for _ in range(200):
        n = rng.randint(2, 4)
        u = [gauss() for _ in range(n)]
        v = [gauss() for _ in range(n)]
        rows = [[gauss() for _ in range(n)] for _ in range(rng.randint(1, n))]
        total = sum(norm_sq(z) for row in rows for z in row)
        nu, nv = dot(u, u).re, dot(v, v).re
        if total == 0 or nu == 0 or nv == 0:
            continue
        # E = B^dagger B / tr(B^dagger B): <w, E w> = |B w|^2 / total.
        p = sum(norm_sq(dot([z.conj() for z in row], u)) for row in rows) / total
        q = sum(norm_sq(dot([z.conj() for z in row], v)) for row in rows) / total
        g = dot(u, v)
        assert 0 <= p <= nu and 0 <= q <= nv
        assert two_state_gap(nu, nv, p, q, g) >= 0
        assert two_state_gap(nu, nv, nu - p, nv - q, g) >= 0
    # Orthogonal unit states read by a projector: the bound is tight.
    assert two_state_gap(F(1), F(1), F(1), F(0), Gauss()) == 0


def bloch(rng):
    return (rational(rng), rational(rng), rational(rng))


def test_qubit_cut():
    """qubit_upper and qubit_cut on random Bloch vectors and effects."""
    rng = random.Random(5)
    for _ in range(300):
        r, s = bloch(rng), bloch(rng)
        d = distance_sq(r, s)
        e = (
            F(rng.randint(0, 8), 8),
            F(rng.randint(0, 8), 8),
            F(rng.randint(-4, 4), 8),
            F(rng.randint(-4, 4), 8),
        )
        if valid(e):
            assert 4 * gain(r, s, e) ** 2 <= d
        t = F(rng.randint(0, 40), 10)
        if reachable(r, s, t):
            best = cut_effect(r, s, t)
            assert valid(best)
            assert gain(r, s, best) == t
        else:
            with pytest.raises(ValueError):
                cut_effect(r, s, t)
    with pytest.raises(ValueError):
        reachable((F(0), F(0), F(1)), (F(1), F(0), F(0)), F(-1))
    same = (F(0), F(0), F(1))
    assert cut_effect(same, same, F(0)) == (0, 0, 0, 0)


def test_irrational_point():
    """|0> against |+>: V^2 = 1/2, threshold (1 - sqrt(1/2)) / 2."""
    zero, plus = (F(0), F(0), F(1)), (F(1), F(0), F(0))
    assert distance_sq(zero, plus) == 2
    # Error eps is reached when the gain 1 - 2 eps is.
    assert reachable(zero, plus, 1 - 2 * F(3, 20))
    assert not reachable(zero, plus, 1 - 2 * F(7, 50))
    e = cut_effect(zero, plus, F(7, 10))
    assert valid(e)
    assert 1 - gain(zero, plus, e) == 2 * F(3, 20)
    assert accept(zero, e) - accept(plus, e) == F(7, 10)
    # V^2 <= 4 eps (1 - eps), the form of threshold_cut.
    for eps in (F(3, 20), F(7, 50), F(1, 2), F(0)):
        assert reachable(zero, plus, 1 - 2 * eps) == (F(1, 2) <= 4 * eps * (1 - eps))
