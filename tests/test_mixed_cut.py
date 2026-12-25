"""Two mixed states: the fragment bound, the commuting cut, a counterexample.

Mirrors `Universe.MixedCut`. The slices are compared with the global
computation, where the effect is extended by the identity, and the commuting
cut with the enumeration of all diagonal projectors.
"""

import random
from fractions import Fraction as F
from itertools import product

import pytest

from universe import effects_dimension as dim
from universe import redundancy_count as count
from universe.mixed_cut import (
    accept,
    allowed,
    diag,
    gain_d,
    gain_f,
    gap_f,
    lift,
    norm_u,
    norm_v,
    overlap,
    reachable,
    reduced_states,
    resp_u,
    resp_v,
    slices,
    tv,
)
from universe.ring import Gauss

TINY = F(1, 10**6)


def random_vector(rng, n):
    while True:
        v = tuple(Gauss(F(rng.randint(-3, 3)), F(rng.randint(-3, 3))) for _ in range(n))
        if dim.norm(v) > 0:
            return v


def random_effect(rng, n):
    """A convex mixture of rays and their complements: always an effect."""
    e = dim.zero(n)
    weights = [F(rng.randint(0, 4)) for _ in range(3)]
    total = sum(weights) or F(1)
    for w in weights:
        ray = dim.ray_effect(random_vector(rng, n))
        if rng.random() < 0.5:
            ray = dim.complement(ray)
        e = dim.add(e, dim.scale(w / total, ray))
    return e


@pytest.mark.parametrize("n,k", [(2, 2), (2, 3), (3, 2), (4, 2)])
def test_slices_are_the_partial_trace(n, k):
    """The slice responses are the global responses of ``E (x) 1``."""
    rng = random.Random(8900 + 10 * n + k)
    for _ in range(5):
        u, v = random_vector(rng, n * k), random_vector(rng, n * k)
        hs = slices(u, v, n, k)
        assert norm_u(hs) == dim.norm(u) and norm_v(hs) == dim.norm(v)
        assert overlap(hs) == count.inner(u, v)
        assert gap_f(hs) == count.gap(u, v)
        rho, sigma = reduced_states(hs)
        for _ in range(4):
            e = random_effect(rng, n)
            assert dim.is_effect(e)
            big = lift(e, k)
            assert dim.is_effect(big)
            assert resp_u(e, hs) == dim.quad(big, u) == dim.trace(rho, e)
            assert resp_v(e, hs) == dim.quad(big, v) == dim.trace(sigma, e)
            assert gain_f(e, hs) == count.gain2(big, u, v)


@pytest.mark.parametrize("n,k", [(2, 2), (2, 3), (3, 2), (4, 2)])
def test_fragment_upper(n, k):
    """`Universe.MixedCut.fragment_upper` and `fragment_necessary`."""
    rng = random.Random(8950 + 10 * n + k)
    for _ in range(6):
        u, v = random_vector(rng, n * k), random_vector(rng, n * k)
        hs = slices(u, v, n, k)
        scale = norm_u(hs) * norm_v(hs)
        assert gap_f(hs) >= 0
        for _ in range(6):
            e = random_effect(rng, n)
            gain = gain_f(e, hs)
            assert gain * gain <= scale * gap_f(hs)
            if gain >= 0:
                assert allowed(hs, gain / scale)


def test_blind_pair():
    """`Universe.MixedCut.blind_pair`: orthogonal global states, no local gain."""
    e0, e1 = dim.basis(2, 0), dim.basis(2, 1)
    hs = [(e0, e1), (e1, e0)]
    assert norm_u(hs) == norm_v(hs) == 2 and gap_f(hs) == 4
    assert overlap(hs) == Gauss()
    # The bound allows a perfect reading.
    assert allowed(hs, F(1))
    rho, sigma = reduced_states(hs)
    assert rho == sigma == dim.identity(2)
    rng = random.Random(891)
    for _ in range(20):
        assert gain_f(random_effect(rng, 2), hs) == 0
    # The same pair as two global vectors on two qubits.
    one, zero = Gauss(F(1)), Gauss()
    u = (one, zero, zero, one)
    v = (zero, one, one, zero)
    assert slices(u, v, 2, 2) == hs


def projector_maximum(p, q):
    """The largest gain over all diagonal projectors, by enumeration."""
    n = len(p)
    return max(
        gain_d(p, q, diag([F(b) for b in bits])) for bits in product((0, 1), repeat=n)
    )


@pytest.mark.parametrize("n", [1, 2, 3, 4, 5])
def test_diagonal_cut(n):
    """`Universe.MixedCut.diagonal_cut`, `diagonal_upper`, `diagonal_attained`."""
    rng = random.Random(8970 + n)
    for _ in range(8):
        p = [F(rng.randint(0, 6), 7) for _ in range(n)]
        q = [F(rng.randint(0, 6), 5) for _ in range(n)]
        best = tv(p, q)
        assert best == projector_maximum(p, q)
        e = accept(p, q)
        assert dim.is_effect(e)
        assert gain_d(p, q, e) == best
        # The projector certificate of the pure-state tests agrees.
        difference = [
            [p[i] - q[i] if i == j else F(0) for j in range(n)] for i in range(n)
        ]
        kept = [p[i] >= q[i] for i in range(n)]
        assert count.certified_gain(difference, kept) == best
        # Hermitian effects that are not diagonal do not do better.
        for _ in range(6):
            assert gain_d(p, q, random_effect(rng, n)) <= best
        assert reachable(p, q, best) and not reachable(p, q, best + TINY)
        assert reachable(p, q, F(-1))


def test_diagonal_response_sees_only_the_diagonal():
    """`Universe.MixedCut.tr_diag`."""
    rng = random.Random(892)
    for n in (2, 3, 4):
        d = [F(rng.randint(-3, 3)) for _ in range(n)]
        e = random_effect(rng, n)
        assert dim.trace(diag(d), e) == sum(d[k] * e[k][k].re for k in range(n))
        assert all(0 <= e[k][k].re <= 1 for k in range(n))


def test_mixed_point():
    """`Universe.MixedCut.mixed_point`: the two-state bound is not the cut."""
    p, q = [F(1), F(1), F(0)], [F(0), F(1), F(1)]
    e0, e1, e2 = (dim.basis(3, k) for k in range(3))
    hs = [(e0, e2), (e1, e1)]
    rho, sigma = reduced_states(hs)
    assert rho == diag(p) and sigma == diag(q)
    scale = norm_u(hs) * norm_v(hs)
    assert scale == 4 and gap_f(hs) == 3 and tv(p, q) == 1
    assert allowed(hs, F(3, 4))
    best = accept(p, q)
    assert dim.is_effect(best)
    assert gain_f(best, hs) == F(1, 2) * scale
    rng = random.Random(893)
    for _ in range(30):
        e = random_effect(rng, 3)
        assert resp_u(e, hs) == dim.trace(diag(p), e)
        assert resp_v(e, hs) == dim.trace(diag(q), e)
        assert gain_f(e, hs) <= F(1, 2) * scale < F(3, 4) * scale
    # No other pairing of these two ensembles has a larger overlap.
    assert (
        max(abs(overlap([(e0, a), (e1, b)]).re) for a, b in [(e2, e1), (e1, e2)]) == 1
    )


def test_qubit_states_agree_with_the_bloch_cut():
    """On one qubit the commuting cut is the Bloch cut ``4 t^2 <= |r - r'|^2``."""
    for p, q in [
        ([F(3, 4), F(1, 4)], [F(1, 3), F(2, 3)]),
        ([F(1), F(0)], [F(1), F(0)]),
    ]:
        z, z2 = p[0] - p[1], q[0] - q[1]
        best = tv(p, q)
        assert 4 * best * best == (z - z2) ** 2


def test_invalid_input():
    e0 = dim.basis(2, 0)
    with pytest.raises(ValueError):
        slices(e0, e0, 2, 2)
    with pytest.raises(ValueError):
        tv([F(1)], [F(1), F(0)])
    with pytest.raises(ValueError):
        tv([], [])
    with pytest.raises(TypeError):
        tv([0.5], [F(1)])
    with pytest.raises(ValueError):
        allowed([(e0, e0)], F(-1))
    with pytest.raises(ValueError):
        reduced_states([])
    with pytest.raises(ValueError):
        accept([F(1)], [F(1), F(0)])
