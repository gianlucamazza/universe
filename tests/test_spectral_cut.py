"""Two noncommuting mixed states: spectral cut and certified bounds.

Mirrors `Universe.SpectralCut`. The spectral lists are checked against the
eigenvalue equation and against the enumeration of all the spectral
projectors; validity of effects is decided by the elimination of
`universe.effects_dimension.is_effect`, which the module does not use.
"""

import random
from fractions import Fraction as F
from itertools import product

import pytest

from universe import effects_dimension as dim
from universe import mixed_cut
from universe import redundancy_count as count
from universe.ring import Gauss
from universe.spectral_cut import (
    AXES,
    E0,
    E1,
    MINUS,
    PLUS,
    RHO,
    SIGMA,
    TAU,
    accept,
    bound,
    cert,
    ens,
    gain,
    inner,
    is_orthogonal,
    levels,
    op,
    reachable,
    resp,
    root_two_reachable,
    signed,
    splits,
)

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


def orthogonal_family(rng, n, size):
    """Rational Gram-Schmidt without normalization: no roots."""
    family = []
    while len(family) < size:
        v = random_vector(rng, n)
        for u in family:
            g = inner(u, v)
            k = Gauss(1 / dim.norm(u))
            v = tuple(x - k * g * y for x, y in zip(v, u, strict=True))
        if dim.norm(v) > 0:
            family.append(v)
    return family


def apply(a, v):
    total = []
    for row in a:
        acc = Gauss()
        for entry, z in zip(row, v, strict=True):
            acc = acc + entry * z
        total.append(acc)
    return tuple(total)


def matmul(a, b):
    n = len(a)
    return tuple(
        tuple(sum((a[i][k] * b[k][j] for k in range(n)), Gauss()) for j in range(n))
        for i in range(n)
    )


def subtract(a, b):
    return dim.add(a, dim.scale(F(-1), b))


def determinant3(a):
    def r(i, j):
        assert a[i][j].im == 0
        return a[i][j].re

    return (
        r(0, 0) * (r(1, 1) * r(2, 2) - r(1, 2) * r(2, 1))
        - r(0, 1) * (r(1, 0) * r(2, 2) - r(1, 2) * r(2, 0))
        + r(0, 2) * (r(1, 0) * r(2, 1) - r(1, 1) * r(2, 0))
    )


@pytest.mark.parametrize("n", [2, 3, 4])
def test_response_is_the_trace(n):
    """`Universe.SpectralCut.resp_tr`, `certificate_upper`, `cut_bracket`."""
    rng = random.Random(8920 + n)
    for _ in range(8):
        terms = [(F(rng.randint(-4, 4), 3), random_vector(rng, n)) for _ in range(4)]
        matrix = op(terms, n)
        assert dim.is_hermitian(matrix)
        for _ in range(6):
            e = random_effect(rng, n)
            assert dim.is_effect(e)
            assert resp(terms, e) == dim.trace(e, matrix) == dim.trace(matrix, e)
            assert resp(terms, e) <= bound(terms)
        # Both sides of the certificate are positive operators.
        upper = op([(max(c, F(0)), u) for c, u in terms], n)
        assert dim.is_psd(upper) and dim.is_psd(subtract(upper, matrix))
        assert bound(terms) == sum(upper[k][k].re for k in range(n))


@pytest.mark.parametrize("n", [2, 3, 4, 5])
def test_spectral_cut(n):
    """`Universe.SpectralCut.spectral_cut`, `spectral_maximum`,
    `accept_valid`, `accept_resp`."""
    rng = random.Random(8930 + n)
    for _ in range(6):
        size = rng.randint(1, n)
        family = orthogonal_family(rng, n, size)
        values = [F(rng.randint(-5, 5), 2) for _ in family]
        terms = [(lam / dim.norm(u), u) for lam, u in zip(values, family, strict=True)]
        assert is_orthogonal(terms)
        matrix = op(terms, n)
        # The eigenvalue equation: the list is a spectral decomposition.
        for lam, u in zip(values, family, strict=True):
            assert apply(matrix, u) == tuple(Gauss(lam) * z for z in u)
        best = sum((lam for lam in values if lam > 0), F(0))
        assert bound(terms) == best
        e = accept(terms, n)
        assert dim.is_effect(e) and matmul(e, e) == e
        assert resp(terms, e) == best
        # Enumeration of all the spectral projectors.
        projectors = [dim.scale(1 / dim.norm(u), dim.projector(u)) for u in family]
        gains = []
        for bits in product((0, 1), repeat=size):
            chosen = dim.zero(n)
            for bit, proj in zip(bits, projectors, strict=True):
                if bit:
                    chosen = dim.add(chosen, proj)
            assert dim.is_effect(chosen)
            gains.append(resp(terms, chosen))
        assert max(gains) == best
        for _ in range(6):
            assert resp(terms, random_effect(rng, n)) <= best
        # The cut against the largest gain of the enumeration above, not
        # against `bound`: reached up to it and not beyond.
        assert reachable(terms, max(gains))
        assert not reachable(terms, max(gains) + TINY)
        assert reachable(terms, F(-7))
        # `reachable` against the gains found: a threshold is reachable
        # exactly when a spectral projector reaches it, and no sampled
        # effect goes beyond a threshold declared unreachable.
        sampled = [resp(terms, random_effect(rng, n)) for _ in range(6)]
        for t in (best, best + TINY, best - TINY, F(0), F(-7), *gains):
            assert reachable(terms, t) == any(gain >= t for gain in gains)
            if not reachable(terms, t):
                assert all(gain < t for gain in sampled)


def test_bessel_needs_orthogonality():
    """Without orthogonality `accept` is refused: the sum of two rays that
    are not orthogonal is not an effect."""
    terms = [(F(1), PLUS), (F(1), E0)]
    assert not is_orthogonal(terms)
    with pytest.raises(ValueError):
        accept(terms, 3)
    with pytest.raises(ValueError):
        reachable(terms, F(0))
    summed = op([(1 / dim.norm(u), u) for _, u in terms], 3)
    assert not dim.is_effect(summed)
    # The certificate still bounds every effect.
    rng = random.Random(8941)
    for _ in range(20):
        assert resp(terms, random_effect(rng, 3)) <= bound(terms) == 3


@pytest.mark.parametrize("n", [1, 2, 3, 4])
def test_commuting_corollary(n):
    """`Universe.SpectralCut.commuting_cut`, `diag_splits`, `levels_bound`."""
    rng = random.Random(8950 + n)
    for _ in range(8):
        p = [F(rng.randint(0, 6), 7) for _ in range(n)]
        q = [F(rng.randint(0, 6), 5) for _ in range(n)]
        terms = levels(p, q)
        assert is_orthogonal(terms)
        assert splits(mixed_cut.diag(p), mixed_cut.diag(q), terms)
        assert bound(terms) == mixed_cut.tv(p, q)
        e = accept(terms, n)
        assert e == mixed_cut.accept(p, q)
        assert dim.is_effect(e) and matmul(e, e) == e
        for _ in range(4):
            e = random_effect(rng, n)
            assert resp(terms, e) == mixed_cut.gain_d(p, q, e)


@pytest.mark.parametrize("n,k", [(2, 2), (3, 2), (2, 3)])
def test_fragment_slices(n, k):
    """`Universe.SpectralCut.slices_splits`: the reduced states of a fragment."""
    rng = random.Random(8960 + 10 * n + k)
    for _ in range(5):
        u, v = random_vector(rng, n * k), random_vector(rng, n * k)
        hs = mixed_cut.slices(u, v, n, k)
        rho, sigma = mixed_cut.reduced_states(hs)
        assert splits(rho, sigma, signed(hs))
        for _ in range(4):
            e = random_effect(rng, n)
            local = mixed_cut.resp_u(e, hs) - mixed_cut.resp_v(e, hs)
            assert resp(signed(hs), e) == local
            # The trivial certificate: the mass of the first state.
            assert local <= bound(signed(hs)) == mixed_cut.norm_u(hs)


def test_fragment_spectral_cut():
    """`Universe.SpectralCut.fragment_spectral_cut` on two qubits: the
    fragment is the first qubit, the reduced states do not commute."""
    one, zero = Gauss(F(1)), Gauss()
    u = (one, zero, one, one)
    v = (one, one, zero, one)
    hs = mixed_cut.slices(u, v, 2, 2)
    rho, sigma = mixed_cut.reduced_states(hs)
    assert matmul(rho, sigma) != matmul(sigma, rho)
    # The difference is diagonal although the two states are not.
    terms = ens([(F(-1), (one, zero)), (F(1), (zero, one))])
    assert is_orthogonal(terms) and splits(rho, sigma, terms)
    assert bound(terms) == 1
    e = accept(terms, 2)
    assert dim.is_effect(e) and matmul(e, e) == e
    assert mixed_cut.resp_u(e, hs) - mixed_cut.resp_v(e, hs) == 1
    rng = random.Random(8971)
    for _ in range(30):
        f = random_effect(rng, 2)
        assert mixed_cut.resp_u(f, hs) - mixed_cut.resp_v(f, hs) <= 1


def test_rational_point():
    """`Universe.SpectralCut.rational_point`."""
    rho, tau = op(RHO, 3), op(TAU, 3)
    assert matmul(rho, tau) != matmul(tau, rho)
    assert determinant3(rho) == 1 and determinant3(tau) == 1
    assert sum(rho[k][k].re for k in range(3)) == 4
    assert sum(tau[k][k].re for k in range(3)) == 4
    assert dim.is_psd(rho) and dim.is_psd(tau)
    assert is_orthogonal(AXES) and splits(rho, tau, AXES)
    assert bound(AXES) == 2
    for lam, u in ((F(2), PLUS), (F(-2), MINUS)):
        assert apply(subtract(rho, tau), u) == tuple(Gauss(lam) * z for z in u)
    e = accept(AXES, 3)
    assert dim.is_effect(e) and matmul(e, e) == e
    assert gain(RHO, TAU, e) == 2
    rng = random.Random(8981)
    for _ in range(40):
        assert gain(RHO, TAU, random_effect(rng, 3)) <= 2


def test_root_two_pair():
    """`Universe.SpectralCut.root_two_cut`, `root_two_no_maximum`,
    `root_two_certificates`, `gain_two_state`."""
    rho, sigma = op(RHO, 3), op(SIGMA, 3)
    assert matmul(rho, sigma) != matmul(sigma, rho)
    assert determinant3(rho) == 1 and determinant3(sigma) == 2
    assert dim.is_psd(rho) and dim.is_psd(sigma)
    assert sum(rho[k][k].re for k in range(3)) == 4
    assert sum(sigma[k][k].re for k in range(3)) == 4
    difference = subtract(rho, sigma)
    expected = [[1, 1, 0], [1, -1, 0], [0, 0, 0]]
    assert difference == tuple(tuple(Gauss(F(x)) for x in row) for row in expected)
    # The eigenvalues are 0 and the two roots of x^2 = 2: D^3 = 2 D.
    cube = matmul(difference, matmul(difference, difference))
    assert cube == dim.scale(F(2), difference)
    assert matmul(difference, difference) != dim.scale(F(2), dim.identity(3))
    rng = random.Random(8991)
    for _ in range(40):
        e = random_effect(rng, 3)
        g = gain(RHO, SIGMA, e)
        assert g == dim.trace(difference, e) == count.gain2(e, PLUS, E1)
        assert g * g < 2
    # Effects from below: every rational t with t^2 <= 2 is reached exactly.
    below = [F(0), F(1), F(7, 5), F(141, 100), F(1393, 985)]
    for t in below:
        assert root_two_reachable(t) and t * t < 2
        e = count.cut_effect(PLUS, E1, t / 2)
        assert e is not None and dim.is_effect(e)
        assert gain(RHO, SIGMA, e) == t
    assert not root_two_reachable(F(3, 2))
    # A threshold at most zero is reached by the zero effect.
    assert root_two_reachable(F(-5)) and root_two_reachable(F(0))
    assert dim.is_effect(dim.zero(3)) and gain(RHO, SIGMA, dim.zero(3)) == 0
    assert count.cut_effect(PLUS, E1, F(3, 4)) is None
    # Certificates from above: bound 1/c + c/2, never below the effects.
    for c in (F(1), F(7, 5), F(3, 2), F(99, 70), F(5)):
        terms = cert(c)
        assert splits(rho, sigma, terms)
        assert bound(terms) == 1 / c + c / 2
        assert bound(terms) ** 2 > 2
        assert all(bound(terms) > t for t in below)
        for _ in range(5):
            e = random_effect(rng, 3)
            assert resp(terms, e) == gain(RHO, SIGMA, e) <= bound(terms)
    # With c = t the certificate is at most t whenever t^2 >= 2.
    for t in (F(3, 2), F(17, 12), F(577, 408)):
        assert t * t >= 2 and bound(cert(t)) <= t
    # The bracket closes: width below 10^-5 at this pair.
    assert bound(cert(F(577, 408))) - F(1393, 985) < F(1, 10**5)
    # The trivial certificate is far: the mass of the first state.
    trivial = ens(RHO + [(-c, u) for c, u in SIGMA])
    assert splits(rho, sigma, trivial) and bound(trivial) == 4


def small_projectors():
    """The rational projectors of dimension three onto the lines spanned by
    the vectors with small integer or Gaussian integer entries, and onto
    their orthogonal planes, with the two trivial ones."""
    small = [Gauss(F(a), F(b)) for a in (-1, 0, 1) for b in (-1, 0, 1)]
    vectors = set(product(small, repeat=3))
    vectors |= {tuple(Gauss(F(a)) for a in v) for v in product(range(-3, 4), repeat=3)}
    seen = {dim.zero(3), dim.identity(3)}
    for v in sorted(vectors, key=lambda v: [(z.re, z.im) for z in v]):
        if dim.norm(v) == 0:
            continue
        line = dim.scale(1 / dim.norm(v), dim.projector(v))
        seen.add(line)
        seen.add(dim.complement(line))
    return seen


def random_gram_effect(rng):
    """``A† A`` over its trace: positive and at most the identity."""
    a = tuple(random_vector(rng, 3) for _ in range(rng.randint(1, 3)))
    gram = dim.zero(3)
    for row in a:
        gram = dim.add(gram, dim.projector(tuple(z.conj() for z in row)))
    total = sum(gram[k][k].re for k in range(3))
    return dim.scale(F(rng.randint(1, 8), 8) / total, gram)


def test_root_two_is_not_reached():
    """`Universe.SpectralCut.root_two_no_maximum` on a large exact family:
    no rational effect gains the square root of two, and none gains more.
    The gain is read off the product of the matrices."""
    difference = subtract(op(RHO, 3), op(SIGMA, 3))

    def matrix_gain(e):
        product_ = matmul(difference, e)
        total = product_[0][0] + product_[1][1] + product_[2][2]
        assert total.im == 0
        return total.re

    projectors = small_projectors()
    assert len(projectors) == 568
    largest = F(0)
    for e in projectors:
        assert matmul(e, e) == e and dim.is_hermitian(e)
        g = matrix_gain(e)
        assert g * g < 2
        largest = max(largest, g)
    # The family comes close: the projector onto (2, 1, 0) gains 7/5.
    assert largest == F(7, 5)
    rng = random.Random(8995)
    for k in range(400):
        e = random_gram_effect(rng) if k % 2 else random_effect(rng, 3)
        assert dim.is_effect(e)
        g = matrix_gain(e)
        assert g == gain(RHO, SIGMA, e)
        assert g * g < 2


def test_invalid_input():
    with pytest.raises(ValueError):
        ens([(F(1), E0), (F(1), (Gauss(F(1)), Gauss()))])
    with pytest.raises(TypeError):
        ens([(0.5, E0)])
    with pytest.raises(TypeError):
        ens([(True, E0)])
    with pytest.raises(ValueError):
        op([(F(1), E0)], 2)
    with pytest.raises(ValueError):
        accept([(F(1), (Gauss(), Gauss()))], 2)
    with pytest.raises(ValueError):
        cert(F(0))
    with pytest.raises(TypeError):
        cert(1.5)
    with pytest.raises(ValueError):
        levels([F(1)], [F(1), F(2)])
    with pytest.raises(ValueError):
        levels([], [])
    with pytest.raises(ValueError):
        splits(dim.identity(2), dim.identity(3), [])
    with pytest.raises(TypeError):
        root_two_reachable(1.4)
    with pytest.raises(ValueError):
        inner(E0, (Gauss(), Gauss()))
    assert bound([]) == 0 and resp([], dim.identity(2)) == 0
