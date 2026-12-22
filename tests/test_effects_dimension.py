import random
from fractions import Fraction as F

import pytest

from universe import effects_qutrit as qutrit
from universe.effects_dimension import (
    Matrix,
    Vector,
    add,
    basis,
    calibrate,
    calibration,
    combine,
    complement,
    density,
    identity,
    is_effect,
    is_hermitian,
    is_psd,
    linear_response,
    matrix,
    norm,
    p,
    parts,
    projector,
    quad,
    ray_effect,
    scale,
    trace,
    two,
    x,
    y,
    zero,
)
from universe.ring import g

DIMENSIONS = (2, 3, 4, 5)


def _fraction(rng: random.Random) -> F:
    return F(rng.randint(-4, 4), rng.randint(1, 4))


def _vector(rng: random.Random, n: int) -> Vector:
    return tuple(g(_fraction(rng), _fraction(rng)) for _ in range(n))


def _hermitian(rng: random.Random, n: int) -> Matrix:
    upper = [[g(_fraction(rng), _fraction(rng)) for _ in range(n)] for _ in range(n)]
    return tuple(
        tuple(
            g(upper[i][i].re)
            if i == j
            else upper[i][j]
            if i < j
            else upper[j][i].conj()
            for j in range(n)
        )
        for i in range(n)
    )


def _effect(rng: random.Random, n: int) -> Matrix:
    total = zero(n)
    for _ in range(rng.randint(1, n)):
        total = add(total, scale(F(rng.randint(1, 3)), projector(_vector(rng, n))))
    weight = trace(identity(n), total)
    return scale(F(rng.randint(0, 4), 4) / (1 + weight), total)


def _grid(rng: random.Random, n: int) -> list[list[F]]:
    return [[_fraction(rng) for _ in range(n)] for _ in range(n)]


def _embed(a: qutrit.Hermitian3) -> Matrix:
    """Universe.EffectsDimension.embed."""
    return matrix(a.matrix())


@pytest.mark.parametrize("n", DIMENSIONS)
def test_there_are_n_squared_calibrations_and_all_are_effects(n):
    grid = [calibration(n, k, j) for k in range(n) for j in range(n)]
    assert len(grid) == len(set(grid)) == n * n
    for effect in grid:
        assert is_hermitian(effect) and is_effect(effect)
        # Proiettori: E² = E si legge su Tr(E E) = Tr(E) = 1.
        assert trace(effect, effect) == trace(identity(n), effect) == 1
    total = zero(n)
    for k in range(n):
        total = add(total, p(n, k))
    assert total == identity(n)


def test_the_calibrations_have_the_stated_entries():
    half = g(F(1, 2))
    assert x(2, 0, 1) == ((half, half), (half, half))
    assert y(2, 0, 1) == ((half, g(0, F(-1, 2))), (g(0, F(1, 2)), half))
    assert p(3, 1) == projector(basis(3, 1))
    assert x(4, 1, 3) == scale(F(1, 2), projector(two(4, 1, 3, g(1))))
    assert y(4, 1, 3) == scale(F(1, 2), projector(two(4, 1, 3, g(0, 1))))
    assert calibration(4, 3, 1) == y(4, 1, 3)
    assert calibration(4, 1, 3) == x(4, 1, 3)


def test_reject_inexact_or_malformed_input():
    with pytest.raises(TypeError):
        matrix([[0.5]])  # type: ignore[list-item]
    with pytest.raises(ValueError):
        matrix([[g(1), g(0)]])
    with pytest.raises(ValueError):
        density([[F(1), F(0)]])
    with pytest.raises(TypeError):
        density([[0.5]])  # type: ignore[list-item]
    with pytest.raises(ValueError):
        x(3, 1, 1)
    with pytest.raises(ValueError):
        y(3, 2, 2)
    with pytest.raises(ValueError):
        linear_response([[F(1)]])(identity(2))
    with pytest.raises(ValueError):
        trace(identity(2), identity(3))


@pytest.mark.parametrize("n", DIMENSIONS)
def test_quadratic_form_matches_the_trace_with_a_projector(n):
    # Universe.EffectsDimension.tr_proj e quad_proj.
    rng = random.Random(3 + n)
    for _ in range(40):
        a, v, w = _hermitian(rng, n), _vector(rng, n), _vector(rng, n)
        assert trace(a, projector(v)) == quad(a, v)
        assert quad(identity(n), v) == norm(v)
        inner = sum((s.conj() * t for s, t in zip(w, v, strict=True)), g(0))
        assert quad(projector(w), v) == inner.re**2 + inner.im**2
        assert is_effect(ray_effect(v))


@pytest.mark.parametrize("n", DIMENSIONS)
def test_an_effect_is_the_signed_sum_of_its_parts(n):
    # Universe.EffectsDimension.comb_parts: vale per ogni matrice hermitiana.
    rng = random.Random(7 + n)
    for _ in range(6):
        e = _hermitian(rng, n)
        terms = parts(e)
        assert len(terms) == n + 4 * n * (n - 1)
        assert combine(terms, n) == e
        allowed = {calibration(n, k, j) for k in range(n) for j in range(n)}
        assert all(effect in allowed for _, effect in terms)


@pytest.mark.parametrize("n", DIMENSIONS)
def test_calibrations_reconstruct_rho(n):
    # Universe.EffectsDimension.density_tr e tr_one.
    rng = random.Random(11 + n)
    for _ in range(30):
        rho = _hermitian(rng, n)
        values = calibrate(lambda e, rho=rho: trace(rho, e), n)
        assert density(values) == rho
        assert trace(rho, identity(n)) == sum(values[k][k] for k in range(n))


@pytest.mark.parametrize("n", DIMENSIONS)
def test_trace_form_on_random_effects_with_free_values(n):
    # Universe.EffectsDimension.born e free_cal: n² valori arbitrari, né
    # normalizzati né positivi.
    rng = random.Random(17 + n)
    for _ in range(5):
        values = _grid(rng, n)
        response = linear_response(values)
        rho = density(values)
        assert is_hermitian(rho)
        assert calibrate(response, n) == tuple(tuple(row) for row in values)
        for _ in range(3):
            e, f = scale(F(1, 2), _effect(rng, n)), scale(F(1, 2), _effect(rng, n))
            assert is_effect(e) and is_effect(f) and is_effect(add(e, f))
            assert response(e) == trace(rho, e)
            assert response(add(e, f)) == response(e) + response(f)
            s = F(rng.randint(0, 5), 5)
            assert response(scale(s, e)) == s * response(e)
            assert response(complement(e)) == response(identity(n)) - response(e)


@pytest.mark.parametrize("n", DIMENSIONS)
def test_each_calibration_is_needed(n):
    # Universe.EffectsDimension.fewer_not_enough, per ogni indice della griglia.
    base = [[F(k * n + j + 2, 7) for j in range(n)] for k in range(n)]
    reference = calibrate(linear_response(base), n)
    for a in range(n):
        for b in range(n):
            moved = [list(row) for row in base]
            moved[a][b] += 1
            other = calibrate(linear_response(moved), n)
            assert density(base) != density(moved)
            differing = [
                (k, j)
                for k in range(n)
                for j in range(n)
                if reference[k][j] != other[k][j]
            ]
            assert differing == [(a, b)]


@pytest.mark.parametrize("n", DIMENSIONS)
def test_nonnegative_responses_come_from_positive_rho(n):
    # Universe.EffectsDimension.psd_of_nonneg, e il verso classico su campioni.
    rng = random.Random(23 + n)
    for _ in range(15):
        rho = _effect(rng, n)
        assert is_psd(rho)
        for _ in range(5):
            assert trace(rho, _effect(rng, n)) >= 0
    for _ in range(15):
        rho = _hermitian(rng, n)
        if is_psd(rho):
            continue
        witness = next(
            (v for v in (_vector(rng, n) for _ in range(400)) if quad(rho, v) < 0),
            None,
        )
        if witness is not None:
            assert trace(rho, ray_effect(witness)) < 0


def test_dimension_three_is_the_qutrit():
    # Universe.EffectsDimension.embed_calibrations e qutrit_unique.
    assert _embed(qutrit.UNIT) == identity(3)
    assert _embed(qutrit.P0) == p(3, 0) and _embed(qutrit.P1) == p(3, 1)
    assert _embed(qutrit.X01) == x(3, 0, 1) and _embed(qutrit.Y01) == y(3, 0, 1)
    assert _embed(qutrit.X02) == x(3, 0, 2) and _embed(qutrit.Y02) == y(3, 0, 2)
    assert _embed(qutrit.X12) == x(3, 1, 2) and _embed(qutrit.Y12) == y(3, 1, 2)
    rng = random.Random(29)
    for _ in range(50):
        nine = [_fraction(rng) for _ in range(9)]
        rho3 = qutrit.density(nine)
        unit, p0, p1, x01, y01, x02, y02, x12, y12 = nine
        grid = [
            [p0, x01, x02],
            [y01, p1, x12],
            [y02, y12, unit - p0 - p1],
        ]
        assert density(grid) == _embed(rho3)
        a = qutrit.Hermitian3(
            _fraction(rng),
            _fraction(rng),
            _fraction(rng),
            g(_fraction(rng), _fraction(rng)),
            g(_fraction(rng), _fraction(rng)),
            g(_fraction(rng), _fraction(rng)),
        )
        assert trace(density(grid), _embed(a)) == qutrit.trace(rho3, a)
        assert is_psd(_embed(a)) == a.is_psd()
        v = _vector(rng, 3)
        assert quad(_embed(a), v) == qutrit.quad(a, (v[0], v[1], v[2]))
