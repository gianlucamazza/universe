from fractions import Fraction as F
from itertools import product

import pytest

from universe.effects import diagonal_weight
from universe.effects_general import (
    UNIT,
    UP,
    X_PLUS,
    Y_PLUS,
    Hermitian,
    additivity_failures,
    bloch_vector,
    boundary_effect,
    in_ball,
    linear_response,
    rational_effects,
    state_response,
)
from universe.ring import g

GRID = list(rational_effects(4))
VECTORS = [
    (F(0), F(0), F(0)),
    (F(3, 5), F(0), F(4, 5)),
    (F(0), F(-4, 5), F(-7, 25)),
    (F(2, 7), F(3, 7), F(6, 7)),
    (F(1, 3), F(-2, 3), F(1, 2)),
    (F(1), F(1), F(0)),
    (F(0), F(0), F(-3, 2)),
]


def test_effect_predicate():
    for effect in (UNIT, UP, X_PLUS, Y_PLUS, Hermitian(F(0), F(0))):
        assert effect.is_effect()
    assert Hermitian(F(1, 2), F(1, 2), g(F(-3, 10), F(2, 5))).is_effect()
    # Determinante negativo, diagonale fuori intervallo, I − E non positivo.
    assert not Hermitian(F(1, 2), F(1, 2), g(F(2, 5), F(2, 5))).is_effect()
    assert not Hermitian(F(5, 4), F(1, 2)).is_effect()
    assert not Hermitian(F(-1, 4), F(1, 2)).is_effect()
    assert not Hermitian(F(1), F(1), g(F(1, 2))).is_effect()
    assert not Hermitian(F(1), F(0), g(0, F(1, 10))).is_effect()


def test_grid_has_non_diagonal_effects_of_every_sign():
    assert len(GRID) == len(set(GRID))
    signs = {((e.c.re > 0) - (e.c.re < 0), (e.c.im > 0) - (e.c.im < 0)) for e in GRID}
    assert signs == set(product((-1, 0, 1), repeat=2))
    for e in GRID:
        assert Hermitian(1 - e.p, 1 - e.q, -e.c).is_effect()


def test_reject_inexact_entries():
    with pytest.raises(TypeError):
        Hermitian(0.5, F(1))  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        linear_response(F(1), F(1, 2), 0.5, F(1, 2))  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        state_response(F(0), F(0), F(0))(Hermitian(F(2), F(0)))
    with pytest.raises(ValueError):
        list(rational_effects(0))


def test_state_responses_are_additive():
    for vector in VECTORS:
        assert additivity_failures(state_response(*vector), GRID) == []


def test_linear_response_is_additive_without_positivity():
    # Quattro valori arbitrari: né normalizzati né positivi.
    response = linear_response(F(-2), F(7, 3), F(5), F(-1, 9))
    assert additivity_failures(response, GRID) == []
    assert response(UNIT) == F(-2)
    assert response(UP) == F(7, 3)
    assert response(X_PLUS) == F(5)
    assert response(Y_PLUS) == F(-1, 9)


def test_four_calibrations_reconstruct_the_response():
    for vector in VECTORS:
        state = state_response(*vector)
        assert bloch_vector(state) == vector
        rebuilt = linear_response(state(UNIT), state(UP), state(X_PLUS), state(Y_PLUS))
        assert all(rebuilt(effect) == state(effect) for effect in GRID)


def test_homogeneity_on_rational_multiples():
    response = linear_response(F(1), F(9, 25), F(1, 2), F(-23, 50))
    for effect in GRID:
        for s in (F(0), F(1, 7), F(2, 3), F(1)):
            assert effect.scale(s).is_effect()
            assert response(effect.scale(s)) == s * response(effect)


def test_three_calibrations_are_not_enough():
    f, h = state_response(F(0), F(0), F(0)), state_response(F(0), F(1), F(0))
    assert f(UNIT) == h(UNIT) == 1
    assert f(UP) == h(UP) and f(X_PLUS) == h(X_PLUS)
    assert f(Y_PLUS) == F(1, 2) and h(Y_PLUS) == F(1)
    assert all(f(e) >= 0 and h(e) >= 0 for e in GRID)


def test_bloch_ball_is_exactly_positivity():
    for vector in VECTORS:
        state = state_response(*vector)
        witness = boundary_effect(*vector)
        assert witness.is_effect()
        r2 = sum(v * v for v in vector)
        assert state(witness) == (1 - r2) / (2 * (1 + r2))
        if in_ball(*vector):
            assert all(0 <= state(effect) <= 1 for effect in GRID)
        else:
            assert state(witness) < 0


def test_boundary_of_the_ball():
    # Stato puro razionale: la risposta si annulla sul proiettore opposto.
    x, y, z = F(2, 7), F(3, 7), F(6, 7)
    assert x * x + y * y + z * z == 1
    state = state_response(x, y, z)
    opposite = Hermitian((1 - z) / 2, (1 + z) / 2, g(-x / 2, y / 2))
    assert opposite.is_effect() and opposite == boundary_effect(x, y, z)
    assert state(opposite) == 0
    assert all(state(effect) >= 0 for effect in GRID)
    # Appena fuori dalla palla la positività fallisce.
    outside = state_response(x, y, z + F(1, 100))
    assert outside(boundary_effect(x, y, z + F(1, 100))) < 0


def test_reference_state_and_diagonal_regression():
    # α = 3/5, β = −4i/5: vettore di Bloch (0, −24/25, −7/25).
    x, y, z = F(0), F(-24, 25), F(-7, 25)
    assert x * x + y * y + z * z == 1
    state = state_response(x, y, z)
    assert state(UP) == F(9, 25)
    assert state(Y_PLUS) == F(1, 50)
    for a, b in product([F(0), F(1, 7), F(4, 9), F(1)], repeat=2):
        assert state(Hermitian(a, b)) == diagonal_weight(F(9, 25), a, b)


@pytest.mark.parametrize("xyz", [(0, 0, 0), (1, -2, 3), (0, F(2, 3), 1)])
def test_boundary_effect_exact_integer_coordinates(xyz):
    expected = boundary_effect(*(F(v) for v in xyz))
    assert boundary_effect(*xyz) == expected
    assert expected.is_effect()


@pytest.mark.parametrize("bad", [0.0, False, "0"])
@pytest.mark.parametrize("axis", range(3))
def test_boundary_effect_rejects_inexact_coordinates(bad, axis):
    xyz = [F(0)] * 3
    xyz[axis] = bad
    with pytest.raises(TypeError, match="expected an exact rational"):
        boundary_effect(*xyz)


def test_normalized_response_need_not_be_positive():
    response = state_response(F(0), F(0), F(2))
    assert response(UNIT) == 1
    assert additivity_failures(response, GRID) == []
    assert bloch_vector(response) == (F(0), F(0), F(2))
    assert not in_ball(F(0), F(0), F(2))
    assert response(boundary_effect(F(0), F(0), F(2))) == -F(3, 10)
