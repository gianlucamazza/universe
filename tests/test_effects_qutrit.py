import random
from fractions import Fraction as F

import pytest

from universe.effects_general import UNIT as QUBIT_UNIT
from universe.effects_general import UP, X_PLUS, Y_PLUS, Hermitian, rational_effects
from universe.effects_general import linear_response as qubit_response
from universe.effects_qutrit import (
    CALIBRATIONS,
    P0,
    P1,
    UNIT,
    X01,
    X02,
    X12,
    Y01,
    Y02,
    Y12,
    Hermitian3,
    Vector,
    calibrate,
    density,
    embed,
    linear_response,
    negative_witness,
    norm,
    projector,
    quad,
    ray_effect,
    trace,
    trace_response,
)
from universe.ring import g


def _fraction(rng: random.Random) -> F:
    return F(rng.randint(-4, 4), rng.randint(1, 4))


def _vector(rng: random.Random) -> Vector:
    return (
        g(_fraction(rng), _fraction(rng)),
        g(_fraction(rng), _fraction(rng)),
        g(_fraction(rng), _fraction(rng)),
    )


def _hermitian(rng: random.Random) -> Hermitian3:
    return Hermitian3(
        _fraction(rng),
        _fraction(rng),
        _fraction(rng),
        g(_fraction(rng), _fraction(rng)),
        g(_fraction(rng), _fraction(rng)),
        g(_fraction(rng), _fraction(rng)),
    )


def _positive(rng: random.Random, rank: int) -> Hermitian3:
    total = Hermitian3(F(0), F(0), F(0))
    for _ in range(rank):
        total = total + projector(_vector(rng)).scale(F(rng.randint(1, 3)))
    return total


def _state(rng: random.Random) -> Hermitian3:
    while True:
        positive = _positive(rng, rng.randint(1, 3))
        weight = positive.d0 + positive.d1 + positive.d2
        if weight > 0:
            return positive.scale(1 / weight)


def _effect(rng: random.Random) -> Hermitian3:
    positive = _positive(rng, rng.randint(1, 3))
    weight = positive.d0 + positive.d1 + positive.d2
    return positive.scale(F(rng.randint(0, 4), 4) / (1 + weight))


def _characteristic(a: Hermitian3) -> tuple[F, F, F]:
    """Coefficients of the characteristic polynomial: a Hermitian matrix is
    positive semidefinite exactly when the three are nonnegative."""
    m = a.minors()
    return (m[0] + m[1] + m[2], m[3] + m[4] + m[5], m[6])


def test_calibrations_are_effects_and_projectors():
    assert len(CALIBRATIONS) == len(set(CALIBRATIONS)) == 9
    one, i, zero = g(1), g(0, 1), g(0)
    vectors = {
        X01: (one, one, zero),
        Y01: (one, i, zero),
        X02: (one, zero, one),
        Y02: (one, zero, i),
        X12: (zero, one, one),
        Y12: (zero, one, i),
    }
    for effect in CALIBRATIONS:
        assert effect.is_effect()
    for effect, v in vectors.items():
        assert effect == projector(v).scale(F(1, 2))
    assert projector((one, zero, zero)) == P0
    assert projector((zero, one, zero)) == P1
    assert UNIT.det() == 1 and X01.det() == 0


def test_reject_inexact_entries():
    with pytest.raises(TypeError):
        Hermitian3(0.5, F(1), F(0))  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        Hermitian3(F(1), F(1), F(0), c01=F(1))  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        density([F(1)] * 8)
    with pytest.raises(ValueError):
        linear_response([F(1)] * 10)
    with pytest.raises(ValueError):
        trace_response(UNIT)(UNIT.scale(F(2)))


def test_quadratic_form_matches_the_trace_with_a_projector():
    rng = random.Random(3)
    for _ in range(200):
        a, v = _hermitian(rng), _vector(rng)
        assert trace(a, projector(v)) == quad(a, v)
        assert trace(projector(v), a) == quad(a, v)
        assert quad(UNIT, v) == norm(v)
        assert quad(a.complement(), v) == norm(v) - quad(a, v)


def test_nine_calibrations_reconstruct_random_states():
    rng = random.Random(11)
    for _ in range(200):
        rho = _state(rng)
        assert rho.is_psd() and rho.d0 + rho.d1 + rho.d2 == 1
        values = calibrate(trace_response(rho))
        assert values[0] == 1
        assert all(0 <= value <= 1 for value in values)
        assert density(values) == rho


def test_nine_free_values_need_no_positivity():
    # Nove valori arbitrari: né normalizzati né positivi.
    rng = random.Random(5)
    for _ in range(100):
        values = [_fraction(rng) for _ in range(9)]
        response = linear_response(values)
        assert calibrate(response) == tuple(values)
        rho = density(values)
        assert rho.d0 + rho.d1 + rho.d2 == values[0]
        for _ in range(5):
            effect = _effect(rng)
            assert response(effect) == trace(rho, effect)


def test_trace_form_on_random_effects():
    rng = random.Random(17)
    for _ in range(100):
        rho = _state(rng)
        state = trace_response(rho)
        rebuilt = linear_response(calibrate(state))
        e, f = _effect(rng).scale(F(1, 2)), _effect(rng).scale(F(1, 2))
        assert e.is_effect() and f.is_effect() and (e + f).is_effect()
        assert rebuilt(e) == state(e) and rebuilt(f) == state(f)
        assert rebuilt(e + f) == rebuilt(e) + rebuilt(f)
        assert 0 <= state(e) <= 1
        assert state(e.complement()) == 1 - state(e)
        s = F(rng.randint(0, 5), 5)
        assert rebuilt(e.scale(s)) == s * rebuilt(e)


def test_eight_calibrations_are_not_enough():
    third = F(1, 3)
    mixed = Hermitian3(third, third, third)
    tilted = Hermitian3(third, third, third, c12=g(0, third))
    assert mixed.is_psd() and tilted.is_psd()
    assert tilted.minors() == (third, third, third, F(1, 9), F(1, 9), F(0), F(0))
    f, h = calibrate(trace_response(mixed)), calibrate(trace_response(tilted))
    assert f[0] == h[0] == 1
    assert f[:8] == h[:8]
    assert f[8] == third and h[8] == 0
    rng = random.Random(23)
    for _ in range(100):
        effect = _effect(rng)
        assert trace(mixed, effect) >= 0 and trace(tilted, effect) >= 0


def test_each_calibration_is_needed():
    # Per ogni calibrazione due matrici ρ coincidono sulle altre otto.
    base = [F(k + 2, 7) for k in range(9)]
    for index in range(9):
        moved = list(base)
        moved[index] += 1
        a, b = density(base), density(moved)
        assert a != b
        fa, fb = linear_response(base), linear_response(moved)
        differing = [k for k, e in enumerate(CALIBRATIONS) if fa(e) != fb(e)]
        assert differing == [index]


def test_minor_criterion_against_direct_checks():
    rng = random.Random(29)
    seen = {True: 0, False: 0}
    samples = [_hermitian(rng) for _ in range(300)]
    samples += [_positive(rng, rng.randint(1, 3)) for _ in range(300)]
    # Matrici di rango basso spostate di poco: il caso vicino al bordo.
    samples += [
        _positive(rng, 2) + Hermitian3(F(0), F(0), F(rng.randint(-1, 1), 50))
        for _ in range(200)
    ]
    for a in samples:
        verdict = a.is_psd()
        seen[verdict] += 1
        assert verdict == all(c >= 0 for c in _characteristic(a))
        witness = negative_witness(a)
        if verdict:
            assert witness is None
            assert all(quad(a, _vector(rng)) >= 0 for _ in range(10))
        else:
            assert witness is not None and quad(a, witness) < 0
    assert seen[True] > 200 and seen[False] > 200


def test_degenerate_pivots():
    # d0 = 0 obbliga la prima riga a zero.
    assert Hermitian3(F(0), F(1), F(1), c12=g(F(3, 5), F(4, 5))).is_psd()
    bad = Hermitian3(F(0), F(1), F(1), c01=g(F(1, 10)))
    assert not bad.is_psd() and negative_witness(bad) is not None
    # Azzerare un elemento fuori diagonale non conserva la positività.
    third = g(F(1, 3))
    full = Hermitian3(F(1, 3), F(1, 3), F(1, 3), third, third, third)
    cut = Hermitian3(F(1, 3), F(1, 3), F(1, 3), g(0), third, third)
    assert full.is_effect() and not cut.is_psd() and cut.det() == F(-1, 27)
    # Tutti i minori di ordine due nulli, determinante negativo.
    one = g(1)
    twisted = Hermitian3(F(1), F(1), F(1), one, -one, one)
    assert twisted.minors() == (1, 1, 1, 0, 0, 0, -4)
    witness = negative_witness(twisted)
    assert witness is not None and quad(twisted, witness) < 0


def test_positivity_is_exactly_the_minors():
    rng = random.Random(31)
    for _ in range(200):
        rho = _hermitian(rng)
        witness = negative_witness(rho)
        if rho.is_psd():
            assert all(trace(rho, _effect(rng)) >= 0 for _ in range(10))
        else:
            assert witness is not None
            effect = ray_effect(witness)
            assert effect.is_effect()
            assert trace(rho, effect) == quad(rho, witness) / (1 + norm(witness))
            assert trace(rho, effect) < 0


def test_ray_effects_need_no_roots():
    rng = random.Random(37)
    for _ in range(100):
        v, w = _vector(rng), _vector(rng)
        effect = ray_effect(v)
        assert effect.is_effect()
        assert 0 <= quad(projector(v), w) <= norm(v) * norm(w)
        assert effect.det() == 0


def test_reference_state():
    # Stato puro del vettore (1, 2i, 2)/3.
    third = F(1, 3)
    v = (g(third), g(0, 2 * third), g(2 * third))
    sample = projector(v)
    assert norm(v) == 1
    assert sample == Hermitian3(
        F(1, 9), F(4, 9), F(4, 9), g(0, F(-2, 9)), g(F(2, 9)), g(0, F(4, 9))
    )
    assert sample.minors() == (F(1, 9), F(4, 9), F(4, 9), 0, 0, 0, 0)
    values = calibrate(trace_response(sample))
    assert values == (
        F(1),
        F(1, 9),
        F(4, 9),
        F(5, 18),
        F(1, 2),
        F(1, 2),
        F(5, 18),
        F(4, 9),
        F(0),
    )
    assert density(values) == sample
    flat = projector((g(third), g(third), g(third)))
    assert flat.is_effect()
    assert flat == Hermitian3(F(1, 9), F(1, 9), F(1, 9), *[g(F(1, 9))] * 3)
    assert linear_response(values)(flat) == F(13, 81)


def test_qubit_block():
    assert embed(QUBIT_UNIT) == P0 + P1
    assert embed(UP) == P0 and embed(X_PLUS) == X01 and embed(Y_PLUS) == Y01
    grid = list(rational_effects(4))
    assert all(embed(e).is_effect() for e in grid)
    assert not embed(Hermitian(F(1, 2), F(1, 2), g(F(2, 5), F(2, 5)))).is_effect()
    # La formula del qutrit, ristretta al blocco, è quella del qubit.
    values = [F(1), F(9, 25), F(16, 25), F(1, 2), F(1, 50), F(0), F(0), F(0), F(0)]
    response = linear_response(values)
    qubit = qubit_response(response(embed(QUBIT_UNIT)), values[1], values[3], values[4])
    assert all(response(embed(e)) == qubit(e) for e in grid)
