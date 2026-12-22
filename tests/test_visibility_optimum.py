import random
from fractions import Fraction as Q

import pytest

from universe.ring import Gauss, g, norm_sq
from universe.visibility_optimum import (
    attained,
    cross,
    det_norm,
    frobenius,
    gain,
    gate,
    is_unitary,
    optimum,
    rational_sqrt,
    two_squares,
    visibility_sq,
    within_bound,
)

ZERO, ONE, IM = g(), g(1), g(0, 1)


def _rational(rng: random.Random, bound: int = 6) -> Q:
    return Q(rng.randint(-bound, bound), rng.randint(1, bound))


def _gauss(rng: random.Random) -> Gauss:
    return g(_rational(rng), _rational(rng))


def _phase(t: Q) -> Gauss:
    return g((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t))


def _unitary(rng: random.Random):
    # Prima colonna: punto razionale di S³. Seconda: fase razionale.
    x = [_rational(rng) for _ in range(3)]
    n = sum((t * t for t in x), Q(0))
    a = g(2 * x[0] / (n + 1), 2 * x[1] / (n + 1))
    c = g(2 * x[2] / (n + 1), (n - 1) / (n + 1))
    e = _phase(_rational(rng))
    return ((a, -e * c.conj()), (c, e * a.conj()))


def _matrix(rng: random.Random):
    return ((_gauss(rng), _gauss(rng)), (_gauss(rng), _gauss(rng)))


def test_upper_bound_on_random_unitaries():
    rng = random.Random(20261222)
    for _ in range(300):
        w, m = _unitary(rng), _matrix(rng)
        assert is_unitary(w)
        assert within_bound(w, m)


def test_upper_bound_on_rank_one():
    rng = random.Random(7)
    for _ in range(100):
        x, y = (_gauss(rng), _gauss(rng)), (_gauss(rng), _gauss(rng))
        m = tuple(tuple(a.conj() * b for b in y) for a in x)
        assert det_norm(m) == 0
        assert visibility_sq(_unitary(rng), m) <= frobenius(m)


def test_bound_is_not_valid_without_unitarity():
    w = ((g(2), ZERO), (ZERO, g(2)))
    m = ((ONE, ZERO), (ZERO, ONE))
    assert not is_unitary(w)
    assert not within_bound(w, m)


def test_optimal_gate_when_the_criterion_holds():
    rng = random.Random(11)
    found = 0
    for _ in range(400):
        # U · diag(s, t) · V ha valori singolari razionali: D è un quadrato
        # e F + 2δ = (s + t)².
        s, t = abs(_rational(rng)), abs(_rational(rng))
        u, v = _unitary(rng), _unitary(rng)
        d = (g(s), g(t))
        m = tuple(
            tuple(
                sum((u[i][k] * d[k] * v[k][j] for k in range(2)), ZERO)
                for j in range(2)
            )
            for i in range(2)
        )
        best = optimum(m)
        assert best is not None
        assert best.delta == s * t
        assert best.value == (s + t) ** 2 == frobenius(m) + 2 * best.delta
        assert norm_sq(best.amplitude) == best.value
        assert is_unitary(best.gate)
        assert visibility_sq(best.gate, m) == best.value
        if best.value:
            assert gain(best.gate, m) == best.amplitude
        for _ in range(3):
            assert visibility_sq(_unitary(rng), m) <= best.value
        found += 1
    assert found == 400


def test_gate_accepts_any_unit_phase_solving_the_determinant():
    m = ((g(Q(12, 25)), ZERO), (ZERO, g(0, Q(12, 25))))
    w = gate(m, -IM, g(Q(24, 25)))
    assert w == ((ONE, ZERO), (ZERO, -IM))
    assert gain(w, m) == g(Q(24, 25))


def test_entangled_example_reaches_576_over_625():
    a, b = g(Q(3, 5)), g(Q(4, 5))
    u, v = (a, ZERO, ZERO, b), (b, ZERO, ZERO, IM * a)
    m = cross(u, v, 1)
    assert m == ((g(Q(12, 25)), ZERO), (ZERO, g(0, Q(12, 25))))
    assert frobenius(m) == Q(288, 625)
    assert det_norm(m) == Q(144, 625) ** 2
    best = optimum(m)
    assert best is not None
    assert best.delta == Q(144, 625)
    assert best.value == Q(576, 625) == norm_sq(g(Q(24, 25)))
    assert best.gate == ((ONE, ZERO), (ZERO, -IM))


def test_cut_example_is_not_attained():
    h, t = g(Q(1, 2), Q(1, 2)), g(Q(2, 3), Q(2, 3))
    u, v = (h, ZERO, ZERO, h), (g(Q(1, 3)), ZERO, ZERO, t)
    m = cross(u, v, 1)
    assert m == ((g(Q(1, 6), Q(-1, 6)), ZERO), (ZERO, g(Q(2, 3))))
    assert frobenius(m) == Q(1, 2)
    assert det_norm(m) == Q(2, 81)
    assert rational_sqrt(det_norm(m)) is None
    assert not attained(m)
    # Le porte diag(fase, 1) restano sotto il limite e lo avvicinano.
    values = [
        visibility_sq(((_phase(Q(p, q)), ZERO), (ZERO, ONE)), m)
        for p, q in ((1, 3), (2, 5), (5, 12), (12, 29))
    ]
    f, d = frobenius(m), det_norm(m)
    assert all(v > f and (v - f) ** 2 < 4 * d for v in values)
    assert values == sorted(values)


def test_square_determinant_but_not_two_squares():
    # M†M = (3/16)·I: δ = 3/16 e F + 2δ = 3/4, che non è somma di due quadrati.
    q = Q(1, 4)
    m = ((g(q, q), g(-q)), (g(q), g(q, -q)))
    assert frobenius(m) == Q(3, 8)
    assert rational_sqrt(det_norm(m)) == Q(3, 16)
    assert two_squares(Q(3, 4)) is None
    assert not attained(m)
    rng = random.Random(3)
    assert all(visibility_sq(_unitary(rng), m) < Q(3, 4) for _ in range(200))


def test_rank_one_is_decided_by_the_frobenius_norm():
    # F = 3 non è somma di due quadrati: il limite F non è raggiunto.
    bad = ((ONE, g(1, 1)), (ZERO, ZERO))
    assert det_norm(bad) == 0 and frobenius(bad) == 3
    assert not attained(bad)
    rng = random.Random(5)
    assert all(visibility_sq(_unitary(rng), bad) < 3 for _ in range(200))
    # F = 4 lo è: la porta con ω = 1 raggiunge il limite.
    good = ((ONE, IM), (ONE, IM))
    best = optimum(good)
    assert best is not None
    assert det_norm(good) == 0 and best.delta == 0 and best.value == 4
    assert is_unitary(best.gate) and visibility_sq(best.gate, good) == 4


def test_two_squares_and_roots():
    assert two_squares(Q(0)) == ZERO
    assert two_squares(Q(-1)) is None
    for q in (Q(1, 2), Q(5, 9), Q(576, 625), Q(13, 49), Q(2), Q(1, 18)):
        c = two_squares(q)
        assert c is not None and norm_sq(c) == q
    for q in (Q(3, 4), Q(3), Q(7, 25), Q(6), Q(21, 4), Q(1, 3)):
        assert two_squares(q) is None
    assert rational_sqrt(Q(9, 256)) == Q(3, 16)
    assert rational_sqrt(Q(2, 81)) is None
    assert rational_sqrt(Q(-4)) is None


def test_zero_matrix_and_validation():
    zero = ((ZERO, ZERO), (ZERO, ZERO))
    best = optimum(zero)
    assert best is not None and best.value == 0 and is_unitary(best.gate)
    with pytest.raises(ValueError):
        frobenius(((ONE, ZERO),))
    with pytest.raises(ValueError):
        frobenius(((Gauss(0.5, 0), ZERO), (ZERO, ONE)))  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        cross((ONE,) + (ZERO,) * 7, (ONE,) + (ZERO,) * 7, 3)
