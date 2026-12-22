from fractions import Fraction as Q
from itertools import product

import pytest

from universe.access_ceiling import improve, profile, saturate
from universe.local_recovery import best, weight
from universe.ring import g, norm_sq

ZERO, ONE, IM = g(), g(1), g(0, 1)


def test_triangle_all_masks():
    v = [g(Q(i, 3)) for i in (0, 0, 0, 1, 0, 2, 2, 0)]
    roots = [0, 0, 0, Q(1, 3), 0, Q(2, 3), Q(2, 3), 1]
    for mask, z in enumerate(roots):
        data = profile(v, mask)
        assert data.ceiling == z * z
        assert data.best_flip == (z * z if mask < 7 else Q(4, 9))
        gate = saturate(v, mask, g(z))
        assert gate.apply(v)[0] == g(z)
        assert improve(gate.apply(v), mask) is None


def test_complex_boundary_and_leakage():
    v = [g(Q(1, 2))] * 4
    z = g(Q(1, 2), Q(1, 2))
    gate = saturate(v, 2, z, 1)
    w = gate.apply(v)
    assert w[1] == z and w[3] == ZERO
    assert w[0] == z and w[2] == ZERO
    assert profile(w, 2, 1).current == Q(1, 2)


def test_three_quarters():
    v = [g(Q(1, 2)), g(Q(1, 2), Q(1, 2)), g(Q(1, 2)), ZERO]
    initial = profile(v, 1)
    assert initial.best_flip == Q(1, 2) and initial.ceiling == Q(3, 4)
    for _ in range(5):
        old = norm_sq(v[0])
        gate = improve(v, 1)
        assert gate is not None
        v = gate.apply(v)
        assert old < norm_sq(v[0]) < Q(3, 4)
        assert Q(3, 4) - norm_sq(v[0]) <= (Q(3, 4) - old) / 4
        assert profile(v, 1).ceiling == Q(3, 4)
    assert Q(3, 4) - norm_sq(v[0]) < Q(1, 1000)


def test_basis_profile_against_pauli_and_gram():
    for coefficients in product((ONE, IM), repeat=4):
        v = [g(Q(1, 2)) * a for a in coefficients]
        for target, mask in product(range(4), repeat=2):
            u = [ZERO] * 4
            u[target] = ONE
            data = profile(v, mask, target)
            assert data.best_flip == best(u, v, mask)[1]
            assert data.ceiling == weight(u, v, mask)
            gate = improve(v, mask, target)
            if gate is None:
                assert data.current == data.ceiling
            else:
                w = gate.apply(v)
                assert data.current < norm_sq(w[target]) <= data.ceiling


def test_zero_target_and_invalid_inputs():
    assert improve([ZERO, ONE], 0) is None
    gate = improve([ZERO, ONE], 1)
    assert gate and gate.apply([ZERO, ONE]) == [ONE, ZERO]
    with pytest.raises(ValueError):
        profile([ONE, ONE], 1)
    with pytest.raises(ValueError):
        profile([ONE, ZERO], 1, 2)
    with pytest.raises(ValueError):
        saturate([ONE, ZERO], 1, ZERO)
