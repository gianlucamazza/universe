from fractions import Fraction as Q
from itertools import product

import pytest

from universe.local_recovery import apply_pauli, best, witness
from universe.rational_recovery import synthesize
from universe.ring import Gauss, g

Z, ONE, IM = g(), g(1), g(0, 1)


def reduced(v, access):
    # Traccia parziale nella base completa, indipendente dalla sintesi.
    hidden = (len(v) - 1) ^ access
    return tuple(
        sum((x * v[i ^ b ^ c].conj() for i, x in enumerate(v) if i & hidden == b), Z)
        for b in range(len(v))
        if not b & access
        for c in range(len(v))
        if not c & access
    )


def test_all_two_site_pairs():
    vs = [v for v in product((Z, ONE, IM), repeat=4) if v != (Z,) * 4]
    for access in range(4):
        rho = {v: reduced(v, access) for v in vs}
        for u, v in product(vs, repeat=2):
            gate = synthesize(u, v, access)
            assert (gate is not None) == (rho[u] == rho[v])
            if gate:
                assert gate.apply(v) == list(u)


def test_one_gate_for_all_hidden_columns_and_new_inputs():
    v = [g(i % 3, 1 - i) for i in range(8)]
    u = [IM * x for x in apply_pauli(v, 5, 1)]
    gate = synthesize(u, v, 5)
    assert gate is not None and gate.apply(v) == u
    assert len(gate.steps) == 2
    basis = [[ONE if i == j else Z for i in range(8)] for j in range(8)]
    columns = [gate.apply(e) for e in basis]
    for j, k in product(range(8), repeat=2):
        a, b = columns[j], columns[k]
        assert sum((x.conj() * y for x, y in zip(a, b, strict=True)), Z) == basis[j][k]
        if (j ^ k) & 2:
            assert a[k] == Z
        assert a[k] == columns[j ^ 2][k ^ 2]
    assert gate.apply([Z] * 8) == [Z] * 8


def test_equal_probabilities_do_not_suffice():
    u, v = [ONE, Z, ONE, Z], [ONE, Z, IM, Z]
    assert witness(u, v, 1) is not None
    assert synthesize(u, v, 1) is None
    assert synthesize(u, v, 3) is not None


def test_triangle_householder():
    u = [ONE] + [Z] * 7
    v = [g(Q(i, 3)) for i in (0, 0, 0, 1, 0, 2, 2, 0)]
    assert all(synthesize(u, v, a) is None for a in range(7))
    assert best(u, v, 7)[1] == Q(4, 9)
    gate = synthesize(u, v, 7)
    assert gate and len(gate.steps) == 1
    assert gate.apply(v) == u and gate.apply(u) == v


def test_degenerate_columns_and_invalid_inputs():
    assert synthesize([ONE], [IM], 0).apply([IM]) == [ONE]
    v = [ONE, Z, ONE, Z, Z, Z, -IM, Z]
    u = apply_pauli(v, 1, 0)
    gate = synthesize(u, v, 1)
    assert gate and len(gate.steps) == 1
    assert synthesize(v, v, 0).steps == ()
    with pytest.raises(ValueError):
        gate.apply([ONE])
    for bad in ([Z], [ONE, ONE], [Gauss(0.5)], [1]):
        with pytest.raises(ValueError):
            synthesize([ONE], bad, 0)
    with pytest.raises(ValueError):
        synthesize([ONE], [ONE], 1)
