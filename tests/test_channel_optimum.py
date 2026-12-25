"""Massimo del recupero su un registro: `Universe.ChannelOptimum` contro il calcolo."""

import random
from fractions import Fraction as F
from itertools import product

import pytest

from universe.channel_optimum import (
    HADAMARD,
    HALVED,
    KICKED,
    PHASE_GATE,
    beating_gate,
    below,
    det_sq,
    frob,
    maximum,
    supremum_is_rational,
    value,
    within_cut,
)
from universe.kraus_channels import (
    IDENTITY,
    KET0,
    KET1,
    PAULI_X,
    PAULI_Y,
    PAULI_Z,
    ROTATION,
    apply,
    best_copy_gain,
    check_channel,
    damp_terms,
    depol_terms,
    flip_terms,
    is_isometry,
    is_unital,
    matmul,
    outer,
    phase_terms,
)
from universe.ring import g

CROSS = outer(KET0, KET1)
TURN = ((g(F(5, 13)), g(F(-12, 13))), (g(F(12, 13)), g(F(5, 13))))
TILT = ((g(F(3, 5)), g(0, F(4, 5))), (g(0, F(4, 5)), g(F(3, 5))))
ROOT = (
    (g(F(1, 2), F(1, 2)), g(F(1, 2), F(-1, 2))),
    (g(F(1, 2), F(-1, 2)), g(F(1, 2), F(1, 2))),
)
BASE = (IDENTITY, PAULI_X, PAULI_Y, PAULI_Z, ROTATION, PHASE_GATE, TURN, TILT, ROOT)
GATES = tuple({matmul(a, b) for a, b in product(BASE, repeat=2)})
PARAMETERS = (F(0), F(1, 10), F(1, 5), F(9, 25), F(1, 2), F(3, 5), F(1))


def _channels():
    out = [KICKED, HALVED]
    for p in PARAMETERS:
        out += [flip_terms(p), phase_terms(p), depol_terms(p), damp_terms(p)]
    out.append([(F(1, 3), ROTATION), (F(2, 3), TURN)])
    out.append([(F(1, 5), TILT), (F(3, 10), ROOT), (F(1, 2), PAULI_Z)])
    return out


def _states(rng):
    yield KET0, KET1
    for _ in range(3):
        yield tuple(
            tuple(
                g(F(rng.randint(-3, 3), 2), F(rng.randint(-3, 3), 3)) for _ in range(2)
            )
            for _ in range(2)
        )


def test_gates_are_isometric():
    assert len(GATES) > 40 and all(is_isometry(u) for u in GATES)


def test_every_gate_stays_under_the_cut():
    """`gate_upper`, `channel_cut_below_one`: per ogni canale, ogni coppia
    di stati del registro e ogni porta."""
    rng = random.Random(92)
    for terms in _channels():
        for u, v in _states(rng):
            block = apply(terms, outer(u, v))
            for gate in GATES:
                assert within_cut(value(gate, block), block)
        copy = apply(terms, CROSS)
        assert all(value(gate, copy) <= 1 for gate in GATES)


def test_cut_is_the_supremum():
    """`gate_cut`, nei due versi: sotto il taglio c'è una porta che supera
    q; sopra, nessuna delle porte lo supera."""
    rng = random.Random(5)
    for terms in _channels():
        for u, v in _states(rng):
            block = apply(terms, outer(u, v))
            f = frob(block)
            for q in (F(-1), f - F(1, 7), f, f + F(1, 50), f + F(1, 3), f + 2):
                gate = beating_gate(block, q)
                if below(block, q):
                    assert gate is not None and is_isometry(gate)
                    assert q < value(gate, block)
                else:
                    assert gate is None
                    assert all(value(u2, block) <= q for u2 in GATES)


def test_maximum_matches_the_arithmetic_criterion():
    """`gate_maximum_iff`, `gate_maximum`. La ricerca dei due quadrati è
    esaustiva: solo i canali con numeri piccoli."""
    seen = 0
    for terms in _channels()[:-2]:
        block = apply(terms, CROSS)
        best = maximum(block)
        if best is None:
            continue
        seen += 1
        bound, gate = best
        assert is_isometry(gate) and value(gate, block) == bound
        assert (bound - frob(block)) ** 2 == 4 * det_sq(block)
        assert all(value(u, block) <= bound for u in GATES)
        assert not below(block, bound)
    assert seen >= 20


def test_house_channels():
    """`house_invariants`, `house_maximum`."""
    for p in PARAMETERS:
        flip = apply(flip_terms(p), CROSS)
        assert frob(flip) == (1 - p) ** 2 + p * p and det_sq(flip) == (p * (1 - p)) ** 2
        for kind, terms in (
            ("bit", flip_terms(p)),
            ("phase", phase_terms(p)),
            ("depol", depol_terms(p)),
            ("damp", damp_terms(p)),
        ):
            block = apply(terms, CROSS)
            best = maximum(block)
            assert best is not None and best[0] == best_copy_gain(kind, p)
            if kind != "bit":
                assert det_sq(block) == 0
            assert value(PAULI_X, block) == best[0]


def test_kicked_has_an_irrational_supremum():
    """`kicked_channel`, `kicked_invariants`, `kicked_cut`,
    `kicked_no_maximum`, `kicked_gates`."""
    assert check_channel(KICKED) == 2 and is_unital(KICKED)
    block = apply(KICKED, CROSS)
    assert block == ((g(0), g(F(1, 4), F(-1, 4))), (g(F(1, 2)), g(0)))
    assert (frob(block), det_sq(block)) == (F(3, 8), F(1, 32))
    assert not supremum_is_rational(block) and maximum(block) is None
    assert value(PAULI_X, block) == F(5, 8)
    assert all(value(u, block) < 1 for u in GATES)
    # 3/8 + √2/4 sta fra 0.7285 e 0.7286.
    low, high = F(7285, 10000), F(7286, 10000)
    assert below(block, low) and not below(block, high)
    for q in (F(3, 8), F(1, 2), F(7, 10), F(728, 1000), low):
        gate = beating_gate(block, q)
        assert gate is not None and is_isometry(gate)
        assert q < value(gate, block) < high
    assert beating_gate(block, high) is None


def test_halved_has_a_rational_supremum_that_is_not_attained():
    """`halved_channel`, `halved_invariants`, `halved_supremum`, `halved_strict`."""
    assert check_channel(HALVED) == 2 and is_unital(HALVED)
    assert not is_isometry(HADAMARD)
    block = apply(HALVED, CROSS)
    assert (frob(block), det_sq(block)) == (F(1, 2), F(1, 64))
    assert supremum_is_rational(block) and maximum(block) is None
    assert all(value(u, block) < F(3, 4) for u in GATES)
    assert not below(block, F(3, 4)) and beating_gate(block, F(3, 4)) is None
    for q in (F(1, 2), F(7, 10), F(749, 1000), F(74999, 100000)):
        gate = beating_gate(block, q)
        assert gate is not None and q < value(gate, block) < F(3, 4)


def test_non_isometric_gates_break_the_cut():
    """L'ipotesi sulla porta serve: 2X supera ogni tetto."""
    block = apply(flip_terms(F(1, 5)), CROSS)
    double = tuple(tuple(z + z for z in row) for row in PAULI_X)
    with pytest.raises(ValueError):
        value(double, block)
    with pytest.raises(ValueError):
        value(HADAMARD, block)
    with pytest.raises(ValueError):
        frob(outer(KET0 + KET1, KET0 + KET1))
    with pytest.raises(TypeError):
        below(block, 0.5)
