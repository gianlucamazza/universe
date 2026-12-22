"""Rumore su più registri e smorzamento: formule chiuse contro la matrice densità."""

from fractions import Fraction as F
from itertools import product

import pytest

from universe.decoder_robustness import decoder_error, visibility_ceiling
from universe.noise_channels import (
    IDENTITY,
    PAULI_X,
    PAULI_Z,
    bit_flip_terms,
    branch_blocks,
    copy_state,
    depolarize_terms,
    flip_law,
    gain,
    identity,
    independent_ceiling,
    matmul,
    on_site,
    outer,
    phase_flip_terms,
    reading,
    trace,
    trace_ancilla,
)
from universe.noise_records import (
    affinity_sq_rational,
    cnot,
    damp,
    damp_ceiling,
    damp_decoder_ceiling,
    damp_law,
    damp_terms,
    damped_gain,
    damped_risk,
    disagreement,
    interaction,
    interaction_law,
    is_positive,
    kraus,
    noisy_records,
    product_gate,
    purified_damp_branches,
    purified_damp_gain,
)
from universe.phase_estimator import risk
from universe.ring import g, norm_sq

PROBABILITIES = (F(0), F(1, 10), F(1, 5), F(9, 25), F(1, 2), F(3, 4), F(1))
AMPLITUDES = (F(0), F(3, 5), F(4, 5), F(5, 13), F(-3, 5), F(1, 2), F(1))
STATES = (
    (g(1), g(0)),
    (g(F(3, 5)), g(F(4, 5))),
    (g(F(3, 5)), g(0, F(4, 5))),
    (g(F(5, 13)), g(F(-12, 13))),
    (g(F(1, 3), F(2, 3)), g(F(2, 3))),
)
RHOS = [outer(u, v) for u in STATES for v in STATES]
GATES = (
    IDENTITY,
    PAULI_X,
    PAULI_Z,
    ((g(F(3, 5)), g(F(4, 5))), (g(F(-4, 5)), g(F(3, 5)))),
    ((g(0, F(3, 5)), g(F(4, 5))), (g(F(4, 5)), g(0, F(3, 5)))),
)
WORDS = {n: list(product((False, True), repeat=n)) for n in (1, 2, 3)}


@pytest.mark.parametrize("p", PROBABILITIES)
@pytest.mark.parametrize("records", [1, 2, 3])
def test_flipped_records_are_diagonal_with_the_product_law(p, records):
    zero, one, cross = branch_blocks(noisy_records(bit_flip_terms(p), records))
    for block, branch in ((zero, False), (one, True)):
        law = flip_law(p, branch, records)
        size = len(block)
        assert reading(block) == tuple(law[w] for w in WORDS[records])
        assert all(
            block[r][c] == g(0) for r in range(size) for c in range(size) if r != c
        )
    # Recupero: X su ogni registro dà 1; un registro senza porta dà 0.
    assert gain(product_gate([PAULI_X] * records), cross) == g(1)
    for lost in range(records):
        for others in GATES:
            gate_list = [others] * records
            gate_list[lost] = IDENTITY
            assert gain(product_gate(gate_list), cross) == g(0)
    assert trace(cross) == g(0)
    assert independent_ceiling(p, records) == (4 * p * (1 - p)) ** records


@pytest.mark.parametrize("p", PROBABILITIES)
@pytest.mark.parametrize("records", [1, 2, 3])
def test_recovery_decays_with_the_number_of_noisy_records(p, records):
    gate = product_gate([PAULI_X] * records)
    for terms, factor in (
        (phase_flip_terms(p), 1 - 2 * p),
        (depolarize_terms(p), 1 - p),
    ):
        cross = branch_blocks(noisy_records(terms, records))[2]
        assert gain(gate, cross) == g(factor**records)


@pytest.mark.parametrize("s", AMPLITUDES)
def test_damping_closed_form_matches_the_kraus_sum(s):
    for rho in RHOS:
        assert damp(s, rho) == kraus(damp_terms(s), rho)
        assert trace(damp(s, rho)) == trace(rho)
    for u in STATES:
        rho = outer(u, u)
        assert is_positive(rho)
        assert is_positive(damp(s, rho))
        a, b = reading(rho)
        assert reading(damp(s, rho)) == (a + (1 - s * s) * b, s * s * b)
        assert damp(s, rho)[0][1] == g(s) * rho[0][1]
    # Non unitale, a differenza dei canali di Pauli.
    assert damp(s, IDENTITY) == ((g(2 - s * s), g(0)), (g(0), g(s * s)))
    assert (damp(s, IDENTITY) == IDENTITY) == (s * s == 1)
    assert kraus(bit_flip_terms(F(1, 5)), IDENTITY) == IDENTITY


@pytest.mark.parametrize("s", AMPLITUDES)
def test_damped_copy_reading_and_ceilings(s):
    gamma = 1 - s * s
    joint = kraus(on_site(damp_terms(s), 1, 2), copy_state(g(1), g(1), 1))
    zero, one, cross = branch_blocks(joint)
    assert reading(zero) == (1, 0)
    assert reading(one) == (gamma, s * s)
    table = {False: (F(1), gamma), True: (F(0), s * s)}
    assert decoder_error(table, bool) == gamma / 2
    # Il tetto esatto è l'affinità al quadrato; quello del decodificatore è più largo.
    exact = affinity_sq_rational({(k,): v for k, v in table.items()})
    assert exact == damp_ceiling(s) == gamma
    assert visibility_ceiling(gamma / 2) == damp_decoder_ceiling(s)
    assert damp_decoder_ceiling(s) - damp_ceiling(s) == s * s * gamma >= 0
    # Registro accessibile: ogni porta perde il fattore s.
    clean = branch_blocks(copy_state(g(1), g(1), 1))[2]
    assert trace(cross) == g(0)
    for gate in GATES:
        assert gain(gate, cross) == g(s) * gain(gate, clean)
    assert gain(PAULI_X, cross) == g(s)


@pytest.mark.parametrize("s", AMPLITUDES)
@pytest.mark.parametrize("records", [1, 2, 3])
def test_independent_damping_gives_the_product_law(s, records):
    zero, one, cross = branch_blocks(noisy_records(damp_terms(s), records))
    law0, law1 = damp_law(s, False, records), damp_law(s, True, records)
    words = WORDS[records]
    assert reading(zero) == tuple(law0[w] for w in words)
    assert reading(one) == tuple(law1[w] for w in words)
    assert sum(law1.values()) == 1
    table = {w: (law0[w], law1[w]) for w in words}
    assert affinity_sq_rational(table) == damp_ceiling(s, records)
    assert all(law0[w] * law1[w] == 0 for w in words if any(w))
    assert gain(product_gate([PAULI_X] * records), cross) == g(s**records)


@pytest.mark.parametrize(("s", "t"), [(F(3, 5), F(4, 5)), (F(4, 5), F(3, 5))])
def test_purified_damping_reaches_the_ceiling(s, t):
    u, v = purified_damp_branches(s, t)
    zero, one, cross = branch_blocks(copy_state(g(1), g(1), 1))
    assert trace_ancilla(u, u) == damp(s, zero)
    assert trace_ancilla(v, v) == damp(s, one)
    assert trace_ancilla(u, v) == damp(s, cross)
    assert purified_damp_gain(s, t) == g(t)
    assert norm_sq(purified_damp_gain(s, t)) == damp_ceiling(s)
    # Registro accessibile: s². Ambiente accessibile: 1 − s².
    assert norm_sq(gain(PAULI_X, damp(s, cross))) + damp_ceiling(s) == 1


def test_damping_is_not_a_symmetric_mixing():
    s = F(3, 5)
    # Ramo 0 intatto chiede δ = 0; ramo 1 chiede δ = 16/25.
    assert reading(damp(s, outer(STATES[0], STATES[0]))) == (1, 0)
    assert reading(damp(s, outer((g(0), g(1)), (g(0), g(1))))) == (F(16, 25), F(9, 25))


@pytest.mark.parametrize("s", AMPLITUDES)
def test_system_damping(s):
    gain_value = g(F(3, 5), F(4, 5))
    assert norm_sq(damped_gain(gain_value, s)) == s * s
    if s != 0:
        z = g(F(3, 5), F(4, 5))
        v2 = s * s * F(9, 25)
        assert damped_risk(g(F(3, 5)), z, s, 5) == (2 - v2) / (5 * v2)
        assert damped_risk(g(F(3, 5)), z, s, 5) >= risk(g(F(3, 5)), z, 5)


@pytest.mark.parametrize("p", PROBABILITIES)
def test_noise_during_the_interaction(p):
    for u in STATES:
        system = outer(u, u)
        for during in (True, False):
            joint = interaction(p, system, during)
            law = interaction_law(p, system, during)
            for k, word in enumerate(product((False, True), repeat=3)):
                assert joint[k][k] == law[word]
            assert trace(joint) == trace(system)
            expected = g(p) * trace(system) if during else g(0)
            assert disagreement(joint) == expected


def test_cnot_is_an_involution():
    for control, target in ((0, 1), (0, 2), (1, 2)):
        gate = cnot(control, target, 3)
        assert matmul(gate, gate) == identity(8)


def test_regression_points():
    # `Universe.NoiseRecords.flip_points`
    zero, one, cross = branch_blocks(noisy_records(bit_flip_terms(F(1, 10)), 2))
    assert reading(zero)[1] == reading(one)[1] == F(9, 100)
    zero, _, cross = branch_blocks(noisy_records(bit_flip_terms(F(1, 5)), 2))
    assert reading(zero)[1] == F(4, 25)
    assert reading(zero)[3] == F(1, 25)
    assert gain(product_gate([PAULI_X] * 2), cross) == g(1)
    cross = branch_blocks(noisy_records(phase_flip_terms(F(1, 5)), 2))[2]
    assert gain(product_gate([PAULI_X] * 2), cross) == g(F(9, 25))
    # `Universe.NoiseRecords.damp_points`
    one_state = outer((g(0), g(1)), (g(0), g(1)))
    assert reading(damp(F(3, 5), one_state)) == (F(16, 25), F(9, 25))
    assert reading(damp(F(4, 5), one_state)) == (F(9, 25), F(16, 25))
    assert damp_decoder_ceiling(F(3, 5)) == F(544, 625)
    assert damp_decoder_ceiling(F(4, 5)) == F(369, 625)
    assert damp_ceiling(F(3, 5)) == F(16, 25)
    assert damp_ceiling(F(4, 5)) == F(9, 25)
    one = branch_blocks(noisy_records(damp_terms(F(3, 5)), 2))[1]
    assert reading(one)[1] == F(144, 625)
    # `Universe.NoiseRecords.interaction_point`
    plus = ((g(F(1, 2)), g(F(1, 2))), (g(F(1, 2)), g(F(1, 2))))
    joint = interaction(F(1, 5), plus, True)
    assert joint[5][5] == joint[2][2] == g(F(1, 10))
    assert joint[0][0] == g(F(2, 5))
    assert disagreement(joint) == g(F(1, 5))
    assert interaction(F(1, 5), plus, False)[4][4] == g(F(1, 10))


def test_validation():
    with pytest.raises(ValueError):
        damp(F(3, 2), RHOS[0])
    with pytest.raises(TypeError):
        damp(0.5, RHOS[0])  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        purified_damp_branches(F(1, 2), F(1, 2))
    with pytest.raises(ValueError):
        kraus([(F(1), ((g(1), g(0)), (g(0), g(F(1, 2)))))], RHOS[0])
    with pytest.raises(ValueError):
        kraus([(F(-1), IDENTITY), (F(2), IDENTITY)], RHOS[0])
    with pytest.raises(TypeError):
        kraus([(1.0, IDENTITY)], RHOS[0])  # type: ignore[list-item]
    with pytest.raises(ValueError):
        cnot(1, 1, 3)
    with pytest.raises(ValueError):
        affinity_sq_rational(
            {(False,): (F(1, 2), F(1, 2)), (True,): (F(1, 2), F(1, 2))}
        )
