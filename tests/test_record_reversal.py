from itertools import product

import pytest

from universe.dynamics import pauli
from universe.epistemology import born
from universe.objectivity import encode
from universe.observer import reduced
from universe.ontology import Operator, State
from universe.qubits import cnot_from_0, generic_state, reduce_at
from universe.record_reversal import on_record
from universe.ring import Ring


def test_copies_and_parity_after_the_same_cnot():
    law, psi = generic_state(1)
    x, _, _ = pauli(law)
    copies, parity = encode(psi, "copies"), encode(psi, "parity")
    diagonal = reduce_at(copies, 0)
    assert diagonal == reduce_at(parity, 0)
    assert diagonal.rows[0][1].is_zero()
    for right in [False, True]:
        gate = cnot_from_0(3, 1 + right, psi.ring)
        for state in [copies, parity]:
            assert on_record(state, x, right=right) == gate.apply(state)
        assert reduce_at(gate.apply(copies), 0) == diagonal
        assert reduce_at(gate.apply(parity), 0) == reduce_at(psi, 0)


def test_sign_invisible_to_pointer_but_changes_recovery():
    law, psi = generic_state(1)
    x, _, z = pauli(law)
    parity = encode(psi, "parity")
    signed = on_record(parity, z, right=False)
    assert born(signed) == born(parity)
    assert reduce_at(signed, 0) == reduce_at(parity, 0)
    for branch in [slice(0, 4), slice(4, 8)]:
        u, v = [State(s.amplitudes[branch]) for s in (signed, parity)]
        for site in [0, 1]:
            assert reduced(u, site, 2, 2) == reduced(v, site, 2, 2)
    for left, right in product([False, True], repeat=2):
        state = signed
        if left:
            state = on_record(state, x, right=False)
        if right:
            state = on_record(state, x, right=True)
        assert reduce_at(state, 0) == reduce_at(parity, 0)
    for right in [False, True]:
        correction = -z if right else z
        restored = on_record(signed, x.matmul(correction), right=right)
        assert reduce_at(restored, 0) == reduce_at(psi, 0)
    # Dropping the controlled minus on the right changes the system phase.
    wrong = on_record(signed, x.matmul(z), right=True)
    assert reduce_at(wrong, 0).rows[0][1] == -reduce_at(psi, 0).rows[0][1]


def test_gate_validation():
    law, psi = generic_state(1)
    x, _, _ = pauli(law)
    state = encode(psi, "copies")
    for gate in [
        Operator.eye(Ring(()), 2),
        x.scale(law.ring.zero()),
        Operator.eye(psi.ring, 4),
    ]:
        with pytest.raises(ValueError):
            on_record(state, gate, right=True)
    with pytest.raises(ValueError):
        on_record(psi, x, right=False)
    with pytest.raises(ValueError):
        on_record(state, x, right=1)
