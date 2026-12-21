from itertools import product

import pytest

from universe.observer import purity
from universe.ontology import State
from universe.qubits import cnot_from_0, fanout, generic_state, reduce_at
from universe.recovery import undo_records
from universe.ring import qubit_scalars


def test_all_masks_against_individual_cnot_on_generic_states():
    for k in range(5):
        law, state = generic_state(k + 1)
        gates = [cnot_from_0(k + 1, i + 1, law.ring) for i in range(k)]
        for access in product((False, True), repeat=k):
            expected = state
            for bit, gate in zip(access, gates, strict=True):
                if bit:
                    expected = gate.apply(expected)
            actual = undo_records(state, access)
            assert actual == expected
            assert undo_records(actual, access) == state


def test_perfect_records_and_linear_entropy():
    s = qubit_scalars()
    a, b = s.ring.complex_var("a"), s.ring.complex_var("b")
    psi = State((a, b))
    p, q = a.modulus_squared(), b.modulus_squared()
    for k in range(6):
        joint = fanout(psi, k + 1)
        for access in product((False, True), repeat=k):
            state = undo_records(joint, access)
            matrix = reduce_at(state, 0)
            coh = a * b.conj() if all(access) else s.zero
            assert matrix.rows == ((p, coh), (coh.conj(), q))
            expected = s.zero if all(access) else p * q + p * q
            deficit = (p + q) ** 2 - purity(matrix) - expected
            assert deficit.certification() is None
            if all(access):
                zeros = (s.zero,) * (2**k - 1)
                assert state.amplitudes == (a,) + zeros + (b,) + zeros


def test_bad_access_masks():
    _, state = generic_state(2)
    with pytest.raises(ValueError):
        undo_records(state, ())
    with pytest.raises(ValueError):
        undo_records(state, (2,))
