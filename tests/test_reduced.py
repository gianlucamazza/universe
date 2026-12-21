"""Full no-signalling, including coherences and a nonunitary control."""

import pytest

from universe.dynamics import evolution, hamiltonian, pauli
from universe.ontology import Operator
from universe.qubits import generic_state, reduced_gap


@pytest.mark.parametrize("n", [2, 3, 4])
def test_evolution_on_every_ordered_pair(n):
    law, state = generic_state(n)
    gate = evolution(law, hamiltonian(law))
    for a in range(n):
        for b in range(n):
            if a != b:
                gap = reduced_gap(state, gate, a, b)
                for row in gap.rows:
                    for entry in row:
                        assert entry.certification() is None, (a, b, entry)


def test_complex_gate_and_nonunitary_control():
    law, state = generic_state(2)
    y = pauli(law)[1]
    gap = reduced_gap(state, y, 0, 1)
    assert all(p.certification() is None for row in gap.rows for p in row)
    one, zero = law.ring.one(), law.ring.zero()
    projection = Operator.from_rows([[one, zero], [zero, zero]])
    gap = reduced_gap(state, projection, 0, 1)
    assert gap.rows[0][1].certification() is not None
    assert gap.rows[1][0].certification() is not None


def test_distinct_valid_sites_and_local_dimension():
    law, state = generic_state(2)
    gate = pauli(law)[0]
    for a, b in [(1, 1), (-1, 0), (0, 2)]:
        with pytest.raises(ValueError):
            reduced_gap(state, gate, a, b)
    with pytest.raises(ValueError):
        reduced_gap(state, Operator.eye(law.ring, 4), 0, 1)
