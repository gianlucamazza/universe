"""Interventi coerenti su uno dei due registri, controllati dal sistema."""

from universe.interaction import controlled
from universe.ontology import Operator, State


def on_record(state: State, gate: Operator, *, right: bool) -> State:
    """Ordine sistema, sinistra, destra. Sul ramo zero non si interviene."""
    r = state.ring
    if state.dim != 8 or gate.n != 2 or gate.ring is not r:
        raise ValueError("expected three qubits and one compatible local gate")
    if not isinstance(right, bool):
        raise ValueError("select the record with a boolean")
    eye = Operator.eye(r, 2)
    if gate.dagger().matmul(gate) != eye:
        raise ValueError("the local gate must be an isometry")
    circuit = controlled(gate).tensor(eye)
    if not right:
        return circuit.apply(state)
    swap = eye.tensor(Operator.permutation(r, (0, 2, 1, 3)))
    return swap.apply(circuit.apply(swap.apply(state)))
