"""Partial reversal of a fan-out of perfect records, with system at site 0."""

from universe.ontology import State


def undo_records(state: State, access: tuple[bool, ...]) -> State:
    """Apply one inverse CNOT per accessible record, in big-endian order.

    This permutation acts on an arbitrary joint state. The conclusion of
    Universe.Redundancy.one_missing requires the initial ideal fan-out.
    """
    half = 1 << len(access)
    if state.dim != 2 * half:
        raise ValueError("one access bit per record required")
    mask = 0
    for bit in access:
        if not isinstance(bit, bool):
            raise ValueError("access bits must be boolean")
        mask = 2 * mask + int(bit)
    cold = state.amplitudes[:half]
    hot = state.amplitudes[half:]
    return State(cold + tuple(hot[i ^ mask] for i in range(half)))
