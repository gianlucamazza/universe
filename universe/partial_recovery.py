"""The reduced system after undoing accessible controlled probe gates."""

from collections.abc import Sequence

from universe.ontology import Operator, State


def recovered_system(
    psi: State, gates: Sequence[Operator], access: Sequence[bool]
) -> Operator:
    """Universe.PartialRecovery.reduced_formula in linear many scalar operations.

    Each fresh probe starts at |0>. The hot branch uses U and, when
    accessible, U†. Validate even the gates that disappear from the product.
    """
    if psi.dim != 2 or len(gates) != len(access):
        raise ValueError("one system qubit and one access bit per probe required")
    identity = Operator.eye(psi.ring, 2)
    a, b = psi.amplitudes
    z = a * b.conj()
    for gate, undo in zip(gates, access, strict=True):
        if not isinstance(undo, bool):
            raise ValueError("access bits must be boolean")
        if gate.n != 2 or gate.ring is not psi.ring:
            raise ValueError("incompatible probe gate")
        if gate.dagger().matmul(gate) != identity:
            raise ValueError("probe gate must be an isometry")
        if not undo:
            z = z * gate.rows[0][0].conj()
    return Operator.from_rows(
        [[a.modulus_squared(), z], [z.conj(), b.modulus_squared()]]
    )
