"""Access to one output or to two correlations of a phase-dependent isometry."""

from universe.dynamics import pauli
from universe.epistemology import expectation
from universe.ontology import State
from universe.ring import Law, Poly


def phase_encode(psi: State, phase: Poly) -> State:
    """Map (a,b) to (a,0,0,bz) for a unit phase z, retaining the relative phase."""
    if psi.dim != 2 or phase.ring is not psi.ring:
        raise ValueError("one qubit and a phase over the same ring required")
    if not phase.modulus_squared().is_one():
        raise ValueError("expected unit modulus")
    a, b = psi.amplitudes
    zero = psi.ring.zero()
    return State((a, zero, zero, b * phase))


def correlations(law: Law, output: State) -> tuple[Poly, Poly]:
    """XX and XY expectations. Reconstruction requires a balanced, in-phase input."""
    x, y, _ = pauli(law)
    return expectation(output, x.tensor(x)), expectation(output, x.tensor(y))
