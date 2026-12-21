"""Fresh, independent probes. See Universe.Records.coherence and diagonal."""

from collections.abc import Sequence

from universe.ontology import State
from universe.ring import Poly


def record_state(psi: State, responses: Sequence[State]) -> State:
    """Explicit amplitudes with system first, then one qubit per probe.

    Each response is the first column of the controlled gate on the hot
    branch. The cold branch leaves the fresh probe in |0>. No renormalization.
    """
    if psi.dim != 2:
        raise ValueError("expected a single system qubit")
    alpha, beta = psi.amplitudes
    hot = [beta]
    for response in responses:
        if response.dim != 2 or response.ring is not psi.ring:
            raise ValueError("incompatible probe")
        hot = [u * z for z in hot for u in response.amplitudes]
    cold = [alpha] + [psi.ring.zero()] * (len(hot) - 1)
    return State(tuple(cold + hot))


def record_coherence(psi: State, responses: Sequence[State]) -> Poly:
    """Compute rho[0,1] with one overlap per probe, without the joint state."""
    if psi.dim != 2:
        raise ValueError("expected a single system qubit")
    alpha, beta = psi.amplitudes
    result = alpha * beta.conj()
    for response in responses:
        if response.dim != 2 or response.ring is not psi.ring:
            raise ValueError("incompatible probe")
        result = result * response.amplitudes[0].conj()
    return result
