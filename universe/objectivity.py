"""Two encodings of one pointer bit in disjoint records."""

from fractions import Fraction
from typing import Literal

from universe.epistemology import born
from universe.ontology import State
from universe.ring import Poly, g

Encoding = Literal["copies", "parity"]


def encode(psi: State, encoding: Encoding) -> State:
    """System first, then left and right records. See Universe.Objectivity.system."""
    if psi.dim != 2:
        raise ValueError("one system qubit required")
    a, b = psi.amplitudes
    zero = psi.ring.zero()
    if encoding == "copies":
        return State((a,) + (zero,) * 6 + (b,))
    if encoding == "parity":
        h = psi.ring.constant(g(Fraction(1, 2), Fraction(1, 2)))
        return State((a * h, zero, zero, a * h, zero, b * h, b * h, zero))
    raise ValueError("unknown encoding")


def error_weight(state: State, read: Literal["left", "right", "xor"]) -> Poly:
    """Born weight where a fixed pointer-basis decoder disagrees with the system."""
    if state.dim != 8 or read not in ("left", "right", "xor"):
        raise ValueError("expected two records and a known decoder")
    error = state.ring.zero()
    for i, weight in enumerate(born(state)):
        system, left, right = i >> 2, (i >> 1) & 1, i & 1
        decoded = {"left": left, "right": right, "xor": left ^ right}[read]
        if decoded != system:
            error = error + weight
    return error
