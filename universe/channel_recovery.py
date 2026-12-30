"""Recovery on all outputs of a finite square channel, without environment access."""

from collections.abc import Sequence

from universe import kraus_channels as kc
from universe.attainment import DEFAULT_BITS, Verdict, classify
from universe.channel_optimum import _conj
from universe.ring import Gauss


def _vector(entries: kc.Vector) -> kc.Vector:
    """Copy a vector. Subclasses could override the arithmetic, so refuse them."""
    copy = tuple(entries)
    if any(type(z) is not Gauss for z in copy):
        raise TypeError("expected exact Gaussian rationals")
    return copy


def classify_recovery(
    terms: Sequence[kc.Term],
    u: kc.Vector,
    v: kc.Vector,
    bits: tuple[int, ...] = DEFAULT_BITS,
) -> tuple[Verdict, kc.Matrix | None]:
    """Bound squared visibility and return an optimal rational gate if certified.

    The verdict uses the matrix classifier's bilinear convention. The returned
    channel gate uses tr(C U†). A missing gate may mean UNDETERMINED.
    """
    # Validate and apply one snapshot: the caller's containers are read only here.
    terms = tuple((w, tuple(_vector(row) for row in k)) for w, k in terms)
    u, v = _vector(u), _vector(v)
    n = kc.check_channel(terms)
    for branch in (u, v):
        kc.check_vector(branch, n)
        if kc.norm(branch) != 1:
            raise ValueError("expected unit branch vectors")
    block = kc.apply(terms, kc.outer(u, v))
    verdict = classify(block, bits)
    witness = verdict.witness
    if witness is None:
        return verdict, None

    gate = _conj(witness.gate)
    if (
        witness.verify(block) != verdict.value
        or not kc.is_isometry(gate)
        or kc.gain(gate, block) != witness.gain
    ):
        raise ArithmeticError("channel recovery witness mismatch")
    return verdict, gate
