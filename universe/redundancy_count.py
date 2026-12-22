"""Exact redundancy counts, the two-state cut, and noisy parity.

Mirrors `Universe.RedundancyCount`. The qubits are the indices
``0 .. sum(sizes) - 1`` cut into contiguous blocks; a fragment is a bit mask
on the indices. Nothing here uses the layout argument of the Lean proof: the
state is a vector on all words, the reduced matrices are partial traces with
every bit at its own index, and the optimal error of a fragment is certified
by a projector that commutes with the difference of the two reduced matrices
and splits it into a positive and a negative part. The count is then a
maximum over families of disjoint masks, found by enumeration.

`Universe.RedundancyCount.redundancy_count` predicts the count: zero below
the threshold ``b^2 / (a^2 + b^2)``, the number of blocks from the threshold
up to ``1/2`` excluded, the number of qubits from ``1/2`` on.
`Universe.RedundancyCount.two_state_cut` is the cut for two pure states in
any dimension and `Universe.RedundancyCount.fixed_marginal_parity` the noisy
parity family. Everything is exact; the cost is exponential in the qubits.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from fractions import Fraction

from universe import effects_dimension as dim
from universe.decoder_robustness import bayes_error, decoder_error, noisy_parity_table
from universe.observer_information import information
from universe.ring import Gauss, norm_sq

Real = list[list[Fraction]]
Word = tuple[int, ...]
HALF = Fraction(1, 2)


def _rational(value: object) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError("expected an exact rational")
    return Fraction(value)


def _sizes(sizes: Sequence[int]) -> tuple[int, ...]:
    result = tuple(sizes)
    if not result:
        raise ValueError("at least one block required")
    for n in result:
        if isinstance(n, bool) or not isinstance(n, int):
            raise TypeError("expected integer block lengths")
        if n < 1:
            raise ValueError("every block needs at least one qubit")
    return result


def _mask(mask: int, m: int) -> int:
    if isinstance(mask, bool) or not isinstance(mask, int):
        raise TypeError("expected an integer mask")
    if not 0 <= mask < 1 << m:
        raise ValueError("mask outside the qubits")
    return mask


def block_masks(sizes: Sequence[int]) -> list[int]:
    """`Universe.RedundancyCount.block`: block j as a mask."""
    masks, offset = [], 0
    for n in _sizes(sizes):
        masks.append(((1 << n) - 1) << offset)
        offset += n
    return masks


def layout(sizes: Sequence[int], mask: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """`Universe.RedundancyCount.hidden` and `visible`: bits per block."""
    sizes = _sizes(sizes)
    mask = _mask(mask, sum(sizes))
    seen = tuple((mask & block).bit_count() for block in block_masks(sizes))
    return tuple(n - w for n, w in zip(sizes, seen, strict=True)), seen


def amplitude(sizes: Sequence[int], a: Fraction, b: Fraction, word: int) -> Fraction:
    """a if every block of the word is even, b if every block is odd."""
    parities = {(word & block).bit_count() & 1 for block in block_masks(sizes)}
    if parities == {0}:
        return _rational(a)
    return _rational(b) if parities == {1} else Fraction(0)


def state(sizes: Sequence[int], a: Fraction, b: Fraction) -> list[Fraction]:
    """The unnormalized block-parity vector on all words of the qubits."""
    m = sum(_sizes(sizes))
    return [amplitude(sizes, a, b, word) for word in range(1 << m)]


def submasks(mask: int) -> list[int]:
    """Every assignment of the bits inside the mask, in increasing order."""
    result, sub = [], mask
    while True:
        result.append(sub)
        if sub == 0:
            return result[::-1]
        sub = (sub - 1) & mask


def reduced(psi: Sequence[Fraction], m: int, mask: int) -> Real:
    """`Universe.RedundancyCount.reduced`: trace out the bits off the mask."""
    mask = _mask(mask, m)
    if len(psi) != 1 << m:
        raise ValueError("expected one amplitude per word")
    psi = [_rational(x) for x in psi]
    inside = submasks(mask)
    outside = submasks(((1 << m) - 1) ^ mask)
    return [
        [sum((psi[x | h] * psi[y | h] for h in outside), Fraction(0)) for y in inside]
        for x in inside
    ]


def _trace(matrix: Real) -> Fraction:
    return sum((matrix[i][i] for i in range(len(matrix))), Fraction(0))


def _psd(matrix: Real) -> bool:
    m = [row[:] for row in matrix]
    n = len(m)
    if any(m[i][j] != m[j][i] for i in range(n) for j in range(i)):
        return False
    for k in range(n):
        pivot = m[k][k]
        if pivot < 0:
            return False
        if pivot == 0:
            if any(m[k][j] != 0 for j in range(k + 1, n)):
                return False
            continue
        for i in range(k + 1, n):
            if m[i][k] == 0:
                continue
            factor = m[i][k] / pivot
            for j in range(k + 1, n):
                m[i][j] -= factor * m[k][j]
    return True


def certified_gain(difference: Real, accept: Sequence[bool]) -> Fraction | None:
    """The largest ``Tr(M D)`` over effects, if the diagonal projector proves it.

    ``accept`` marks the basis words kept by a projector ``P``. If ``P``
    commutes with ``D``, ``P D P >= 0`` and ``(1 - P) D (1 - P) <= 0``, then
    ``Tr(P D)`` is the sum of the positive eigenvalues of ``D``: ``P`` reaches
    it and ``P D P`` bounds every effect. Otherwise the answer is None.
    """
    n = len(difference)
    if len(accept) != n:
        raise ValueError("dimension mismatch")
    for i in range(n):
        for j in range(n):
            if accept[i] != accept[j] and difference[i][j] != 0:
                return None
    kept = [i for i in range(n) if accept[i]]
    rest = [i for i in range(n) if not accept[i]]
    if not _psd([[difference[i][j] for j in kept] for i in kept]):
        return None
    if not _psd([[-difference[i][j] for j in rest] for i in rest]):
        return None
    return sum((difference[i][i] for i in kept), Fraction(0))


def fragment_error(
    sizes: Sequence[int], a: Fraction, b: Fraction, mask: int
) -> Fraction:
    """The least error of any effect on the fragment, as a fraction of the mass.

    The candidates are the parity projectors of the nonempty sets of bits of
    the fragment; no knowledge of the blocks is used. A fragment with equal
    reduced matrices has error ``1/2``.
    """
    sizes = _sizes(sizes)
    m = sum(sizes)
    mask = _mask(mask, m)
    rho_u = reduced(state(sizes, a, b), m, mask)
    rho_v = reduced(state(sizes, b, a), m, mask)
    total = _trace(rho_u)
    if total != _trace(rho_v) or total <= 0:
        raise ValueError("expected two branches of equal positive mass")
    n = len(rho_u)
    difference = [[rho_u[i][j] - rho_v[i][j] for j in range(n)] for i in range(n)]
    if all(x == 0 for row in difference for x in row):
        return HALF
    inside = submasks(mask)
    for bits in submasks(mask)[1:]:
        for even in (True, False):
            accept = [((x & bits).bit_count() & 1 == 0) == even for x in inside]
            gain = certified_gain(difference, accept)
            if gain is not None:
                return (1 - gain / total) / 2
    raise ValueError("no parity projector certifies the optimum")


def sufficient(
    sizes: Sequence[int], a: Fraction, b: Fraction, error: Fraction
) -> list[int]:
    """`Universe.RedundancyCount.Reads`: the nonempty fragments within error."""
    error = _rational(error)
    m = sum(_sizes(sizes))
    return [
        mask
        for mask in range(1, 1 << m)
        if error >= HALF or fragment_error(sizes, a, b, mask) <= error
    ]


def packing(masks: Sequence[int]) -> int:
    """The largest number of pairwise disjoint masks, by exhaustive search."""
    masks = list(masks)
    if any(mask <= 0 for mask in masks):
        raise ValueError("expected nonempty fragments")

    def best(start: int, used: int) -> int:
        result = 0
        for k in range(start, len(masks)):
            if masks[k] & used == 0:
                result = max(result, 1 + best(k + 1, used | masks[k]))
        return result

    return best(0, 0)


def redundancy(sizes: Sequence[int], a: Fraction, b: Fraction, error: Fraction) -> int:
    """`Universe.RedundancyCount.Count` by enumeration of all fragments."""
    return packing(sufficient(sizes, a, b, error))


def threshold(a: Fraction, b: Fraction) -> Fraction:
    """``b^2 / (a^2 + b^2)`` for ``b^2 <= a^2``, not both zero."""
    a, b = _rational(a), _rational(b)
    if b * b > a * a or a == 0:
        raise ValueError("expected b^2 <= a^2 and a nonzero")
    return b * b / (a * a + b * b)


def predicted_count(
    sizes: Sequence[int], a: Fraction, b: Fraction, error: Fraction
) -> int:
    """`Universe.RedundancyCount.redundancy_count`."""
    sizes = _sizes(sizes)
    error = _rational(error)
    if error >= HALF:
        return sum(sizes)
    return len(sizes) if error >= threshold(a, b) else 0


def reads(
    sizes: Sequence[int], a: Fraction, b: Fraction, error: Fraction, mask: int
) -> bool:
    """`Universe.RedundancyCount.reads_iff`, extended by `reads_half`."""
    sizes = _sizes(sizes)
    mask = _mask(mask, sum(sizes))
    if _rational(error) >= HALF:
        return True
    whole = any(mask & block == block for block in block_masks(sizes))
    return whole and error >= threshold(a, b)


# Two pure states in any dimension.


def inner(u: dim.Vector, v: dim.Vector) -> Gauss:
    """``<u, v>``, conjugate linear in the first argument."""
    u, v = dim.vector(u), dim.vector(v)
    if len(u) != len(v):
        raise ValueError("dimension mismatch")
    total = Gauss()
    for x, y in zip(u, v, strict=True):
        total = total + x.conj() * y
    return total


def gap(u: dim.Vector, v: dim.Vector) -> Fraction:
    """`Universe.RedundancyCount.gap`: ``nu nu' - |<u, v>|^2``."""
    return dim.norm(u) * dim.norm(v) - norm_sq(inner(u, v))


def gain2(effect: dim.Matrix, u: dim.Vector, v: dim.Vector) -> Fraction:
    """`Universe.RedundancyCount.gain2`: ``nu nu'`` times the gain."""
    return dim.quad(effect, u) * dim.norm(v) - dim.quad(effect, v) * dim.norm(u)


def helstrom(mu: Fraction, u: dim.Vector, v: dim.Vector) -> dim.Matrix:
    """`Universe.RedundancyCount.helstrom`: ``I/2 + mu (nu' |u><u| - nu |v><v|)``."""
    mu = _rational(mu)
    u, v = dim.vector(u), dim.vector(v)
    if len(u) != len(v):
        raise ValueError("dimension mismatch")
    return dim.add(
        dim.scale(HALF, dim.identity(len(u))),
        dim.add(
            dim.scale(mu * dim.norm(v), dim.projector(u)),
            dim.scale(-mu * dim.norm(u), dim.projector(v)),
        ),
    )


def reachable(u: dim.Vector, v: dim.Vector, t: Fraction) -> bool:
    """`Universe.RedundancyCount.two_state_cut`: ``t^2 nu nu' <= gap``."""
    t = _rational(t)
    if t < 0:
        raise ValueError("expected a nonnegative gain")
    scale = dim.norm(u) * dim.norm(v)
    if scale == 0:
        raise ValueError("expected nonzero vectors")
    return t * t * scale <= gap(u, v)


def cut_effect(u: dim.Vector, v: dim.Vector, t: Fraction) -> dim.Matrix | None:
    """An effect of normalized gain exactly ``t``, when ``t`` is reachable."""
    if not reachable(u, v, t):
        return None
    delta = gap(u, v)
    if delta == 0:
        return dim.zero(len(u))
    return helstrom(_rational(t) / (2 * delta), u, v)


# Noisy parity with fixed marginals.


def fixed_marginal(
    e: Fraction, delta: Fraction
) -> tuple[list[Fraction], Fraction, Fraction, Fraction]:
    """`Universe.RedundancyCount.fixed_marginal_parity` on three readers.

    Returns the three single-reader errors, the error of the joint parity,
    the Bayes error and the information of the two laws.
    """
    table = noisy_parity_table(e, delta)

    def reader(i: int) -> Callable[[Word], bool]:
        return lambda w: bool(w[i])

    def parity(w: Word) -> bool:
        return bool(sum(w) % 2)

    single = [decoder_error(table, reader(i)) for i in range(3)]
    return single, decoder_error(table, parity), bayes_error(table), information(table)
