"""The redundancy count when only the squares of the amplitudes are given.

Mirrors `Universe.RedundancySquares`. The amplitudes ``a``, ``b`` of the
block-parity family enter through ``A = a^2`` and ``B = b^2``, rational and
nonnegative. Here they are symbols: the numbers are the elements
``x + y a + z b + w ab`` of the ring ``Q[a, b] / (a^2 - A, b^2 - B)``, with
rational coordinates. Any real ``a``, ``b`` with these squares is a
homomorphic image of this ring, so an identity proved here holds for them,
rational or not.

The state is a vector on all words, the reduced matrices are partial traces,
and nothing uses the argument of the Lean proof. The difference of the two
reduced matrices turns out rational, so the projector certificate of
`universe.redundancy_count` gives the optimal error of every fragment, and
the count is found by enumeration.
`Universe.RedundancySquares.redundancy_count_squares` predicts it.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction

from universe.redundancy_count import (
    block_masks,
    certified_gain,
    packing,
    reduced,
    state,
    submasks,
)

Real = list[list[Fraction]]
HALF = Fraction(1, 2)


def _rational(value: object) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError("expected an exact rational")
    return Fraction(value)


def _squares(big: object, small: object) -> tuple[Fraction, Fraction]:
    big, small = _rational(big), _rational(small)
    if not 0 <= small <= big:
        raise ValueError("expected 0 <= B <= A")
    return big, small


@dataclass(frozen=True)
class Surd:
    """``one + a_part a + b_part b + ab_part ab`` with ``a^2 = A``, ``b^2 = B``."""

    one: Fraction = Fraction(0)
    a_part: Fraction = Fraction(0)
    b_part: Fraction = Fraction(0)
    ab_part: Fraction = Fraction(0)

    def __add__(self, other: Surd) -> Surd:
        return Surd(
            self.one + other.one,
            self.a_part + other.a_part,
            self.b_part + other.b_part,
            self.ab_part + other.ab_part,
        )

    def __sub__(self, other: Surd) -> Surd:
        return self + other.scale(Fraction(-1))

    def scale(self, c: Fraction) -> Surd:
        return Surd(c * self.one, c * self.a_part, c * self.b_part, c * self.ab_part)

    def times(self, other: Surd, big: Fraction, small: Fraction) -> Surd:
        """The product in ``Q[a, b] / (a^2 - A, b^2 - B)``."""
        x, y = self, other
        return Surd(
            x.one * y.one
            + big * x.a_part * y.a_part
            + small * x.b_part * y.b_part
            + big * small * x.ab_part * y.ab_part,
            x.one * y.a_part
            + x.a_part * y.one
            + small * (x.b_part * y.ab_part + x.ab_part * y.b_part),
            x.one * y.b_part
            + x.b_part * y.one
            + big * (x.a_part * y.ab_part + x.ab_part * y.a_part),
            x.one * y.ab_part
            + x.ab_part * y.one
            + x.a_part * y.b_part
            + x.b_part * y.a_part,
        )

    def is_rational(self) -> bool:
        return self.a_part == 0 and self.b_part == 0 and self.ab_part == 0


ZERO = Surd()
SYMBOL_A = Surd(a_part=Fraction(1))
SYMBOL_B = Surd(b_part=Fraction(1))


def symbolic_state(sizes: Sequence[int], swap: bool = False) -> list[Surd]:
    """The block-parity vector with the symbols ``a`` on the words even in
    every block and ``b`` on the words odd in every block; swapped for the
    other branch."""
    blocks = block_masks(sizes)
    m = sum(sizes)
    even, odd = (SYMBOL_B, SYMBOL_A) if swap else (SYMBOL_A, SYMBOL_B)
    psi = []
    for word in range(1 << m):
        parities = {(word & block).bit_count() & 1 for block in blocks}
        psi.append(even if parities == {0} else odd if parities == {1} else ZERO)
    return psi


def symbolic_reduced(
    psi: Sequence[Surd], m: int, mask: int, big: Fraction, small: Fraction
) -> list[list[Surd]]:
    """The partial trace over the bits off the mask, in the ring of symbols."""
    if len(psi) != 1 << m or not 0 <= mask < 1 << m:
        raise ValueError("expected one amplitude per word and a mask on the qubits")
    inside = submasks(mask)
    outside = submasks(((1 << m) - 1) ^ mask)
    rows = []
    for x in inside:
        row = []
        for y in inside:
            total = ZERO
            for h in outside:
                total = total + psi[x | h].times(psi[y | h], big, small)
            row.append(total)
        rows.append(row)
    return rows


def symbolic_error(
    sizes: Sequence[int], big: Fraction, small: Fraction, mask: int, weight: Real
) -> Surd:
    """Mass minus ``Tr(M rho_u)`` plus ``Tr(M rho_v)``, computed on the
    symbolic states: the sum of the two errors of the weight ``M``."""
    big, small = _squares(big, small)
    m = sum(sizes)
    rho_u = symbolic_reduced(symbolic_state(sizes), m, mask, big, small)
    rho_v = symbolic_reduced(symbolic_state(sizes, swap=True), m, mask, big, small)
    n = len(rho_u)
    if len(weight) != n or any(len(row) != n for row in weight):
        raise ValueError("dimension mismatch")
    total = ZERO
    for x in range(n):
        total = total + rho_u[x][x]
        for y in range(n):
            total = total + (rho_v[x][y] - rho_u[x][y]).scale(_rational(weight[x][y]))
    return total


def error_sq(
    sizes: Sequence[int], big: Fraction, small: Fraction, mask: int, weight: Real
) -> Fraction:
    """`Universe.RedundancySquares.errorSq`: ``A`` times the error sum of the
    branch ``(1, 0)`` plus ``B`` times the error sum of the branch ``(0, 1)``,
    both computed on rational states."""
    big, small = _squares(big, small)
    m = sum(sizes)
    even = reduced(state(sizes, Fraction(1), Fraction(0)), m, mask)
    odd = reduced(state(sizes, Fraction(0), Fraction(1)), m, mask)
    n = len(even)
    if len(weight) != n or any(len(row) != n for row in weight):
        raise ValueError("dimension mismatch")

    def error_of(rho: Real, sigma: Real) -> Fraction:
        total = Fraction(0)
        for x in range(n):
            total += rho[x][x]
            for y in range(n):
                total += _rational(weight[x][y]) * (sigma[x][y] - rho[x][y])
        return total

    return big * error_of(even, odd) + small * error_of(odd, even)


def fragment_error_sq(
    sizes: Sequence[int], big: Fraction, small: Fraction, mask: int
) -> Fraction:
    """The least error of any effect on the fragment, as a fraction of the
    mass, for amplitudes of squares ``A`` and ``B``."""
    big, small = _squares(big, small)
    if big == 0:
        raise ValueError("expected a nonzero state")
    m = sum(sizes)
    rho_u = symbolic_reduced(symbolic_state(sizes), m, mask, big, small)
    rho_v = symbolic_reduced(symbolic_state(sizes, swap=True), m, mask, big, small)
    n = len(rho_u)
    mass = ZERO
    for x in range(n):
        mass = mass + rho_u[x][x]
    entries = [[rho_u[i][j] - rho_v[i][j] for j in range(n)] for i in range(n)]
    if not mass.is_rational() or any(
        not z.is_rational() for row in entries for z in row
    ):
        raise ValueError("the symbols did not cancel")
    total = mass.one
    difference = [[z.one for z in row] for row in entries]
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


def redundancy_profile_sq(
    sizes: Sequence[int], big: Fraction, small: Fraction, errors: Sequence[Fraction]
) -> list[int]:
    """`Universe.RedundancySquares.CountSq` by enumeration of all fragments,
    for several errors at once: the optimal error of each fragment is
    computed one time."""
    m = sum(sizes)
    least = {
        mask: fragment_error_sq(sizes, big, small, mask) for mask in range(1, 1 << m)
    }
    return [
        packing(
            [
                mask
                for mask in range(1, 1 << m)
                if _rational(error) >= HALF or least[mask] <= error
            ]
        )
        for error in errors
    ]


def redundancy_sq(
    sizes: Sequence[int], big: Fraction, small: Fraction, error: Fraction
) -> int:
    """The count at one error."""
    return redundancy_profile_sq(sizes, big, small, [error])[0]


def threshold_sq(big: Fraction, small: Fraction) -> Fraction:
    """``B / (A + B)`` for ``0 <= B <= A``, not both zero."""
    big, small = _squares(big, small)
    if big == 0:
        raise ValueError("expected a nonzero state")
    return small / (big + small)


def predicted_count_sq(
    sizes: Sequence[int], big: Fraction, small: Fraction, error: Fraction
) -> int:
    """`Universe.RedundancySquares.redundancy_count_squares`."""
    error = _rational(error)
    if error >= HALF:
        return sum(sizes)
    return len(tuple(sizes)) if error >= threshold_sq(big, small) else 0
