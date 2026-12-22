"""Rational error certificates from branch records to phase sample limits."""

from collections.abc import Callable, Hashable, Mapping
from fractions import Fraction
from itertools import product
from math import ceil
from typing import TypeVar

K = TypeVar("K", bound=Hashable)
Word = tuple[int, ...]


def _rational(value: int | Fraction) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError("expected an exact rational")
    return Fraction(value)


def _validate(table: Mapping[K, tuple[Fraction, Fraction]]) -> None:
    for p, q in table.values():
        if _rational(p) < 0 or _rational(q) < 0:
            raise ValueError("negative probability")
    if sum(p for p, _ in table.values()) != 1 or sum(q for _, q in table.values()) != 1:
        raise ValueError("both conditional laws must normalize to one")


def decoder_error(
    table: Mapping[K, tuple[Fraction, Fraction]], decoder: Callable[[K], bool]
) -> Fraction:
    """Equal-prior error of a deterministic branch decision, not phase error."""
    _validate(table)
    return sum((p if decoder(x) else q for x, (p, q) in table.items()), Fraction()) / 2


def bayes_error(table: Mapping[K, tuple[Fraction, Fraction]]) -> Fraction:
    """Minimum branch error; no independence or symmetry assumed."""
    _validate(table)
    return sum((min(p, q) for p, q in table.values()), Fraction()) / 2


def visibility_ceiling(error: int | Fraction) -> Fraction:
    """Upper bound on V² from the known exact decoder error (equal priors).

    For a decoder worse than chance, flipping its prediction is allowed.
    If only an upper error estimate is known it must be <= 1/2.
    """
    e = _rational(error)
    if not 0 <= e <= 1:
        raise ValueError("decoder error must lie in [0,1]")
    return 4 * e * (1 - e)


def sample_lower_bound(
    branch_error_upper: int | Fraction,
    target_phase_error: int | Fraction,
    phase_distance_sq: int | Fraction,
) -> int | None:
    """Necessary fresh-copy count, never a sufficient sample guarantee.

    None means the bound rules out the target for every finite count.
    The gain is fixed, records inaccessible and phases are unit Gaussian numbers.
    """
    e = _rational(branch_error_upper)
    target = _rational(target_phase_error)
    dist = _rational(phase_distance_sq)
    if not 0 <= e <= Fraction(1, 2) or not 0 <= target <= Fraction(1, 2):
        raise ValueError("error ceilings must lie in [0,1/2]")
    if not 0 <= dist <= 4:
        raise ValueError("squared unit-phase distance must lie in [0,4]")
    if target == Fraction(1, 2):
        return 0
    denominator = visibility_ceiling(e) * dist
    if denominator == 0:
        return None
    return ceil(4 * (1 - 2 * target) ** 2 / denominator)


def mix_table(
    table: Mapping[K, tuple[Fraction, Fraction]], delta: int | Fraction
) -> dict[K, tuple[Fraction, Fraction]]:
    """Symmetric branch-law mixing; this is not a quantum noise channel."""
    _validate(table)
    d = _rational(delta)
    if not 0 <= d <= 1:
        raise ValueError("mixing probability must lie in [0,1]")
    return {
        x: ((1 - d) * p + d * q, (1 - d) * q + d * p) for x, (p, q) in table.items()
    }


def parity(word: Word) -> bool:
    """Decode from the first three bits only."""
    return bool(sum(word[:3]) % 2)


def noisy_parity_table(
    e: int | Fraction, delta: int | Fraction, readers: int = 3
) -> dict[Word, tuple[Fraction, Fraction]]:
    """Sharp parity family with fixed single-reader error e and joint error delta.

    For 0 <= delta <= e <= 1/2, mix the two complementary parity laws with
    base error a=(e-delta)/(1-2*delta). At delta=e=1/2 take a=0.
    Additional sites copy bit 2; no independence. These are probability laws,
    not a claim that a particular physical noisy channel realizes the gain.
    """
    e, delta = _rational(e), _rational(delta)
    if not 0 <= delta <= e <= Fraction(1, 2):
        raise ValueError("expected 0 <= delta <= e <= 1/2")
    if isinstance(readers, bool) or not isinstance(readers, int) or readers < 3:
        raise ValueError("at least three readers required")
    a = (e - delta) / (1 - 2 * delta) if delta < Fraction(1, 2) else Fraction(0)
    table = {}
    for triple in product((0, 1), repeat=3):
        label = parity(triple)
        mass = 1 - 3 * a / 2 if all(bit == label for bit in triple) else a / 2
        word = (*triple, *((triple[2],) * (readers - 3)))
        table[word] = (Fraction(0), mass) if label else (mass, Fraction(0))
    return mix_table(table, delta)
