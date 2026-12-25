"""Noisy parity with fixed marginals for any number of readers.

Mirrors `Universe.ParityReaders`. The outcomes are the words of ``n`` bits,
one bit per reader, and reader ``i`` decides the branch with its own bit.

For odd ``n`` the base law of the branch ``l`` puts mass ``1 - 2a`` on the
word ``l..l`` and spreads ``2a`` evenly on the words of parity ``l``
(`Universe.ParityReaders.base`); the parity of all the bits reads it without
error and every reader errs with probability ``a``. For even ``n`` one more
reader in front copies the first bit (`Universe.ParityReaders.copy`) and the
joint decoder is the parity of the other bits. Mixing the two base laws with
weight ``delta`` gives `Universe.ParityReaders.fixed_marginal_parity_readers`.

With an even number of readers the parity of all the bits cannot do the
same: `Universe.ParityReaders.even_parity_obstruction`. Everything is exact;
the tables have ``2^n`` entries.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from fractions import Fraction
from itertools import product

from universe.decoder_robustness import decoder_error, mix_table

Word = tuple[int, ...]
Table = dict[Word, tuple[Fraction, Fraction]]
HALF = Fraction(1, 2)


def _rational(value: object) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError("expected an exact rational")
    return Fraction(value)


def _readers(n: object, least: int) -> int:
    if isinstance(n, bool) or not isinstance(n, int):
        raise TypeError("expected an integer number of readers")
    if n < least:
        raise ValueError(f"at least {least} readers required")
    return n


def parity(word: Sequence[int]) -> int:
    """`Universe.BlockStates.parity`."""
    return sum(word) % 2


def base_law(n: int, a: Fraction, label: int) -> dict[Word, Fraction]:
    """`Universe.ParityReaders.base` on an odd number of readers."""
    n = _readers(n, 1)
    if n % 2 == 0:
        raise ValueError("the base law needs an odd number of readers")
    a = _rational(a)
    if not 0 <= a <= HALF:
        raise ValueError("expected 0 <= a <= 1/2")
    if label not in (0, 1):
        raise ValueError("expected a binary label")
    share = 2 * a / (1 << (n - 1))
    law = {}
    for word in product((0, 1), repeat=n):
        mass = share if parity(word) == label else Fraction(0)
        if all(bit == label for bit in word):
            mass += 1 - 2 * a
        law[word] = mass
    return law


def copy_law(law: Mapping[Word, Fraction]) -> dict[Word, Fraction]:
    """`Universe.ParityReaders.copy`: one more reader in front copies bit 0."""
    extended = {}
    for word, mass in law.items():
        for bit in (0, 1):
            extended[(bit, *word)] = mass if bit == word[0] else Fraction(0)
    return extended


def base_error(e: Fraction, delta: Fraction) -> Fraction:
    """`Universe.ParityReaders.base_error`: ``(1 - 2 delta) a = e - delta``."""
    e, delta = _rational(e), _rational(delta)
    if not 0 <= delta <= e <= HALF:
        raise ValueError("expected 0 <= delta <= e <= 1/2")
    return (e - delta) / (1 - 2 * delta) if delta < HALF else Fraction(0)


def base_table(n: int, a: Fraction) -> Table:
    """The two base laws on ``n >= 3`` readers, before mixing."""
    n = _readers(n, 3)
    odd = n if n % 2 else n - 1
    low, high = base_law(odd, a, 0), base_law(odd, a, 1)
    if odd != n:
        low, high = copy_law(low), copy_law(high)
    return {word: (low[word], high[word]) for word in low}


def parity_table(n: int, e: Fraction, delta: Fraction) -> Table:
    """`Universe.ParityReaders.fixed_marginal_parity_readers`: the two laws."""
    return mix_table(base_table(n, base_error(e, delta)), delta)


def joint_decoder(n: int, word: Word) -> bool:
    """Parity of all the bits for odd ``n``, of all but the first for even."""
    n = _readers(n, 3)
    if len(word) != n:
        raise ValueError("expected one bit per reader")
    return bool(parity(word if n % 2 else word[1:]))


def _bit_decoder(i: int, flip: int = 0) -> Callable[[Word], bool]:
    def decide(word: Word) -> bool:
        return bool(word[i] ^ flip)

    return decide


def reader_errors(table: Mapping[Word, tuple[Fraction, Fraction]]) -> list[Fraction]:
    """The error of every reader deciding with its own bit."""
    n = len(next(iter(table)))
    return [decoder_error(table, _bit_decoder(i)) for i in range(n)]


def polarized_wrong_mass(
    table: Mapping[Word, tuple[Fraction, Fraction]], polarity: Sequence[int]
) -> Fraction:
    """Sum over the readers of the wrong masses, reader ``i`` deciding with
    its bit flipped by ``polarity[i]``: twice the sum of the errors."""
    n = len(next(iter(table)))
    if len(polarity) != n or any(s not in (0, 1) for s in polarity):
        raise ValueError("expected one binary polarity per reader")
    total = Fraction(0)
    for i, s in enumerate(polarity):
        total += 2 * decoder_error(table, _bit_decoder(i, s))
    return total


def opposite_parities(table: Mapping[Word, tuple[Fraction, Fraction]]) -> bool:
    """The first law lives on even words and the second on odd ones."""
    return all(
        (q == 0 if parity(word) == 0 else p == 0) for word, (p, q) in table.items()
    )
