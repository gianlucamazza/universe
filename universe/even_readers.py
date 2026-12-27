"""An even number of readers and the parity of all the bits.

Mirrors `Universe.EvenReaders`. Reader ``i`` decides the branch with its own
bit, with any polarity. If the parity of all the ``n`` bits, ``n`` even, is
an optimal decoder with error ``delta``, the errors of the readers sum to at
least ``1/2 + (n - 1) delta``
(`Universe.EvenReaders.even_optimal_obstruction`), and equal errors ``e``
exist exactly for ``floor <= e <= 1 - floor`` with
``floor = delta + (1 - 2 delta) / (2 n)``
(`Universe.EvenReaders.even_parity_errors_iff`). The witness puts the first
branch on ``0..0`` and ``1..1`` and the second evenly on the words with a
single zero. Everything is exact; the tables have ``2^n`` entries.
"""

from __future__ import annotations

from collections.abc import Mapping
from fractions import Fraction
from itertools import product

from universe.decoder_robustness import mix_table
from universe.parity_readers import parity

Word = tuple[int, ...]
Table = dict[Word, tuple[Fraction, Fraction]]
HALF = Fraction(1, 2)


def _rational(value: object) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError("expected an exact rational")
    return Fraction(value)


def _even(n: object) -> int:
    if isinstance(n, bool) or not isinstance(n, int):
        raise TypeError("expected an integer number of readers")
    if n < 2 or n % 2:
        raise ValueError("expected an even number of readers, at least two")
    return n


def hole(n: int, j: int) -> Word:
    """`Universe.EvenReaders.hole`: all ones with a zero at ``j``."""
    if not 0 <= j < n:
        raise ValueError("index out of range")
    return tuple(int(i != j) for i in range(n))


def base_table(n: int, lam: Fraction) -> Table:
    """`Universe.EvenReaders.lawP` and `Universe.EvenReaders.lawQ`: mass
    ``1 - lam`` on ``0..0`` and ``lam`` on ``1..1`` against mass ``1/n`` on
    each word with a single zero."""
    n = _even(n)
    lam = _rational(lam)
    if not 0 <= lam <= 1:
        raise ValueError("expected 0 <= lam <= 1")
    zero = Fraction(0)
    table = {word: (zero, zero) for word in product((0, 1), repeat=n)}
    table[(0,) * n] = (1 - lam, zero)
    table[(1,) * n] = (lam, zero)
    for j in range(n):
        table[hole(n, j)] = (zero, Fraction(1, n))
    return table


def floor(n: int, delta: Fraction) -> Fraction:
    """The least equal individual error when the parity of all the bits is
    optimal with error ``delta``: ``delta + (1 - 2 delta) / (2 n)``."""
    n = _even(n)
    delta = _rational(delta)
    if not 0 <= delta <= HALF:
        raise ValueError("expected 0 <= delta <= 1/2")
    return delta + (1 - 2 * delta) / (2 * n)


def compatible(n: int, e: Fraction, delta: Fraction) -> bool:
    """`Universe.EvenReaders.even_parity_errors_iff` in errors, ``W = 2 delta``
    and ``m = 2 e``."""
    e = _rational(e)
    least = floor(n, delta)
    return least <= e <= 1 - least


def even_table(n: int, e: Fraction, delta: Fraction) -> Table:
    """`Universe.EvenReaders.noisy_parity_even_all`: two laws on ``n`` bits on
    which every reader errs with probability ``e <= 1/2`` and the parity of
    all the bits with probability ``delta``, which is optimal."""
    e = _rational(e)
    least = floor(n, delta)
    delta = _rational(delta)
    if not least <= e <= HALF:
        raise ValueError("expected floor <= e <= 1/2")
    if delta == HALF:
        return mix_table(base_table(n, Fraction(0)), delta)
    lam = (e - delta) / (1 - 2 * delta) * 2 - Fraction(1, n)
    return mix_table(base_table(n, lam), delta)


def parity_optimal(table: Mapping[Word, tuple[Fraction, Fraction]]) -> bool:
    """`Universe.EvenReaders.optimal_pointwise`: the parity of all the bits is
    a Bayes decoder, ``Q <= P`` on even words and ``P <= Q`` on odd ones."""
    return all((q <= p) if parity(w) == 0 else (p <= q) for w, (p, q) in table.items())


def tally(table: Mapping[Word, tuple[Fraction, Fraction]], polarity: Word) -> Fraction:
    """`Universe.EvenReaders.tally` summed over the words: the wrong masses
    of all the readers, counted word by word."""
    total = Fraction(0)
    for word, (p, q) in table.items():
        if len(word) != len(polarity):
            raise ValueError("expected one polarity per reader")
        disagree = sum(b ^ s for b, s in zip(word, polarity, strict=True))
        total += disagree * p + (len(word) - disagree) * q
    return total
