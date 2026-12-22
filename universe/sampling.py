"""Campioni finiti: leggi esatte degli esiti e costo di distinguere due fasi."""

from collections.abc import Callable, Sequence
from fractions import Fraction
from itertools import product

from universe.ring import Gauss, norm_sq

Word = tuple[bool, ...]


def mean(c: Gauss, gain: Gauss, z: Gauss) -> Fraction:
    """Media della quadratura di direzione c, con |c| = 1, sul sistema recuperato."""
    if norm_sq(c) != 1 or norm_sq(z) != 1 or norm_sq(gain) > 1:
        raise ValueError("servono direzione e fase unitarie e guadagno al più uno")
    return (c.conj() * gain * z).re


def coin(a: Fraction, outcome: bool) -> Fraction:
    if a * a > 1:
        raise ValueError("media fuori da [-1, 1]")
    return (1 + a) / 2 if outcome else (1 - a) / 2


def law(means: Sequence[Fraction]) -> dict[Word, Fraction]:
    """Legge congiunta di esiti indipendenti ±1 con le medie date."""
    table: dict[Word, Fraction] = {}
    for word in product((False, True), repeat=len(means)):
        p = Fraction(1)
        for a, bit in zip(means, word, strict=True):
            p *= coin(a, bit)
        table[word] = p
    return table


def adaptive_law(choose: Callable[[Word], Fraction], n: int) -> dict[Word, Fraction]:
    """Come law, ma la media di ogni prova dipende dagli esiti precedenti."""
    table: dict[Word, Fraction] = {(): Fraction(1)}
    for _ in range(n):
        table = {
            (*word, bit): p * coin(choose(word), bit)
            for word, p in table.items()
            for bit in (False, True)
        }
    return table


def error_weight(p: dict[Word, Fraction], q: dict[Word, Fraction]) -> Fraction:
    """Somma minima dei due errori: il doppio dell'errore a prior uguali."""
    return sum((min(p[word], q[word]) for word in p), Fraction())


def score(word: Word) -> int:
    return sum(1 if bit else -1 for bit in word)


def tail(means: Sequence[Fraction], threshold: Fraction) -> Fraction:
    """Probabilità che lo scarto quadratico del punteggio raggiunga la soglia."""
    centre = sum(means, Fraction())
    return sum(
        (p for w, p in law(means).items() if (score(w) - centre) ** 2 >= threshold),
        Fraction(),
    )
