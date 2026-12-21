"""Accesso minimo a un segnale di fase con soli flip controllati."""

from collections.abc import Sequence
from fractions import Fraction

Vector = Sequence[int | Fraction]


def _check(u: Vector, v: Vector, mask: int) -> None:
    size = len(u)
    if not size or size & (size - 1) or size != len(v):
        raise ValueError("serve una dimensione comune 2^n")
    if type(mask) is not int or not 0 <= mask < size:
        raise ValueError("maschera fuori dal registro")
    for vector in (u, v):
        if any(type(x) not in (int, Fraction) or x < 0 for x in vector):
            raise ValueError("servono ampiezze razionali non negative")
        if not any(vector):
            raise ValueError("ramo nullo")


def witness(u: Vector, v: Vector, access: int) -> int | None:
    """Restituisce una maschera ammissibile, anche 0, o None se non esiste.

    La positività del segnale è invariante per riscalamenti positivi dei rami.
    Non si richiede la normalizzazione. Il bit meno significativo è il sito 0.
    """
    _check(u, v, access)
    hidden = (len(u) - 1) ^ access
    representatives = {i & hidden: i for i, x in enumerate(u) if x}
    for j, y in enumerate(v):
        if y and (j & hidden) in representatives:
            return j ^ representatives[j & hidden]
    return None


def gain(u: Vector, v: Vector, flip: int) -> Fraction:
    """Sovrapposizione dopo il flip. È la visibilità per rami normalizzati."""
    _check(u, v, flip)
    return Fraction(sum(x * v[i ^ flip] for i, x in enumerate(u)))
