"""Distribuzioni congiunte di osservatori correlati e limite sulla visibilità."""

from collections.abc import Hashable, Mapping, Sequence
from fractions import Fraction
from math import isqrt

from universe.interference import overlap, weight
from universe.ring import Gauss

Table = Mapping[Hashable, tuple[Fraction, Fraction]]


def joint_table(
    u: Sequence[Gauss], v: Sequence[Gauss], masks: Sequence[int]
) -> dict[tuple[int, ...], tuple[Fraction, Fraction]]:
    """Masse nei due rami della tupla di letture, una maschera per osservatore."""
    overlap(u, v)  # Valida dimensioni e norme.
    if any(not 0 <= mask < len(u) for mask in masks):
        raise ValueError("maschera fuori dalla base dei registri")
    table: dict[tuple[int, ...], tuple[Fraction, Fraction]] = {}
    for i, (a, b) in enumerate(zip(u, v, strict=True)):
        key = tuple(i & mask for mask in masks)
        p, q = table.get(key, (Fraction(), Fraction()))
        table[key] = p + weight(a), q + weight(b)
    return table


def affinity(table: Table, scale: int = 10**30) -> tuple[Fraction, Fraction]:
    """Estremi razionali di Σ√(PQ), larghi al più len(table)/scale.

    Se tutte le radici sono multipli di 1/scale i due estremi coincidono.
    """
    if scale < 1:
        raise ValueError("serve una scala positiva")
    low = high = 0
    for p, q in table.values():
        if p < 0 or q < 0:
            raise ValueError("masse negative")
        square = p * q * scale * scale
        root = isqrt(square.numerator // square.denominator)
        low += root
        high += root + (root * root != square)
    return Fraction(low, scale), Fraction(high, scale)


def informative(
    table: Mapping[tuple[Hashable, Hashable], tuple[Fraction, Fraction]],
) -> bool:
    """Criterio esatto: il secondo osservatore restringe il limite del primo.

    Basta confrontare ogni esito con la massa totale della sua riga: tutti i
    rapporti P:Q coincidono se e solo se ciascuno coincide con quello totale.
    """
    rows: dict[Hashable, tuple[Fraction, Fraction]] = {}
    for (x, _), (p, q) in table.items():
        a, b = rows.get(x, (Fraction(), Fraction()))
        rows[x] = a + p, b + q
    return any(p * rows[x][1] != q * rows[x][0] for (x, _), (p, q) in table.items())
