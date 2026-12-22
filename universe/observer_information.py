"""Equal-prior posterior variance: exact rational branch information."""

from collections.abc import Hashable, Mapping
from fractions import Fraction
from typing import TypeVar

K = TypeVar("K", bound=Hashable)


def information(table: Mapping[K, tuple[Fraction, Fraction]]) -> Fraction:
    """Half the triangular discrimination of two normalized branch laws."""
    if any(p < 0 or q < 0 for p, q in table.values()):
        raise ValueError("masse negative")
    if sum(p for p, _ in table.values()) != 1 or sum(q for _, q in table.values()) != 1:
        raise ValueError("le due leggi devono essere normalizzate")
    return sum(
        ((p - q) ** 2 / (2 * (p + q)) for p, q in table.values() if p + q),
        Fraction(),
    )


def contribution(
    table: Mapping[tuple[Hashable, Hashable], tuple[Fraction, Fraction]],
) -> Fraction:
    """Information added by Y given X; no conditional independence assumed."""
    total = information(table)
    rows: dict[Hashable, tuple[Fraction, Fraction]] = {}
    for (x, _), (p, q) in table.items():
        a, b = rows.get(x, (Fraction(), Fraction()))
        rows[x] = a + p, b + q
    return total - information(rows)
