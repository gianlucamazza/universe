"""Order-independent reader contributions: Shapley values and dividends.

The game is v(S) = branch information of the joint outcomes of the readers
in S. The Shapley value alone does not separate copies from parity; the
Harsanyi dividends (Möbius inversion of v) do.
"""

from collections.abc import Callable, Mapping
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial

from universe.observer_information import information

Word = tuple[int, ...]
Table = Mapping[Word, tuple[Fraction, Fraction]]
Game = Callable[[frozenset[int]], Fraction]


def _readers(table: Table) -> int:
    lengths = {len(word) for word in table}
    if len(lengths) != 1:
        raise ValueError("le parole devono avere la stessa lunghezza")
    return lengths.pop()


def marginal(
    table: Table, subset: frozenset[int]
) -> dict[Word, tuple[Fraction, Fraction]]:
    """Joint branch laws of the readers in subset, in increasing order."""
    n = _readers(table)
    if not subset <= frozenset(range(n)):
        raise ValueError("lettore inesistente")
    kept = sorted(subset)
    out: dict[Word, tuple[Fraction, Fraction]] = {}
    for word, (p, q) in table.items():
        key = tuple(word[i] for i in kept)
        a, b = out.get(key, (Fraction(), Fraction()))
        out[key] = a + p, b + q
    return out


def game(table: Table) -> Game:
    """v(S): branch information read by coalition S. v(∅) = 0."""
    cache: dict[frozenset[int], Fraction] = {}

    def v(subset: frozenset[int]) -> Fraction:
        if subset not in cache:
            cache[subset] = information(marginal(table, subset))
        return cache[subset]

    return v


def subsets(players: frozenset[int]) -> list[frozenset[int]]:
    items = sorted(players)
    return [
        frozenset(c)
        for size in range(len(items) + 1)
        for c in combinations(items, size)
    ]


def dividends(v: Game, n: int) -> dict[frozenset[int], Fraction]:
    """Harsanyi dividends d(S) = Σ_{T ⊆ S} (−1)^(|S|−|T|) v(T)."""
    return {
        s: sum(((-1) ** (len(s) - len(t)) * v(t) for t in subsets(s)), Fraction())
        for s in subsets(frozenset(range(n)))
    }


def shapley_by_dividends(v: Game, n: int) -> list[Fraction]:
    """Each coalition's dividend is shared equally among its members."""
    d = dividends(v, n)
    return [sum((d[s] / len(s) for s in d if i in s), Fraction()) for i in range(n)]


def shapley_by_orders(v: Game, n: int) -> list[Fraction]:
    """Average over all n! arrival orders of the marginal increment."""
    total = [Fraction()] * n
    for order in permutations(range(n)):
        seen: frozenset[int] = frozenset()
        for i in order:
            total[i] += v(seen | {i}) - v(seen)
            seen = seen | {i}
    return [x / factorial(n) for x in total]


def shapley_by_last_arrival(v: Game, n: int) -> list[Fraction]:
    """The same average, grouped by who arrives last. Mirrors the Lean `value`."""

    def value(i: int, s: frozenset[int]) -> Fraction:
        if i not in s:
            return Fraction()
        rest = sum((value(i, s - {j}) for j in s if j != i), Fraction())
        return (v(s) - v(s - {i}) + rest) / len(s)

    players = frozenset(range(n))
    return [value(i, players) for i in range(n)]


def copies_table(a2: Fraction, b2: Fraction) -> dict[Word, tuple[Fraction, Fraction]]:
    """Two registers repeating one label with laws (a², b²) and (b², a²)."""
    return {(0, 0): (a2, b2), (1, 1): (b2, a2)}


def parity_pair_table(
    a2: Fraction, b2: Fraction
) -> dict[Word, tuple[Fraction, Fraction]]:
    """Two registers whose parity carries the same label; each alone is blind."""
    return {
        (x, y): (a2 / 2, b2 / 2) if x == y else (b2 / 2, a2 / 2)
        for x, y in product((0, 1), repeat=2)
    }


def copies_and_independent_table(
    e: Fraction,
) -> dict[Word, tuple[Fraction, Fraction]]:
    """Readers 0 and 1 are the same noisy bit; reader 2 is independent.

    Every reader has error e in both branches.
    """
    table: dict[Word, tuple[Fraction, Fraction]] = {}
    for x, z in product((0, 1), repeat=2):
        p = (e if x else 1 - e) * (e if z else 1 - e)
        q = (1 - e if x else e) * (1 - e if z else e)
        table[(x, x, z)] = (p, q)
    return table
