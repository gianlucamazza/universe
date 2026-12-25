"""Completa positività, in aritmetica esatta.

`ampliate` è E ⊗ id: la mappa E sul sistema, un ausiliario intatto accanto.
Gli indici del sistema composto sono (sistema, ausiliario), il sistema per
primo, come in `kron(K, 1)`. I teoremi sono in `Universe.CompletePositivity`.

Il calcolo è indipendente da Lean in due modi: `ampliate` applica la mappa
blocco per blocco, senza passare dagli operatori K ⊗ 1, e `choi` dà il
criterio di Choi, che in Lean non c'è.
"""

from collections.abc import Callable, Sequence
from fractions import Fraction

from universe.effects_dimension import is_psd
from universe.kraus_channels import (
    ONE,
    ZERO,
    Matrix,
    Term,
    Vector,
    check_matrix,
    identity,
    kron,
)
from universe.ring import g

Map = Callable[[Matrix], Matrix]

#: Lo stato di Bell (|00> + |11>)/√2, `Universe.CompletePositivity.bell`.
BELL: Matrix = tuple(
    tuple(g(Fraction(1, 2)) if r in (0, 3) and c in (0, 3) else ZERO for c in range(4))
    for r in range(4)
)
#: |01> − |10>, `Universe.CompletePositivity.singlet`.
SINGLET: Vector = (ZERO, ONE, g(-1), ZERO)


def _size(n: object, name: str) -> int:
    if type(n) is not int or n < 1:
        raise ValueError(f"{name}: serve un intero positivo")
    return n


def transpose(m: Matrix) -> Matrix:
    """`Universe.CompletePositivity.transpose`."""
    n = check_matrix(m)
    return tuple(tuple(m[c][r] for c in range(n)) for r in range(n))


def ampliate(channel: Map, m: Matrix, system: int, ancilla: int) -> Matrix:
    """(E ⊗ id)(M), `Universe.CompletePositivity.ampliate`."""
    s, k = _size(system, "sistema"), _size(ancilla, "ausiliario")
    check_matrix(m, s * k)
    blocks = {
        (a, b): channel(
            tuple(tuple(m[i * k + a][j * k + b] for j in range(s)) for i in range(s))
        )
        for a in range(k)
        for b in range(k)
    }
    for block in blocks.values():
        check_matrix(block, s)
    return tuple(
        tuple(blocks[r % k, c % k][r // k][c // k] for c in range(s * k))
        for r in range(s * k)
    )


def lifts(terms: Sequence[Term], ancilla: int) -> list[Term]:
    """Gli operatori K ⊗ 1, `Universe.CompletePositivity.lifts`."""
    one = identity(_size(ancilla, "ausiliario"))
    return [(w, kron(k, one)) for w, k in terms]


def unit(n: int, i: int, j: int) -> Matrix:
    """L'unità di matrice |i><j|."""
    return tuple(
        tuple(ONE if (r, c) == (i, j) else ZERO for c in range(n)) for r in range(n)
    )


def choi(channel: Map, system: int) -> Matrix:
    """La matrice di Choi Σ E(|i><j|) ⊗ |i><j|, cioè (E ⊗ id) sullo stato
    massimamente intrecciato non normalizzato."""
    s = _size(system, "sistema")
    entangled = tuple(
        tuple(
            ONE if r % (s + 1) == 0 and c % (s + 1) == 0 else ZERO for c in range(s * s)
        )
        for r in range(s * s)
    )
    return ampliate(channel, entangled, s, s)


def is_completely_positive(channel: Map, system: int) -> bool:
    """Il criterio di Choi: la matrice di Choi è positiva. Solo nei test."""
    return is_psd(choi(channel, system))
