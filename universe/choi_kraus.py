"""Dalla matrice di Choi a una lista di Kraus pesata, in aritmetica esatta.

Il verso inverso della completa positività sui razionali di Gauss: una
mappa lineare con matrice di Choi hermitiana e positiva è Σ w K ρ K† con
pesi razionali non negativi. I teoremi sono in `Universe.ChoiKraus`.

Gli indici della matrice di Choi sono (uscita, ingresso), l'uscita per
prima, come in `universe.complete_positivity.choi`:
J[(r, a), (c, b)] = E(|a><b|)[r][c].

Il calcolo è indipendente da Lean. `factor` elimina i pivot in ordine e
rifiuta ciò che non è positivo; i test lo confrontano con
`universe.effects_dimension.is_psd`, che non costruisce i termini, e
ricompongono la matrice dai termini. `from_choi` ricostruisce la mappa
dalla sola matrice di Choi, senza passare dagli operatori di partenza.
"""

from collections.abc import Sequence
from fractions import Fraction

from universe.complete_positivity import Map, choi
from universe.four_squares import amplitudes
from universe.kraus_channels import (
    ZERO,
    Matrix,
    Term,
    Vector,
    _shape,
    check_matrix,
    identity,
    is_hermitian,
)
from universe.ring import Gauss, g
from universe.visibility_optimum import two_squares

Factor = tuple[Fraction, Vector]

#: `Universe.ChoiKraus.vee`: V†V = 3.
VEE: Matrix = ((g(1), g(-1, 1)), (g(1, 1), g(1)))
#: `Universe.ChoiKraus.third`: il canale unitario ρ ↦ V ρ V† / 3.
THIRD: list[Term] = [(Fraction(1, 3), VEE)]


def factor(m: Matrix) -> list[Factor]:
    """M = Σ w |v><v| con pesi razionali positivi e vettori razionali.

    `Universe.ChoiKraus.factor` e `Universe.ChoiKraus.factor_positive`.
    Rifiuta le matrici non hermitiane e quelle non positive: un pivot
    negativo, o un pivot nullo con la colonna non nulla.
    """
    n = check_matrix(m)
    if not is_hermitian(m):
        raise ValueError("serve una matrice hermitiana")
    rest = [list(row) for row in m]
    out: list[Factor] = []
    for k in range(n):
        pivot = rest[k][k].re
        if pivot < 0:
            raise ValueError("la matrice non è positiva: pivot negativo")
        column = tuple(rest[r][k] for r in range(n))
        if pivot == 0:
            if any(not z.is_zero() for z in column):
                raise ValueError("la matrice non è positiva: pivot nullo")
            continue
        weight = 1 / pivot
        out.append((weight, column))
        for r in range(n):
            for c in range(n):
                rest[r][c] = rest[r][c] - g(weight) * column[r] * column[c].conj()
    return out


def spread(terms: Sequence[Factor], n: int) -> Matrix:
    """Σ w |v><v|, `Universe.ChoiKraus.spread`."""
    out = [[ZERO] * n for _ in range(n)]
    for w, v in terms:
        if len(v) != n:
            raise ValueError("vettore di dimensione sbagliata")
        for r in range(n):
            for c in range(n):
                out[r][c] = out[r][c] + g(w) * v[r] * v[c].conj()
    return tuple(tuple(row) for row in out)


def _system(j: Matrix) -> int:
    size = check_matrix(j)
    n = 1
    while n * n < size:
        n += 1
    if n * n != size:
        raise ValueError("la matrice di Choi deve avere taglia n² per n²")
    return n


def from_choi(j: Matrix) -> Map:
    """La mappa lineare con matrice di Choi J: `Universe.ChoiKraus.ofChoi`."""
    n = _system(j)

    def channel(m: Matrix) -> Matrix:
        check_matrix(m, n)
        return tuple(
            tuple(
                sum(
                    (
                        m[a][b] * j[r * n + a][c * n + b]
                        for a in range(n)
                        for b in range(n)
                    ),
                    ZERO,
                )
                for c in range(n)
            )
            for r in range(n)
        )

    return channel


def kraus_from_choi(j: Matrix) -> list[Term]:
    """La lista di Kraus pesata letta dalla matrice di Choi.

    `Universe.ChoiKraus.fromChoi` e `Universe.ChoiKraus.choi_kraus`. Rifiuta
    le matrici non hermitiane o non positive, cioè le mappe che non sono
    completamente positive. Non chiede la conservazione della traccia.
    """
    n = _system(j)
    return [
        (w, tuple(tuple(v[r * n + a] for a in range(n)) for r in range(n)))
        for w, v in factor(j)
    ]


def partial_trace(j: Matrix) -> Matrix:
    """La traccia parziale sull'uscita: Σ_r J[(r, a), (r, b)], in (b, a)."""
    n = _system(j)
    return tuple(
        tuple(sum((j[r * n + a][r * n + b] for r in range(n)), ZERO) for a in range(n))
        for b in range(n)
    )


def preserves_trace(j: Matrix) -> bool:
    """La condizione separata di `Universe.ChoiKraus.choi_trace`: la traccia
    parziale sull'uscita è l'identità."""
    return partial_trace(j) == identity(_system(j))


def channel_from_map(channel: Map, system: int) -> list[Term]:
    """Una lista di Kraus completa per una mappa lineare data come funzione.

    `Universe.ChoiKraus.choi_channel`. Rifiuta le mappe non completamente
    positive e quelle che non conservano la traccia. La linearità non è
    controllata: la lista riproduce la mappa solo se è lineare.
    """
    j = choi(channel, system)
    terms = kraus_from_choi(j)
    if not preserves_trace(j):
        raise ValueError("la mappa non conserva la traccia")
    return terms


def _scale(c: Gauss, k: Matrix) -> Matrix:
    return tuple(tuple(c * z for z in row) for row in k)


def unweighted(terms: Sequence[Term]) -> list[Term]:
    """La stessa mappa con tutti i pesi uguali a uno e il doppio degli
    operatori: `Universe.ChoiKraus.unweighted`. Ogni peso w ≥ 0 è
    |g|² + |h|², per i quattro quadrati."""
    checked, _ = _shape(terms)
    out: list[Term] = []
    for w, k in checked:
        if w < 0:
            raise ValueError("i pesi devono essere non negativi")
        first, second = amplitudes(w)
        out.append((Fraction(1), _scale(first, k)))
        out.append((Fraction(1), _scale(second, k)))
    return out


def single_operator(terms: Sequence[Term]) -> Matrix | None:
    """Un solo operatore senza peso per una lista di un solo termine, se
    esiste: serve che il peso sia somma di due quadrati razionali.

    `Universe.ChoiKraus.third_no_single` è il caso in cui non esiste. Il
    criterio è esatto per un termine con operatore non nullo: K′ρK′† = w KρK†
    per ogni ρ forza K′ = c K con |c|² = w.
    """
    checked, _ = _shape(terms)
    if len(checked) != 1:
        raise ValueError("serve una lista di un solo termine")
    w, k = checked[0]
    if w < 0:
        raise ValueError("i pesi devono essere non negativi")
    c = two_squares(w)
    return None if c is None else _scale(c, k)
