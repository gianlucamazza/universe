"""Canali in forma di Kraus pesata, in aritmetica esatta.

Un canale è una lista di coppie (w, K): ρ ↦ Σ w K ρ K†, con w ≥ 0 razionale
e Σ w K†K = 1. Il peso sta al posto della radice: l'operatore usuale è √w K.
I teoremi sono in `Universe.KrausChannels`; qui il calcolo è indipendente,
sulla matrice intera, e rifiuta gli ingressi che non sono canali.
"""

from collections.abc import Callable, Sequence
from fractions import Fraction
from math import isqrt

from universe.ring import Gauss, g, norm_sq

Matrix = tuple[tuple[Gauss, ...], ...]
Vector = tuple[Gauss, ...]
Term = tuple[Fraction, Matrix]

ZERO = g(0)
ONE = g(1)
IDENTITY: Matrix = ((ONE, ZERO), (ZERO, ONE))
PAULI_X: Matrix = ((ZERO, ONE), (ONE, ZERO))
PAULI_Y: Matrix = ((ZERO, g(0, -1)), (g(0, 1), ZERO))
PAULI_Z: Matrix = ((ONE, ZERO), (ZERO, g(-1)))
KET0: Vector = (ONE, ZERO)
KET1: Vector = (ZERO, ONE)
#: Rotazione razionale, `Universe.KrausChannels.rotation`.
ROTATION: Matrix = (
    (g(Fraction(3, 5)), g(Fraction(4, 5))),
    (g(Fraction(4, 5)), g(Fraction(-3, 5))),
)


def _exact(value: object) -> bool:
    return type(value) in (int, Fraction)


def _rational(value: object, name: str) -> Fraction:
    if not _exact(value):
        raise TypeError(f"{name}: serve un razionale esatto")
    assert isinstance(value, (int, Fraction))
    return Fraction(value)


def check_matrix(m: object, n: int | None = None) -> int:
    """Matrice quadrata non vuota di razionali di Gauss esatti; ne dà la taglia."""
    if not isinstance(m, tuple) or any(not isinstance(r, tuple) for r in m):
        raise TypeError("serve una matrice come tupla di tuple")
    if not m:
        raise ValueError("serve una matrice non vuota")
    size = len(m)
    if any(len(row) != size for row in m) or (n is not None and size != n):
        raise ValueError("serve una matrice quadrata di dimensione compatibile")
    for row in m:
        for z in row:
            if not isinstance(z, Gauss) or not _exact(z.re) or not _exact(z.im):
                raise TypeError("servono componenti razionali esatte")
    return size


def check_vector(v: object, n: int) -> None:
    if not isinstance(v, tuple) or len(v) != n:
        raise ValueError("serve un vettore di dimensione compatibile")
    if any(not isinstance(z, Gauss) or not _exact(z.re) or not _exact(z.im) for z in v):
        raise TypeError("servono componenti razionali esatte")


def identity(n: int) -> Matrix:
    return tuple(tuple(ONE if r == c else ZERO for c in range(n)) for r in range(n))


def matmul(a: Matrix, b: Matrix) -> Matrix:
    n = len(a)
    return tuple(
        tuple(sum((a[r][k] * b[k][c] for k in range(n)), ZERO) for c in range(n))
        for r in range(n)
    )


def dagger(a: Matrix) -> Matrix:
    n = len(a)
    return tuple(tuple(a[r][c].conj() for r in range(n)) for c in range(n))


def trace(a: Matrix) -> Gauss:
    return sum((a[k][k] for k in range(len(a))), ZERO)


def kron(a: Matrix, b: Matrix) -> Matrix:
    return tuple(tuple(x * y for x in ra for y in rb) for ra in a for rb in b)


def outer(u: Vector, v: Vector) -> Matrix:
    """|u><v|."""
    return tuple(tuple(x * y.conj() for y in v) for x in u)


def act(a: Matrix, v: Vector) -> Vector:
    return tuple(
        sum((a[r][k] * v[k] for k in range(len(v))), ZERO) for r in range(len(a))
    )


def norm(v: Vector) -> Fraction:
    """‖v‖², `Universe.KrausChannels.norm`."""
    return sum((norm_sq(z) for z in v), Fraction())


def dot(u: Vector, w: Vector) -> Gauss:
    """<u, w>, antilineare nel primo argomento."""
    return sum((x.conj() * y for x, y in zip(u, w, strict=True)), ZERO)


def _scaled_sum(parts: Sequence[tuple[Fraction, Matrix]], n: int) -> Matrix:
    out = [[ZERO] * n for _ in range(n)]
    for w, m in parts:
        for r in range(n):
            for c in range(n):
                out[r][c] = out[r][c] + g(w) * m[r][c]
    return tuple(tuple(row) for row in out)


def _shape(terms: object) -> tuple[list[Term], int]:
    """Controlla forma, esattezza e dimensione comune; non i pesi né la traccia."""
    if not isinstance(terms, (list, tuple)) or not terms:
        raise ValueError("serve una lista non vuota di termini (peso, matrice)")
    checked: list[Term] = []
    size: int | None = None
    for term in terms:
        if not isinstance(term, tuple) or len(term) != 2:
            raise TypeError("ogni termine è una coppia (peso, matrice)")
        w = _rational(term[0], "peso")
        size = check_matrix(term[1], size)
        checked.append((w, term[1]))
    assert size is not None
    return checked, size


def gram(terms: Sequence[Term]) -> Matrix:
    """Σ w K†K, `Universe.KrausChannels.gram`."""
    checked, n = _shape(terms)
    return _scaled_sum([(w, matmul(dagger(k), k)) for w, k in checked], n)


def cogram(terms: Sequence[Term]) -> Matrix:
    """Σ w K K†: l'immagine dell'identità, `Universe.KrausChannels.apply_one`."""
    checked, n = _shape(terms)
    return _scaled_sum([(w, matmul(k, dagger(k))) for w, k in checked], n)


def is_complete(terms: Sequence[Term]) -> bool:
    """`Universe.KrausChannels.Complete`: la mappa conserva la traccia."""
    checked, n = _shape(terms)
    return gram(checked) == identity(n)


def is_unital(terms: Sequence[Term]) -> bool:
    """`Universe.KrausChannels.Unital`."""
    checked, n = _shape(terms)
    return cogram(checked) == identity(n)


def check_channel(terms: Sequence[Term]) -> int:
    """Rifiuta ciò che non è un canale: pesi negativi o traccia non conservata."""
    checked, n = _shape(terms)
    if any(w < 0 for w, _ in checked):
        raise ValueError("i pesi devono essere non negativi")
    if gram(checked) != identity(n):
        raise ValueError("gli operatori non conservano la traccia")
    return n


def raw_apply(terms: Sequence[Term], rho: Matrix) -> Matrix:
    """Σ w K ρ K† senza controllare pesi e traccia: per i controesempi."""
    checked, n = _shape(terms)
    check_matrix(rho, n)
    return _scaled_sum([(w, matmul(matmul(k, rho), dagger(k))) for w, k in checked], n)


def apply(terms: Sequence[Term], rho: Matrix) -> Matrix:
    """`Universe.KrausChannels.apply`, dopo avere verificato che è un canale."""
    check_channel(terms)
    return raw_apply(terms, rho)


def is_hermitian(m: Matrix) -> bool:
    return dagger(m) == m


def form(v: Vector, m: Matrix) -> Gauss:
    """<v, M v>, `Universe.KrausChannels.form`."""
    return dot(v, act(m, v))


def reading(m: Matrix) -> tuple[Fraction, ...]:
    """Legge di lettura: la diagonale, `Universe.KrausChannels.reading`."""
    return tuple(m[k][k].re for k in range(len(m)))


def is_isometry(u: Matrix) -> bool:
    """U†U = 1, l'ipotesi di `Universe.KrausChannels.isometry_of_complete`."""
    n = check_matrix(u)
    return matmul(dagger(u), u) == identity(n)


def gain(gate: Matrix, block: Matrix) -> Gauss:
    """tr(C U†), `Universe.KrausChannels.gain`."""
    n = check_matrix(block)
    check_matrix(gate, n)
    return trace(matmul(block, dagger(gate)))


def weights(terms: Sequence[Term], u: Vector) -> tuple[Fraction, ...]:
    """Legge dell'indice di Kraus con il registro in u: `weight`."""
    n = check_channel(terms)
    check_vector(u, n)
    return tuple(w * norm(act(k, u)) for w, k in terms)


def pieces(
    terms: Sequence[Term], gate: Matrix, u: Vector, v: Vector
) -> tuple[Gauss, ...]:
    """Contributi di Kraus al guadagno: `Universe.KrausChannels.piece`."""
    n = check_channel(terms)
    check_matrix(gate, n)
    check_vector(u, n)
    check_vector(v, n)
    return tuple(g(w) * dot(act(gate, act(k, v)), act(k, u)) for w, k in terms)


def error(p: Sequence[Fraction], q: Sequence[Fraction]) -> Fraction:
    """Errore del miglior decodificatore fra due leggi, a priori uguali."""
    return sum((min(a, b) for a, b in zip(p, q, strict=True)), Fraction()) / 2


def ceiling(e: Fraction) -> Fraction:
    """4e(1 − e): il tetto di `environment_ceiling` e `overlap_ceiling`."""
    if not 0 <= 2 * e <= 1:
        raise ValueError("serve un errore in [0, 1/2]")
    return 4 * e * (1 - e)


def affinity_sq(p: Sequence[Fraction], q: Sequence[Fraction]) -> Fraction | None:
    """(Σ √(P Q))², se ogni prodotto è un quadrato razionale; altrimenti None.

    È il tetto esatto per contributi compatibili (`compatible_total` dà solo
    il maggiorante razionale Σ P · Σ Q).
    """
    total = Fraction(0)
    for a, b in zip(p, q, strict=True):
        x = a * b
        if x < 0:
            raise ValueError("servono leggi non negative")
        n, d = isqrt(x.numerator), isqrt(x.denominator)
        if n * n != x.numerator or d * d != x.denominator:
            return None
        total += Fraction(n, d)
    return total * total


def environment_ceiling(terms: Sequence[Term], u: Vector, v: Vector) -> Fraction:
    """Tetto su ogni porta dall'errore con cui l'indice di Kraus legge il ramo."""
    return ceiling(error(weights(terms, u), weights(terms, v)))


def reading_ceiling(terms: Sequence[Term], u: Vector, v: Vector) -> Fraction:
    """Tetto su |<v, u>|² dall'errore di lettura dopo il canale."""
    p = reading(apply(terms, outer(u, u)))
    q = reading(apply(terms, outer(v, v)))
    return ceiling(error(p, q))


def _probability(value: object) -> Fraction:
    p = _rational(value, "probabilità")
    if not 0 <= p <= 1:
        raise ValueError("la probabilità deve stare in [0, 1]")
    return p


def flip_terms(p: int | Fraction) -> list[Term]:
    """`Universe.KrausChannels.flipKraus`."""
    q = _probability(p)
    return [(1 - q, IDENTITY), (q, PAULI_X)]


def phase_terms(p: int | Fraction) -> list[Term]:
    """`Universe.KrausChannels.phaseKraus`."""
    q = _probability(p)
    return [(1 - q, IDENTITY), (q, PAULI_Z)]


def phase_split_terms(p: int | Fraction) -> list[Term]:
    """`Universe.KrausChannels.phaseSplit`: lo stesso canale, per p ≤ 1/2."""
    q = _probability(p)
    if 2 * q > 1:
        raise ValueError("serve p al più 1/2")
    return [
        (1 - 2 * q, IDENTITY),
        (2 * q, outer(KET0, KET0)),
        (2 * q, outer(KET1, KET1)),
    ]


def depol_terms(q: int | Fraction) -> list[Term]:
    """`Universe.KrausChannels.depolKraus`."""
    p = _probability(q)
    return [
        (1 - 3 * p / 4, IDENTITY),
        (p / 4, PAULI_X),
        (p / 4, PAULI_Y),
        (p / 4, PAULI_Z),
    ]


def damp_terms(s: int | Fraction) -> list[Term]:
    """`Universe.KrausChannels.dampKraus`: diag(1, s) e |0><1| con peso 1 − s²."""
    a = _rational(s, "ampiezza")
    if a * a > 1:
        raise ValueError("serve s² al più 1")
    return [(Fraction(1), ((ONE, ZERO), (ZERO, g(a)))), (1 - a * a, outer(KET0, KET1))]


def classical_terms(table: Sequence[Sequence[int | Fraction]]) -> list[Term]:
    """`Universe.KrausChannels.classical`: table[y][x] è P(y | x)."""
    if len(table) != 2 or any(len(row) != 2 for row in table):
        raise ValueError("serve una tabella 2 × 2")
    t = [[_rational(x, "probabilità") for x in row] for row in table]
    if any(x < 0 for row in t for x in row) or any(
        t[0][x] + t[1][x] != 1 for x in (0, 1)
    ):
        raise ValueError("ogni colonna deve essere una legge di probabilità")
    kets = (KET0, KET1)
    return [(t[y][x], outer(kets[y], kets[x])) for x in (0, 1) for y in (0, 1)]


def flip_table(p: int | Fraction) -> list[list[Fraction]]:
    """`Universe.KrausChannels.flipTable`."""
    q = _probability(p)
    return [[1 - q, q], [q, 1 - q]]


def joint_flip_terms(p: int | Fraction) -> list[Term]:
    """`Universe.KrausChannels.jointKraus`: X ⊗ X con probabilità p."""
    q = _probability(p)
    return [(1 - q, identity(4)), (q, kron(PAULI_X, PAULI_X))]


def joint_damp_terms(s: int | Fraction) -> list[Term]:
    """`Universe.KrausChannels.jointDampKraus`: |11> decade in |00> tutto insieme."""
    a = _rational(s, "ampiezza")
    if a * a > 1:
        raise ValueError("serve s² al più 1")
    keep = tuple(
        tuple((g(a) if r == 3 else ONE) if r == c else ZERO for c in range(4))
        for r in range(4)
    )
    drop = tuple(
        tuple(ONE if (r, c) == (0, 3) else ZERO for c in range(4)) for r in range(4)
    )
    return [(Fraction(1), keep), (1 - a * a, drop)]


def on_each(terms: Sequence[Term]) -> list[Term]:
    """Lo stesso canale su un qubit, indipendente, su due registri."""
    return [(w * x, kron(k, m)) for w, k in terms for x, m in terms]


def copies(branch: bool, records: int) -> Vector:
    """Vettore di `records` copie del ramo: |b…b>."""
    index = (2**records - 1) if branch else 0
    return tuple(ONE if k == index else ZERO for k in range(2**records))


def parity_mass(law: Sequence[Fraction]) -> Fraction:
    """Probabilità che due registri siano in disaccordo."""
    if len(law) != 4:
        raise ValueError("serve la legge di due registri")
    return law[1] + law[2]


def best_copy_gain(kind: str, parameter: int | Fraction, records: int = 1) -> Fraction:
    """Massimo di V² su tutte le porte isometriche, su copie con rumore indipendente.

    `Universe.KrausChannels.copy_best_gain`, `flip_best_gain`, `records_best_gain`.
    """
    x = _rational(parameter, "parametro")
    factor: dict[str, Callable[[Fraction], Fraction]] = {
        "bit": lambda _: Fraction(1),
        "phase": lambda p: 1 - 2 * p,
        "depol": lambda q: 1 - q,
        "damp": lambda s: s,
    }
    if kind not in factor:
        raise ValueError("canale sconosciuto")
    if records < 1:
        raise ValueError("serve almeno un registro")
    return factor[kind](x) ** (2 * records)
