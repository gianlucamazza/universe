"""Canali di rumore espliciti sui registri e sul sistema, in aritmetica esatta.

Gli operatori sono matrici di razionali di Gauss. I canali sono miscele
razionali di coniugazioni unitarie: nessuna radice. Le formule chiuse sono
dimostrate in `Universe.NoiseChannels`; qui sono confrontate con il calcolo
diretto sulla matrice densità di sistema e registri.
"""

from collections.abc import Sequence
from fractions import Fraction
from itertools import product

from universe.phase_estimator import risk
from universe.ring import Gauss, g

Matrix = tuple[tuple[Gauss, ...], ...]
Word = tuple[bool, ...]

ZERO = g(0)
ONE = g(1)
IDENTITY: Matrix = ((ONE, ZERO), (ZERO, ONE))
PAULI_X: Matrix = ((ZERO, ONE), (ONE, ZERO))
PAULI_Y: Matrix = ((ZERO, g(0, -1)), (g(0, 1), ZERO))
PAULI_Z: Matrix = ((ONE, ZERO), (ZERO, g(-1)))


def _probability(value: int | Fraction) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError("serve un razionale esatto")
    p = Fraction(value)
    if not 0 <= p <= 1:
        raise ValueError("la probabilità deve stare in [0, 1]")
    return p


def identity(n: int) -> Matrix:
    return tuple(tuple(ONE if r == c else ZERO for c in range(n)) for r in range(n))


def matmul(a: Matrix, b: Matrix) -> Matrix:
    if any(len(row) != len(b) for row in a):
        raise ValueError("dimensioni incompatibili")
    return tuple(
        tuple(
            sum((a[r][k] * b[k][c] for k in range(len(b))), ZERO)
            for c in range(len(b[0]))
        )
        for r in range(len(a))
    )


def dagger(a: Matrix) -> Matrix:
    return tuple(tuple(a[r][c].conj() for r in range(len(a))) for c in range(len(a[0])))


def trace(a: Matrix) -> Gauss:
    return sum((a[k][k] for k in range(len(a))), ZERO)


def kron(a: Matrix, b: Matrix) -> Matrix:
    return tuple(tuple(x * y for x in ra for y in rb) for ra in a for rb in b)


def outer(u: Sequence[Gauss], v: Sequence[Gauss]) -> Matrix:
    """|u><v|."""
    return tuple(tuple(x * y.conj() for y in v) for x in u)


def _square_exact(a: Matrix, n: int) -> None:
    if n <= 0 or len(a) != n or any(len(row) != n for row in a):
        raise ValueError(
            "serve una matrice quadrata non vuota di dimensione compatibile"
        )
    if any(
        not isinstance(z, Gauss)
        or type(z.re) not in (int, Fraction)
        or type(z.im) not in (int, Fraction)
        for row in a
        for z in row
    ):
        raise TypeError("servono componenti razionali esatte")


def mixture(terms: Sequence[tuple[Fraction, Matrix]], rho: Matrix) -> Matrix:
    """Canale a unitari casuali: ρ ↦ Σ w K ρ K†, con pesi razionali di somma 1."""
    if any(type(w) not in (int, Fraction) for w, _ in terms):
        raise TypeError("servono pesi razionali esatti")
    if any(w < 0 for w, _ in terms) or sum(w for w, _ in terms) != 1:
        raise ValueError("i pesi devono essere non negativi e sommare a uno")
    n = len(rho)
    _square_exact(rho, n)
    out = [[ZERO] * n for _ in range(n)]
    for w, k in terms:
        _square_exact(k, n)
        if matmul(dagger(k), k) != identity(n):
            raise ValueError("ogni termine deve essere unitario")
        image = matmul(matmul(k, rho), dagger(k))
        for r in range(n):
            for c in range(n):
                out[r][c] = out[r][c] + g(w) * image[r][c]
    return tuple(tuple(row) for row in out)


def embed(op: Matrix, before: int, after: int) -> Matrix:
    """`op` su un qubit, con `before` qubit prima e `after` dopo."""
    out = op
    for _ in range(before):
        out = kron(IDENTITY, out)
    for _ in range(after):
        out = kron(out, IDENTITY)
    return out


def bit_flip_terms(p: int | Fraction) -> list[tuple[Fraction, Matrix]]:
    q = _probability(p)
    return [(1 - q, IDENTITY), (q, PAULI_X)]


def phase_flip_terms(p: int | Fraction) -> list[tuple[Fraction, Matrix]]:
    q = _probability(p)
    return [(1 - q, IDENTITY), (q, PAULI_Z)]


def depolarize_terms(q: int | Fraction) -> list[tuple[Fraction, Matrix]]:
    """Con probabilità q lo stato diventa quello massimamente misto."""
    w = _probability(q)
    return [
        (1 - 3 * w / 4, IDENTITY),
        *((w / 4, k) for k in (PAULI_X, PAULI_Y, PAULI_Z)),
    ]


def on_site(
    terms: Sequence[tuple[Fraction, Matrix]], site: int, qubits: int
) -> list[tuple[Fraction, Matrix]]:
    """Lo stesso canale sul qubit `site` di un registro di `qubits` qubit."""
    if not 0 <= site < qubits:
        raise ValueError("sito fuori dal registro")
    return [(w, embed(k, site, qubits - site - 1)) for w, k in terms]


def bit_flip(p: int | Fraction, rho: Matrix) -> Matrix:
    """`Universe.NoiseChannels.bit_flip_entry` su un qubit."""
    q = g(_probability(p))
    return tuple(
        tuple(g(1) * rho[r][c] - q * rho[r][c] + q * rho[1 - r][1 - c] for c in (0, 1))
        for r in (0, 1)
    )


def phase_flip(p: int | Fraction, rho: Matrix) -> Matrix:
    """`Universe.NoiseChannels.phase_flip_entry`: fuori diagonale per 1 − 2p."""
    s = g(1 - 2 * _probability(p))
    return tuple(
        tuple(rho[r][c] if r == c else s * rho[r][c] for c in (0, 1)) for r in (0, 1)
    )


def depolarize(q: int | Fraction, rho: Matrix) -> Matrix:
    """`Universe.NoiseChannels.depolarize_entry`: (1 − q) ρ + q tr(ρ) 1/2."""
    w = _probability(q)
    half = g(w / 2) * trace(rho)
    return tuple(
        tuple(g(1 - w) * rho[r][c] + (half if r == c else ZERO) for c in (0, 1))
        for r in (0, 1)
    )


def reading(rho: Matrix) -> tuple[Fraction, ...]:
    """Legge di lettura nella base computazionale: la diagonale."""
    if any(rho[k][k].im != 0 for k in range(len(rho))):
        raise ValueError("diagonale non reale")
    return tuple(rho[k][k].re for k in range(len(rho)))


def mix(delta: int | Fraction, p: Fraction, q: Fraction) -> Fraction:
    """`Universe.DecoderRobustness.mix`."""
    d = Fraction(delta)
    return (1 - d) * p + d * q


def gain(gate: Matrix, block: Matrix) -> Gauss:
    """Coerenza dopo la porta controllata dal ramo: tr(C U†).

    `block` è il blocco fuori diagonale fra i due rami, sul registro.
    """
    return trace(matmul(block, dagger(gate)))


def branch_blocks(joint: Matrix) -> tuple[Matrix, Matrix, Matrix]:
    """Blocchi (00, 11, 01) di una matrice su sistema ⊗ registro."""
    half = len(joint) // 2
    return (
        tuple(row[:half] for row in joint[:half]),
        tuple(row[half:] for row in joint[half:]),
        tuple(row[half:] for row in joint[:half]),
    )


def copy_state(alpha: Gauss, beta: Gauss, records: int) -> Matrix:
    """Matrice densità di α|0>|0…0> + β|1>|1…1>, sistema per primo."""
    size = 2 ** (records + 1)
    psi = [ZERO] * size
    psi[0] = alpha
    psi[size - 1] = beta
    return outer(psi, psi)


def reading_ceiling(p: int | Fraction) -> Fraction:
    """V² ≤ 4p(1 − p), `Universe.NoiseChannels.bit_flip_ceiling`, per p ≤ 1/2."""
    q = _probability(p)
    if q > Fraction(1, 2):
        raise ValueError("serve p al più 1/2")
    return 4 * q * (1 - q)


def flip_law(p: int | Fraction, branch: bool, records: int) -> dict[Word, Fraction]:
    """`Universe.NoiseChannels.flipLaw`: un bit flip indipendente per registro."""
    q = _probability(p)
    table: dict[Word, Fraction] = {}
    for word in product((False, True), repeat=records):
        mass = Fraction(1)
        for bit in word:
            mass *= 1 - q if bit == branch else q
        table[word] = mass
    return table


def majority(word: Word) -> bool:
    return 2 * sum(word) > len(word)


def majority_error(p: int | Fraction) -> Fraction:
    """Errore del voto su tre registri: p²(3 − 2p)."""
    q = _probability(p)
    return q * q * (3 - 2 * q)


def independent_ceiling(p: int | Fraction, records: int) -> Fraction:
    """(4p(1 − p))ⁿ, `Universe.NoiseChannels.independent_ceiling`."""
    q = _probability(p)
    return (4 * q * (1 - q)) ** records


def purified_branches(
    a: Fraction, b: Fraction
) -> tuple[tuple[Gauss, ...], tuple[Gauss, ...]]:
    """Registro ⊗ ancella nei due rami, dopo il CNOT dall'ancella al registro.

    L'ancella parte da a|0> + b|1> con a² + b² = 1; il registro copia il ramo.
    """
    if a * a + b * b != 1:
        raise ValueError("serve a² + b² = 1")
    x, y = g(a), g(b)
    return (x, ZERO, ZERO, y), (ZERO, y, x, ZERO)


def trace_ancilla(u: Sequence[Gauss], v: Sequence[Gauss]) -> Matrix:
    """Blocco del registro Σ_j u(r, j) conj v(c, j), ancella per ultima."""
    return tuple(
        tuple(
            sum((u[2 * r + j] * v[2 * c + j].conj() for j in (0, 1)), ZERO)
            for c in (0, 1)
        )
        for r in (0, 1)
    )


def purified_gain(a: Fraction, b: Fraction) -> Gauss:
    """Guadagno scambiando l'ancella, registro intatto e letto: 2ab."""
    u, v = purified_branches(a, b)
    swapped = (v[1], v[0], v[3], v[2])
    return sum((x.conj() * y for x, y in zip(u, swapped, strict=True)), ZERO)


def dephased_gain(gain_value: Gauss, p: int | Fraction) -> Gauss:
    """Guadagno dopo lo sfasamento del sistema: (1 − 2p) g."""
    return g(1 - 2 * _probability(p)) * gain_value


def dephased_risk(gain_value: Gauss, z: Gauss, p: int | Fraction, n: int) -> Fraction:
    """`Universe.NoiseChannels.dephased_risk`: stimatore calibrato su (1 − 2p) g."""
    return risk(dephased_gain(gain_value, p), z, n)


def dephased_ceiling(visibility_sq: Fraction, p: int | Fraction) -> Fraction:
    """(1 − 2p)² V², il tetto usato da `Universe.NoiseChannels.dephased_samples`."""
    if not 0 <= visibility_sq <= 1:
        raise ValueError("serve V² in [0, 1]")
    s = 1 - 2 * _probability(p)
    return s * s * visibility_sq
