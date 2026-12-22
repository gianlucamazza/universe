"""Rumore su più registri, smorzamento d'ampiezza, rumore durante l'interazione.

Le formule chiuse sono dimostrate in `Universe.NoiseRecords`; qui sono
confrontate con il calcolo diretto sulla matrice densità di sistema e
registri. Lo smorzamento ha parametro razionale s, con γ = 1 − s²: gli
operatori sono K = diag(1, s) e L = |0><1| con peso γ, senza radici.
"""

from collections.abc import Sequence
from fractions import Fraction
from itertools import product

from universe.noise_channels import (
    ONE,
    ZERO,
    Matrix,
    Word,
    _square_exact,
    bit_flip_terms,
    copy_state,
    dagger,
    embed,
    identity,
    kron,
    matmul,
    mixture,
    on_site,
)
from universe.phase_estimator import risk
from universe.ring import Gauss, g

LOWER: Matrix = ((ZERO, ONE), (ZERO, ZERO))


def _amplitude(value: int | Fraction) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError("serve un razionale esatto")
    s = Fraction(value)
    if s * s > 1:
        raise ValueError("serve s² al più 1")
    return s


def kraus(terms: Sequence[tuple[Fraction, Matrix]], rho: Matrix) -> Matrix:
    """Canale ρ ↦ Σ w K ρ K†, con pesi razionali e Σ w K†K = 1.

    Il peso sta al posto della radice: l'operatore di Kraus usuale è √w K.
    """
    if any(type(w) not in (int, Fraction) for w, _ in terms):
        raise TypeError("servono pesi razionali esatti")
    if any(w < 0 for w, _ in terms):
        raise ValueError("i pesi devono essere non negativi")
    n = len(rho)
    _square_exact(rho, n)
    total = [[ZERO] * n for _ in range(n)]
    out = [[ZERO] * n for _ in range(n)]
    for w, k in terms:
        _square_exact(k, n)
        gram = matmul(dagger(k), k)
        image = matmul(matmul(k, rho), dagger(k))
        for r in range(n):
            for c in range(n):
                total[r][c] = total[r][c] + g(w) * gram[r][c]
                out[r][c] = out[r][c] + g(w) * image[r][c]
    if tuple(tuple(row) for row in total) != identity(n):
        raise ValueError("gli operatori non conservano la traccia")
    return tuple(tuple(row) for row in out)


def damp_terms(s: int | Fraction) -> list[tuple[Fraction, Matrix]]:
    """`Universe.NoiseRecords.damp`: K = diag(1, s) e L = |0><1| con peso γ."""
    a = _amplitude(s)
    keep: Matrix = ((ONE, ZERO), (ZERO, g(a)))
    return [(Fraction(1), keep), (1 - a * a, LOWER)]


def damp(s: int | Fraction, rho: Matrix) -> Matrix:
    """`Universe.NoiseRecords.damp_entry` su un qubit."""
    a = _amplitude(s)
    return (
        (rho[0][0] + g(1 - a * a) * rho[1][1], g(a) * rho[0][1]),
        (g(a) * rho[1][0], g(a * a) * rho[1][1]),
    )


def is_positive(rho: Matrix) -> bool:
    """`Universe.NoiseRecords.Positive`: hermitiana, diagonale e determinante ≥ 0."""
    (a, b), (c, d) = rho
    return (
        a.im == 0
        and d.im == 0
        and c == b.conj()
        and a.re >= 0
        and d.re >= 0
        and b.re * b.re + b.im * b.im <= a.re * d.re
    )


def damp_law(s: int | Fraction, branch: bool, records: int) -> dict[Word, Fraction]:
    """`Universe.NoiseRecords.dampLaw`: uno smorzamento per registro."""
    a = _amplitude(s)
    table: dict[Word, Fraction] = {}
    for word in product((False, True), repeat=records):
        mass = Fraction(1)
        for bit in word:
            if branch:
                mass *= a * a if bit else 1 - a * a
            else:
                mass *= 0 if bit else 1
        table[word] = mass
    return table


def damp_ceiling(s: int | Fraction, records: int = 1) -> Fraction:
    """V² ≤ (1 − s²)ⁿ: `damp_ceiling` e `damped_ceiling` di `Universe.NoiseRecords`."""
    a = _amplitude(s)
    return (1 - a * a) ** records


def damp_decoder_ceiling(s: int | Fraction) -> Fraction:
    """(1 − s²)(1 + s²), `Universe.NoiseRecords.damp_decoder_ceiling`."""
    a = _amplitude(s)
    return (1 - a * a) * (1 + a * a)


def affinity_sq_rational(table: dict[Word, tuple[Fraction, Fraction]]) -> Fraction:
    """(Σ √(P Q))² quando al più una parola ha P Q ≠ 0: lì la radice si elide."""
    overlaps = [p * q for p, q in table.values() if p * q != 0]
    if len(overlaps) > 1:
        raise ValueError("più di una parola in comune: servono radici")
    return overlaps[0] if overlaps else Fraction(0)


def noisy_records(terms: Sequence[tuple[Fraction, Matrix]], records: int) -> Matrix:
    """Sistema e `records` copie, poi lo stesso canale su ogni registro."""
    joint = copy_state(g(1), g(1), records)
    for site in range(1, records + 1):
        joint = kraus(on_site(terms, site, records + 1), joint)
    return joint


def product_gate(gate_list: Sequence[Matrix]) -> Matrix:
    """`Universe.NoiseRecords.gates`: prodotto tensoriale di porte su un qubit."""
    out: Matrix = ((ONE,),)
    for gate in gate_list:
        out = kron(out, gate)
    return out


def purified_damp_branches(
    s: Fraction, t: Fraction
) -> tuple[tuple[Gauss, ...], tuple[Gauss, ...]]:
    """Registro ⊗ ambiente nei due rami: |00> e s|10> + t|01>, con s² + t² = 1."""
    if s * s + t * t != 1:
        raise ValueError("serve s² + t² = 1")
    return (ONE, ZERO, ZERO, ZERO), (ZERO, g(t), g(s), ZERO)


def purified_damp_gain(s: Fraction, t: Fraction) -> Gauss:
    """Guadagno scambiando l'ambiente, registro intatto e letto: t."""
    u, v = purified_damp_branches(s, t)
    swapped = (v[1], v[0], v[3], v[2])
    return sum((x.conj() * y for x, y in zip(u, swapped, strict=True)), ZERO)


def damped_gain(gain_value: Gauss, s: int | Fraction) -> Gauss:
    """Guadagno dopo lo smorzamento del sistema: s g."""
    return g(_amplitude(s)) * gain_value


def damped_risk(gain_value: Gauss, z: Gauss, s: int | Fraction, n: int) -> Fraction:
    """`Universe.NoiseRecords.damped_risk`: stimatore calibrato su s g."""
    return risk(damped_gain(gain_value, s), z, n)


def cnot(control: int, target: int, qubits: int) -> Matrix:
    """CNOT come permutazione della base, qubit 0 più significativo."""
    if control == target or not (0 <= control < qubits and 0 <= target < qubits):
        raise ValueError("siti non validi")
    size = 2**qubits
    rows = []
    for r in range(size):
        bit = (r >> (qubits - 1 - control)) & 1
        image = r ^ (bit << (qubits - 1 - target))
        rows.append(tuple(ONE if c == image else ZERO for c in range(size)))
    return tuple(rows)


def interaction(p: int | Fraction, system: Matrix, during: bool) -> Matrix:
    """Sistema e due registri vuoti; due scritture e un bit flip sul sistema.

    Con `during` il flip cade fra le due scritture, altrimenti dopo.
    """
    empty: Matrix = ((ONE, ZERO), (ZERO, ZERO))
    joint = kron(kron(system, empty), empty)
    flip = [(w, embed(k, 0, 2)) for w, k in bit_flip_terms(p)]
    first, second = cnot(0, 1, 3), cnot(0, 2, 3)
    joint = matmul(matmul(first, joint), dagger(first))
    if during:
        joint = mixture(flip, joint)
    joint = matmul(matmul(second, joint), dagger(second))
    if not during:
        joint = mixture(flip, joint)
    return joint


def interaction_law(
    p: int | Fraction, system: Matrix, during: bool
) -> dict[tuple[bool, bool, bool], Gauss]:
    """Formula chiusa: `interaction_flip` e `late_flip` di `Universe.NoiseRecords`."""
    q = Fraction(p)
    table: dict[tuple[bool, bool, bool], Gauss] = {}
    for s, a, b in product((False, True), repeat=3):
        follower = b if during else s
        agree = (s == b) if during else (a == b)
        weight = 1 - q if follower == a else q
        table[(s, a, b)] = g(weight) * system[a][a] if agree else ZERO
    return table


def disagreement(joint: Matrix) -> Gauss:
    """Probabilità che i due registri differiscano, sistema tracciato."""
    return sum(
        (joint[k][k] for k in range(8) if ((k >> 1) & 1) != (k & 1)),
        ZERO,
    )
