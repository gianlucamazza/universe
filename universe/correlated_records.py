"""Rumore correlato su n registri, in aritmetica esatta.

Flip congiunto e smorzamento congiunto su n registri come liste di Kraus,
e lo stesso canale indipendente su ogni registro. I teoremi sono in
`Universe.CorrelatedRecords`. Le parole sono numeri: il primo registro è
il bit più alto.
"""

from collections.abc import Sequence
from fractions import Fraction

from universe.kraus_channels import (
    ONE,
    PAULI_X,
    ZERO,
    Matrix,
    Term,
    apply,
    copies,
    identity,
    kron,
    outer,
    reading,
)
from universe.ring import Gauss, g


def _records(n: object) -> int:
    if type(n) is not int or n < 1:
        raise ValueError("serve almeno un registro")
    return n


def _rational(value: object, name: str) -> Fraction:
    if type(value) not in (int, Fraction):
        raise TypeError(f"{name}: serve un razionale esatto")
    assert isinstance(value, (int, Fraction))
    return Fraction(value)


def flip_all(records: int) -> Matrix:
    """X ⊗ … ⊗ X, `Universe.KrausChannels.flipAll`."""
    out: Matrix = PAULI_X
    for _ in range(_records(records) - 1):
        out = kron(out, PAULI_X)
    return out


def joint_flip_terms(p: int | Fraction, records: int) -> list[Term]:
    """`Universe.KrausChannels.jointKraus` su n registri."""
    q = _rational(p, "probabilità")
    if not 0 <= q <= 1:
        raise ValueError("serve una probabilità fra 0 e 1")
    return [(1 - q, identity(2 ** _records(records))), (q, flip_all(records))]


def joint_damp_terms(s: int | Fraction, records: int) -> list[Term]:
    """`Universe.CorrelatedRecords.dampAll`: |1…1> decade in |0…0> tutto insieme."""
    a = _rational(s, "ampiezza")
    if a * a > 1:
        raise ValueError("serve s² al più 1")
    size = 2 ** _records(records)
    last = size - 1
    keep = tuple(
        tuple((g(a) if r == last else ONE) if r == c else ZERO for c in range(size))
        for r in range(size)
    )
    drop = tuple(
        tuple(ONE if (r, c) == (0, last) else ZERO for c in range(size))
        for r in range(size)
    )
    return [(Fraction(1), keep), (1 - a * a, drop)]


def independent(terms: Sequence[Term], records: int) -> list[Term]:
    """Lo stesso canale su un qubit, indipendente, su n registri."""
    out = list(terms)
    for _ in range(_records(records) - 1):
        out = [(w * x, kron(k, m)) for w, k in out for x, m in terms]
    return out


def law(terms: Sequence[Term], branch: bool, records: int) -> tuple[Fraction, ...]:
    """Legge di lettura di n copie del ramo dopo il canale."""
    state = copies(branch, _records(records))
    return reading(apply(terms, outer(state, state)))


def disagreement(table: Sequence[Fraction]) -> Fraction:
    """Probabilità che i registri non siano tutti uguali."""
    return sum(table[1:-1], Fraction())


def ends(records: int, s: int | Fraction) -> tuple[Gauss, ...]:
    """`Universe.CorrelatedRecords.ends`: s sulle due parole costanti."""
    size = 2 ** _records(records)
    value = g(_rational(s, "guadagno"))
    return tuple(value if k in (0, size - 1) else g(0) for k in range(size))


def origin(records: int, t: int | Fraction) -> tuple[Gauss, ...]:
    """`Universe.CorrelatedRecords.origin`: t sulla parola di tutti zeri."""
    size = 2 ** _records(records)
    value = g(_rational(t, "guadagno"))
    return tuple(value if k == 0 else g(0) for k in range(size))


def compatible(
    gain: Sequence[Gauss], p: Sequence[Fraction], q: Sequence[Fraction]
) -> bool:
    """|G(w)|² ≤ P(w) Q(w) su ogni parola."""
    if not len(gain) == len(p) == len(q):
        raise ValueError("servono tre tabelle della stessa taglia")
    return all(
        z.re * z.re + z.im * z.im <= a * b for z, a, b in zip(gain, p, q, strict=True)
    )
