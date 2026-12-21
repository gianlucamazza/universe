"""Recupero locale con ampiezze complesse e stringhe di Pauli controllate.

I rami u e v sono vettori di 2^n ampiezze in ℚ(i), con il bit i del
indice sul sito i. L'accesso è una maschera di siti. Una stringa di Pauli
è una coppia (x, z) di maschere dentro l'accesso: si applica prima Z^z,
poi X^x, quindi sui siti di x & z agisce XZ.
"""

from collections.abc import Sequence
from fractions import Fraction

from universe.ring import ZERO_G, Gauss

Vector = Sequence[Gauss]


def _check(u: Vector, v: Vector, access: int) -> None:
    size = len(u)
    if not size or size & (size - 1) or size != len(v):
        raise ValueError("serve una dimensione comune 2^n")
    if type(access) is not int or not 0 <= access < size:
        raise ValueError("accesso fuori dal registro")
    for vector in (u, v):
        if any(not isinstance(x, Gauss) for x in vector):
            raise ValueError("servono ampiezze in ℚ(i)")
        if all(x.is_zero() for x in vector):
            raise ValueError("ramo nullo")


def _submasks(mask: int) -> list[int]:
    out, s = [], mask
    while True:
        out.append(s)
        if not s:
            return out
        s = (s - 1) & mask


def norm_sq(z: Gauss) -> Fraction:
    return z.re * z.re + z.im * z.im


def apply_pauli(v: Vector, x: int, z: int) -> list[Gauss]:
    """X^x Z^z v."""
    out = [ZERO_G] * len(v)
    for w, a in enumerate(v):
        out[w ^ x] = -a if (w & z).bit_count() % 2 else a
    return out


def signal(u: Vector, v: Vector, x: int, z: int) -> Gauss:
    """⟨u| X^x Z^z v⟩, cioè g nella coerenza g z / 2 del sistema."""
    _check(u, v, x | z)
    total = ZERO_G
    for a, b in zip(u, apply_pauli(v, x, z), strict=True):
        total = total + a.conj() * b
    return total


def gram(u: Vector, v: Vector, access: int) -> dict[tuple[int, int], Gauss]:
    """G[a, a'] = ⟨u_a, v_a'⟩ sulle componenti inaccessibili."""
    _check(u, v, access)
    hidden = (len(u) - 1) ^ access
    words = _submasks(access)
    rest = _submasks(hidden)
    out = {}
    for a in words:
        for b in words:
            total = ZERO_G
            for r in rest:
                total = total + u[a | r].conj() * v[b | r]
            out[a, b] = total
    return out


def weight(u: Vector, v: Vector, access: int) -> Fraction:
    """Σ |G|². Vale Tr(ρ_u ρ_v) sui siti inaccessibili."""
    return sum((norm_sq(x) for x in gram(u, v, access).values()), Fraction(0))


def collision(u: Vector, v: Vector, access: int) -> Fraction:
    """Tr(ρ_u ρ_v) sui siti inaccessibili, dalle matrici ridotte."""
    _check(u, v, access)
    hidden = (len(u) - 1) ^ access

    def reduced(w: Vector) -> dict[tuple[int, int], Gauss]:
        rho: dict[tuple[int, int], Gauss] = {}
        for i, x in enumerate(w):
            for j, y in enumerate(w):
                if i & access == j & access:
                    key = (i & hidden, j & hidden)
                    rho[key] = rho.get(key, ZERO_G) + x * y.conj()
        return rho

    ru, rv = reduced(u), reduced(v)
    total = ZERO_G
    for (i, j), x in ru.items():
        total = total + x * rv.get((j, i), ZERO_G)
    if total.im:
        raise ArithmeticError("traccia non reale")
    return total.re


def strings(access: int) -> list[tuple[int, int]]:
    """Le 4^|A| stringhe di Pauli sull'accesso."""
    masks = _submasks(access)
    return [(x, z) for x in masks for z in masks]


def witness(u: Vector, v: Vector, access: int) -> tuple[int, int] | None:
    """Una stringa con segnale non nullo, o None se il resto è un registro perfetto."""
    _check(u, v, access)
    for x, z in strings(access):
        if not signal(u, v, x, z).is_zero():
            return x, z
    return None


def flip_witness(u: Vector, v: Vector, access: int) -> int | None:
    """Solo X: il repertorio di FragmentCriterion."""
    _check(u, v, access)
    for x in _submasks(access):
        if not signal(u, v, x, 0).is_zero():
            return x
    return None


def best(u: Vector, v: Vector, access: int) -> tuple[tuple[int, int], Fraction]:
    """La stringa con il massimo |g|²; vale almeno Σ|G|² / 2^|A|."""
    _check(u, v, access)
    return max(
        ((s, norm_sq(signal(u, v, *s))) for s in strings(access)),
        key=lambda item: item[1],
    )


def coherence(u: Vector, v: Vector, x: int, z: int, phase: Gauss) -> Gauss:
    """Entrata (1,0) del sistema per ∣0⟩u + phase ∣1⟩v dopo la stringa controllata."""
    _check(u, v, x | z)
    size = len(u)
    state = list(u) + [phase * a for a in apply_pauli(v, x, z)]
    total = ZERO_G
    for w in range(size):
        total = total + state[size + w] * state[w].conj()
    return total
