"""Visibilità quadratica verso una parola della base, con accesso parziale."""

from dataclasses import dataclass
from fractions import Fraction

from universe.local_recovery import Vector, check_branches
from universe.rational_recovery import Recovery, _exact, synthesize
from universe.ring import ZERO_G, Gauss, g, norm_sq


@dataclass(frozen=True)
class Profile:
    current: Fraction
    best_flip: Fraction  # Anche il massimo sulle stringhe di Pauli.
    ceiling: Fraction


def _sector(v: Vector, access: int, target: int) -> list[Gauss]:
    check_branches(v, v, access)
    _exact(v)
    if type(target) is not int or not 0 <= target < len(v):
        raise ValueError("bersaglio fuori dal registro")
    if sum(map(norm_sq, v)) != 1:
        raise ValueError("il ramo deve essere normalizzato")
    return [x if (i ^ target) & ~access == 0 else ZERO_G for i, x in enumerate(v)]


def profile(v: Vector, access: int, target: int = 0) -> Profile:
    """Confronta identità, flip e limite unitario a parità di accesso."""
    weights = [norm_sq(x) for x in _sector(v, access, target)]
    return Profile(weights[target], max(weights), sum(weights, Fraction()))


def saturate(v: Vector, access: int, z: Gauss, target: int = 0) -> Recovery:
    """Realizza la frontiera se z ne certifica il peso come somma di due quadrati."""
    col = _sector(v, access, target)
    if not isinstance(z, Gauss):
        raise ValueError("ampiezza non gaussiana")
    _exact([z])
    if norm_sq(z) != sum(map(norm_sq, col)):
        raise ValueError("il modulo quadro deve coincidere con il peso del settore")
    if z.is_zero():
        return Recovery(len(v), access, ())
    goal = [ZERO_G] * len(v)
    goal[target] = z
    return _align(goal, col, access)


def _align(goal: Vector, col: Vector, access: int) -> Recovery:
    gate = synthesize(goal, col, access)
    if gate is None:
        raise ArithmeticError("colonne con lo stesso peso non allineate")
    return gate


def improve(v: Vector, access: int, target: int = 0) -> Recovery | None:
    """Passo unitario strettamente migliorativo, oppure None al limite.

    Si applica al ramo corrente. I coefficienti restano esatti, ma la loro
    dimensione può crescere rapidamente con le iterazioni.
    """
    col = _sector(v, access, target)
    p = norm_sq(col[target])
    q = sum(map(norm_sq, col), Fraction()) - p
    if not q:
        return None
    if not p:
        i = next(i for i, x in enumerate(col) if not x.is_zero())
        goal = col.copy()
        goal[target], goal[i] = goal[i], goal[target]
    else:
        k = 2 * (1 - p) / (1 + p * q)
        goal = [g(1 - k) * x for x in col]
        goal[target] = g(1 + q * k) * col[target]
    return _align(goal, col, access)
