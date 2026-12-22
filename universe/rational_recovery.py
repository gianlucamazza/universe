"""Recupero esatto di un ramo con un'unitaria locale su ℚ(i)."""

from dataclasses import dataclass
from fractions import Fraction

from universe.local_recovery import Vector, check_branches, submasks
from universe.ring import ZERO_G, Gauss, g, norm_sq


def _dot(x: Vector, y: Vector) -> Gauss:
    return sum((a.conj() * b for a, b in zip(x, y, strict=True)), ZERO_G)


def _columns(v: Vector, access: int) -> list[tuple[Gauss, ...]]:
    words = submasks(access)
    return [tuple(v[a | b] for a in words) for b in submasks((len(v) - 1) ^ access)]


def _exact(v: Vector) -> None:
    if any(type(r) not in (int, Fraction) for x in v for r in (x.re, x.im)):
        raise ValueError("servono componenti razionali esatte")


@dataclass(frozen=True)
class _Step:
    direction: tuple[Gauss, ...]
    inverse: Gauss

    def apply(self, z: Vector) -> tuple[Gauss, ...]:
        coefficient = self.inverse * _dot(self.direction, z)
        return tuple(
            a - w * coefficient for a, w in zip(z, self.direction, strict=True)
        )


@dataclass(frozen=True)
class Recovery:
    """La stessa sequenza agisce su tutte le colonne, anche su nuovi ingressi."""

    size: int
    access: int
    steps: tuple[_Step, ...]

    def apply(self, v: Vector) -> list[Gauss]:
        if len(v) != self.size or any(not isinstance(x, Gauss) for x in v):
            raise ValueError("ingresso incompatibile")
        _exact(v)
        words = submasks(self.access)
        out = [ZERO_G] * self.size
        for b in submasks((self.size - 1) ^ self.access):
            col = tuple(v[a | b] for a in words)
            for step in self.steps:
                col = step.apply(col)
            for a, x in zip(words, col, strict=True):
                out[a | b] = x
        return out


def _align_steps(
    source: list[tuple[Gauss, ...]], target: list[tuple[Gauss, ...]]
) -> tuple[_Step, ...] | None:
    """Common rational alignment construction; the caller checks the result."""
    steps: list[_Step] = []
    # Ordine della ricorsione build in Lean. Le colonne già allineate
    # rimangono fisse solo se il nuovo passo è compatibile con le precedenti.
    for i in reversed(range(len(source))):
        x, y = source[i], target[i]
        for step in steps:
            x = step.apply(x)
        if x == y:
            continue
        if _dot(x, x) != _dot(y, y):
            return None
        w = tuple(a - b for a, b in zip(x, y, strict=True))
        d = _dot(w, x)
        scale = norm_sq(d)
        if not scale:
            return None
        steps.append(_Step(w, g(Fraction(d.re) / scale, -Fraction(d.im) / scale)))
    return tuple(steps)


def synthesize(u: Vector, v: Vector, access: int) -> Recovery | None:
    """Costruisce U con (U ⊗ I)v = u, oppure None se i ridotti differiscono.

    Rami non nulli, anche non normalizzati. Non accede al resto in esecuzione.
    """
    check_branches(u, v, access)
    _exact(u)
    _exact(v)
    target, source = _columns(u, access), _columns(v, access)
    steps = _align_steps(source, target)
    if steps is None:
        return None
    gate = Recovery(len(v), access, steps)
    # Controllo finale simultaneo anche in caso di diagonali uguali
    # e coerenze diverse. Ogni passo costruito è già unitario.
    return gate if gate.apply(v) == list(u) else None
