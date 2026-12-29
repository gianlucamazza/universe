from __future__ import annotations

from universe.certificate.algebra import calculation
from universe.certificate.composition import composition
from universe.certificate.dynamics import law, symmetry
from universe.certificate.measurement import interaction, observation, observer
from universe.certificate.model import Checks, Theorem
from universe.certificate.research import research_theorems
from universe.certificate.samples import corollary
from universe.certificate.time import time_checks
from universe.worlds.qubit import QubitUniverse


def prove(world: QubitUniverse | None = None) -> list[Theorem]:
    world = world or QubitUniverse()
    rows = Checks()
    calculation(rows, world)
    law(rows, world)
    observation(rows, world)
    composition(rows, world)
    observer(rows, world)
    corollary(rows, world)
    interaction(rows, world)
    symmetry(rows, world)
    time_checks(rows)
    rows.extend(research_theorems())
    return list(rows)
