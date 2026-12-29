from __future__ import annotations

from universe.certificate.model import Checks, Theorem
from universe.ring import g
from universe.worlds.qubit import QubitUniverse


def calculation(rows: Checks, world: QubitUniverse) -> None:
    scalars = world.scalars
    ring = world.scalars.ring
    one = world.scalars.one
    # --- Calcolo: il decisore delle identità è affidabile ---
    gauss = (ring.constant(g(1, 1)) * ring.constant(g(1, -1))) - ring.constant(g(2))
    rows.poly_zero("Calcolo", "(1+i)(1−i) = 2", gauss)

    circle = scalars.c**2 + scalars.s**2 - one
    square = circle * circle
    outside = scalars.c * scalars.s
    square_cofactors, square_zero = square.witness()
    outside_cofactors, outside_zero = outside.witness()
    audit = (
        circle.certification() is None
        and square_cofactors
        and square_zero
        and outside_cofactors
        and not outside_zero
    )
    rows.poly_zero(
        "Calcolo",
        "c² + s² − 1 ≡ 0",
        circle,
        "cofattori: (c²+s²−1)² nell'ideale, c·s fuori"
        if audit
        else "audit del decisore fallito",
    )
    if not audit:
        rows[-1] = Theorem(
            rows[-1].section,
            rows[-1].name,
            False,
            "audit del decisore fallito",
        )

    axis = scalars.nx**2 + scalars.ny**2 + scalars.nz**2 - one
    rows.poly_zero("Calcolo", "nx² + ny² + nz² − 1 ≡ 0", axis)
