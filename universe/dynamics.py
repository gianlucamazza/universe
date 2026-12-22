"""Dinamica del qubit: Φ = exp(−i φ n·σ).

H = n·σ con Y = [[0, −i], [i, 0]]. Nel quoziente |n| = 1 vale H² = I,
e la serie dell'esponenziale collassa nella forma chiusa

    U = c I − i s H,    φ = ω t / 2.

c e s restano le indeterminate del cerchio. Nella forma chiusa si leggono
come cos φ e sin φ. Quel collasso è `Universe.Qubit.expCoeff_hamiltonian`:
i coefficienti coincidono perché H² = I nel quoziente. Questo modulo
costruisce la forma chiusa.
"""

from __future__ import annotations

from universe.ontology import Operator
from universe.ring import Law, Poly, Ring, g


def pauli_on(ring: Ring) -> tuple[Operator, Operator, Operator]:
    """Le matrici di Pauli su un anello qualsiasi, con `Y = [[0, −i], [i, 0]]`."""
    one, zero = ring.one(), ring.zero()
    i = ring.constant(g(0, 1))
    minus_i = ring.constant(g(0, -1))
    sigma_x = Operator.from_rows([[zero, one], [one, zero]])
    sigma_y = Operator.from_rows([[zero, minus_i], [i, zero]])
    sigma_z = Operator.from_rows([[one, zero], [zero, -one]])
    return sigma_x, sigma_y, sigma_z


def pauli(law: Law) -> tuple[Operator, Operator, Operator]:
    return pauli_on(law.ring)


def axis_hamiltonian(ring: Ring, nx: Poly, ny: Poly, nz: Poly) -> Operator:
    """`n · σ` su un anello qualsiasi. È l'unica definizione di `H`."""
    sigma_x, sigma_y, sigma_z = pauli_on(ring)
    return sigma_x.scale(nx) + sigma_y.scale(ny) + sigma_z.scale(nz)


def hamiltonian(law: Law) -> Operator:
    return axis_hamiltonian(law.ring, law.nx, law.ny, law.nz)


def evolution_cs(cosine: Poly, sine: Poly, generator: Operator) -> Operator:
    """`c I − i s H` per coseno e seno qualsiasi. È l'unica definizione di `U`."""
    eye = Operator.eye(cosine.ring, generator.n)
    minus_i = cosine.ring.constant(g(0, -1))
    return eye.scale(cosine) + generator.scale(minus_i * sine)


def evolution(law: Law, generator: Operator) -> Operator:
    """Forma chiusa c I − i s H, i coefficienti dati da expCoeff_hamiltonian."""
    return evolution_cs(law.c, law.s, generator)
