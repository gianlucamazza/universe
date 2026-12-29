from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from universe.certificate.model import Checks
from universe.certificate.render import _format_fraction, _format_matrix
from universe.epistemology import born, expectation, marginal, norm_squared
from universe.interaction import condition, controlled, partial_reduced, reread
from universe.observer import cnot, cnot01, cnot12, determinant_2x2, purity, reduced
from universe.ontology import State, tensor_state
from universe.ring import ZERO_G, Gauss, g
from universe.worlds.qubit import QubitUniverse


def _same_state(left: State, right: State) -> bool:
    return left.dim == right.dim and all(
        a == b for a, b in zip(left.amplitudes, right.amplitudes, strict=True)
    )


def _gauss_dagger(matrix: list[list[Gauss]]) -> list[list[Gauss]]:
    size = len(matrix)
    return [[matrix[j][i].conj() for j in range(size)] for i in range(size)]


def _gauss_matmul(
    left: list[list[Gauss]], right: list[list[Gauss]]
) -> list[list[Gauss]]:
    size = len(left)
    product: list[list[Gauss]] = []
    for i in range(size):
        row: list[Gauss] = []
        for j in range(size):
            total = ZERO_G
            for k in range(size):
                total += left[i][k] * right[k][j]
            row.append(total)
        product.append(row)
    return product


def _is_gauss_identity(matrix: list[list[Gauss]]) -> bool:
    size = len(matrix)
    for i in range(size):
        for j in range(size):
            expected = g(1) if i == j else g(0)
            if matrix[i][j] != expected:
                return False
    return True


def _real_fraction(value: Gauss) -> Fraction:
    if value.im != 0:
        raise ValueError("atteso un peso reale")
    return value.re


def corollary_point() -> dict[str, Gauss]:
    """Il punto `c = 3/5`, `s = 4/5`, `n = e_x` del corollario."""
    return {
        "c": g(Fraction(3, 5)),
        "s": g(Fraction(4, 5)),
        "nx": g(1),
        "ny": g(0),
        "nz": g(0),
    }


def corollary_matrix(world: QubitUniverse) -> list[list[Gauss]]:
    """`U` valutata nel punto del corollario."""
    point = corollary_point()
    return [[entry.evaluate(point) for entry in row] for row in world.U.rows]


def corollary_cells(
    world: QubitUniverse,
) -> tuple[tuple[Fraction, ...], tuple[Fraction, ...]]:
    """Pesi delle otto celle di tre copie di `Φ|0⟩`, sulle due parentesizzazioni.

    È il triplo tensore che il corollario stampa accanto a `P(0)` e `P(1)`.
    """
    point = corollary_point()
    factor = world.evolve(world.ground())
    triple_left = tensor_state(tensor_state(factor, factor), factor)
    triple_right = tensor_state(factor, tensor_state(factor, factor))
    left = tuple(_real_fraction(weight.evaluate(point)) for weight in born(triple_left))
    right = tuple(
        _real_fraction(weight.evaluate(point)) for weight in born(triple_right)
    )
    return left, right


def energy_point(world: QubitUniverse) -> tuple[Gauss, Gauss, Gauss, Gauss]:
    """⟨H⟩ di `|0⟩` e di `Φ|0⟩` nel punto, lungo `e_x` e poi lungo `e_z`.

    L'ordine è prima e dopo `Φ` sull'asse x, poi prima e dopo sull'asse z.
    """
    point = corollary_point()
    ket = world.ground()
    evolved = world.evolve(ket)
    point_z = {**point, "nx": g(0), "ny": g(0), "nz": g(1)}
    return (
        expectation(ket, world.H).evaluate(point),
        expectation(evolved, world.H).evaluate(point),
        expectation(ket, world.H).evaluate(point_z),
        expectation(evolved, world.H).evaluate(point_z),
    )


def cnot_sample(
    world: QubitUniverse,
) -> tuple[tuple[Gauss, ...], tuple[Fraction, ...]]:
    """Evoluzione controllata a `c = 0`, `s = 1`, `n = e_x`.

    `α = 3/5` e `β = −4/5 i`: lo stesso stato che il certificato
    confronta con `α|00⟩ − i β|11⟩`.
    """
    law = {
        "c": g(0),
        "s": g(1),
        "nx": g(1),
        "ny": g(0),
        "nz": g(0),
    }
    idle = tensor_state(world.generic(), world.ground())
    phased = tuple(
        amplitude.substitute(law)
        for amplitude in controlled(world.U).apply(idle).amplitudes
    )
    sample = {
        **law,
        "ar": g(Fraction(3, 5)),
        "ai": g(0),
        "br": g(0),
        "bi": g(Fraction(-4, 5)),
    }
    drawn = tuple(amplitude.evaluate(sample) for amplitude in phased)
    weights = tuple(
        _real_fraction(amplitude.modulus_squared().evaluate(sample))
        for amplitude in phased
    )
    return drawn, weights


def modulus_gauss(value: Gauss) -> Gauss:
    """`|z|²`. L'immaginario è zero."""
    squared = value * value.conj()
    if squared.im != 0:
        raise ValueError("modulo quadro non reale")
    return squared


@dataclass(frozen=True)
class BellPoint:
    """Ampiezze di CNOT(Φ|0⟩ ⊗ |0⟩), determinante e purezza, nel punto."""

    amplitudes: tuple[Gauss, Gauss, Gauss, Gauss]
    determinant: Gauss
    purity: Gauss


@dataclass(frozen=True)
class FriendPoint:
    """Coerenza e purezza dell'amico disfatto e della copia, nel punto."""

    undone_coherence: Gauss
    undone_purity: Gauss
    copied_coherence: Gauss
    copied_other: Gauss
    copied_purity: Gauss
    weight0: Gauss
    weight1: Gauss


@dataclass(frozen=True)
class PartialReading:
    """Coerenza e purezza di una misura parziale."""

    coherence: Gauss
    purity: Gauss


@dataclass(frozen=True)
class LudersPoint:
    """Letture condizionate, norme e seconda lettura, nel punto."""

    read0: tuple[Gauss, Gauss]
    read1: tuple[Gauss, Gauss]
    norm0: Gauss
    norm1: Gauss
    again0: tuple[Gauss, Gauss]
    again1: tuple[Gauss, Gauss]


def bell_point(world: QubitUniverse) -> BellPoint:
    """CNOT(Φ|0⟩ ⊗ |0⟩) nel punto del corollario.

    Lo stesso stato paga il determinante e la purezza del certificato.
    """
    ring = world.scalars.ring
    ground = world.evolve(world.ground())
    rational = corollary_point()
    coupled = cnot(ring).apply(tensor_state(ground, world.ground()))
    amplitudes = coupled.amplitudes
    return BellPoint(
        amplitudes=(
            amplitudes[0].evaluate(rational),
            amplitudes[1].evaluate(rational),
            amplitudes[2].evaluate(rational),
            amplitudes[3].evaluate(rational),
        ),
        determinant=determinant_2x2(coupled).evaluate(rational),
        purity=purity(reduced(coupled, 0, 2, 2)).evaluate(rational),
    )


def friend_point(world: QubitUniverse) -> FriendPoint:
    """Amico disfatto e copia, con `ψ = Φ|0⟩` nel punto del corollario."""
    ring = world.scalars.ring
    ground = world.evolve(world.ground())
    rational = corollary_point()
    lab = tensor_state(tensor_state(ground, world.ground()), world.ground())
    friend_gate = cnot01(ring)
    wigner_gate = cnot12(ring)
    undone_state = friend_gate.apply(friend_gate.apply(lab))
    copied_state = friend_gate.apply(wigner_gate.apply(friend_gate.apply(lab)))
    undone_rho = reduced(undone_state, 0, 2, 4)
    copied_rho = reduced(copied_state, 0, 2, 4)
    wigner_margin = marginal(copied_state, 1, 4, 2)
    return FriendPoint(
        undone_coherence=undone_rho.rows[0][1].evaluate(rational),
        undone_purity=purity(undone_rho).evaluate(rational),
        copied_coherence=copied_rho.rows[0][1].evaluate(rational),
        copied_other=copied_rho.rows[1][0].evaluate(rational),
        copied_purity=purity(copied_rho).evaluate(rational),
        weight0=wigner_margin[0].evaluate(rational),
        weight1=wigner_margin[1].evaluate(rational),
    )


def partial_points(
    world: QubitUniverse,
) -> tuple[PartialReading, PartialReading, PartialReading]:
    """Coerenza e purezza ai coupling `(1, 0)`, `(3/5, 4/5)` e `(0, 1)`."""
    ring = world.scalars.ring
    probe = State(
        (
            ring.constant(g(Fraction(3, 5))),
            ring.constant(g(0, Fraction(-4, 5))),
        )
    )
    probe_rho = partial_reduced(world.U, probe)
    probe_pure = purity(probe_rho)
    axis_x = {"nx": g(1), "ny": g(0), "nz": g(0)}
    readings: list[PartialReading] = []
    for coupling_c, coupling_s in (
        (Fraction(1), Fraction(0)),
        (Fraction(3, 5), Fraction(4, 5)),
        (Fraction(0), Fraction(1)),
    ):
        sample = {**axis_x, "c": g(coupling_c), "s": g(coupling_s)}
        readings.append(
            PartialReading(
                coherence=probe_rho.rows[0][1].evaluate(sample),
                purity=probe_pure.evaluate(sample),
            )
        )
    return readings[0], readings[1], readings[2]


def luders_point(world: QubitUniverse) -> LudersPoint:
    """Stato condizionato e seconda lettura, nel punto del corollario."""
    evolved_ground = world.evolve(world.ground())
    sample = corollary_point()
    pointed = cnot(evolved_ground.ring).apply(
        tensor_state(evolved_ground, world.ground())
    )
    pointed0 = condition(pointed, 0)
    pointed1 = condition(pointed, 1)
    again0 = marginal(reread(evolved_ground, 0), 1, 2, 2)
    again1 = marginal(reread(evolved_ground, 1), 1, 2, 2)
    return LudersPoint(
        read0=(
            pointed0.amplitudes[0].evaluate(sample),
            pointed0.amplitudes[1].evaluate(sample),
        ),
        read1=(
            pointed1.amplitudes[0].evaluate(sample),
            pointed1.amplitudes[1].evaluate(sample),
        ),
        norm0=norm_squared(pointed0).evaluate(sample),
        norm1=norm_squared(pointed1).evaluate(sample),
        again0=(again0[0].evaluate(sample), again0[1].evaluate(sample)),
        again1=(again1[0].evaluate(sample), again1[1].evaluate(sample)),
    )


def _modulus_sq(value: Gauss) -> Fraction:
    return modulus_gauss(value).re


def corollary(rows: Checks, world: QubitUniverse) -> None:
    # --- Corollario razionale, cammino indipendente in aritmetica di Gauss ---
    matrix = corollary_matrix(world)
    point_product = _gauss_matmul(_gauss_dagger(matrix), matrix)
    rational_ok = _is_gauss_identity(point_product)
    rows.add(
        "Corollario",
        "c = 3/5, s = 4/5, n = e_x: U†U = I nei razionali di Gauss",
        rational_ok,
        _format_matrix(matrix) if rational_ok else _format_matrix(point_product),
    )
    column = (matrix[0][0], matrix[1][0])
    prob0 = _modulus_sq(column[0])
    prob1 = _modulus_sq(column[1])
    cell_weights, cell_right = corollary_cells(world)
    expected_cells = tuple(
        Fraction(9, 25) ** (3 - (index.bit_count()))
        * Fraction(16, 25) ** index.bit_count()
        for index in range(8)
    )
    cells_ok = cell_weights == expected_cells and cell_right == expected_cells
    cells_ok = cells_ok and sum(cell_weights) == 1
    probs_ok = prob0 == Fraction(9, 25) and prob1 == Fraction(16, 25) and cells_ok
    cell_detail = " ".join(
        f"{index}:{_format_fraction(weight)}"
        for index, weight in enumerate(cell_weights)
    )
    rows.add(
        "Corollario",
        "nello stesso punto, P(0) = 9/25 e P(1) = 16/25",
        probs_ok,
        cell_detail
        if probs_ok
        else f"P(0) = {prob0}, P(1) = {prob1}; celle = {cell_detail}",
    )
    before_x, after_x, before_z, after_z = energy_point(world)
    energy_point_ok = (
        before_x == g(0) and after_x == g(0) and before_z == g(1) and after_z == g(1)
    )
    rows.add(
        "Corollario",
        "n = e_x: ⟨H⟩ = 0; n = e_z: ⟨H⟩ = 1, prima e dopo Φ",
        energy_point_ok,
        "c = 3/5, s = 4/5, ψ = |0⟩\n"
        "Universe.Symmetry.point_energy_x, Universe.Symmetry.point_energy_z"
        if energy_point_ok
        else f"x {before_x} → {after_x}; z {before_z} → {after_z}",
    )
