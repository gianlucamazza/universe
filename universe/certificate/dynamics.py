from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from universe.certificate.model import Checks
from universe.certificate.operators import (
    _certified,
    _first_certificate,
    _free_zero,
    _power,
)
from universe.certificate.render import _format_gauss
from universe.dynamics import axis_hamiltonian, evolution_cs
from universe.epistemology import expectation, norm_squared
from universe.ontology import Operator, State, determinant
from universe.ring import Gauss, Poly, Ring, g
from universe.worlds.qubit import QubitUniverse


@dataclass(frozen=True)
class _BasisChange:
    evolution: bool
    born: bool
    image: tuple[Gauss, Gauss]
    weights: tuple[Gauss, Gauss]
    conjugated: tuple[Gauss, Gauss]


def _origin_zero(left: Poly, right: Poly) -> bool:
    return (left - right).origin.is_zero()


def _gap_zero(left: Poly, right: Poly) -> bool:
    return (left - right).certification() is None


@dataclass(frozen=True)
class _SymbolicBasis:
    evolution: bool
    born: bool


def _symbolic_conjugation(world: QubitUniverse) -> _SymbolicBasis:
    """`V = U` sul quoziente: il resto di `V(Uψ) − (VUV†)(Vψ)` è zero.

    I pesi di Born di `Vψ` nella base `V|k⟩` hanno lo stesso resto.
    """
    basis = world.U
    state = world.generic()
    transported = basis.apply(world.U.apply(state))
    conjugated = basis.matmul(world.U).matmul(basis.dagger())
    pulled = conjugated.apply(basis.apply(state))
    evolution_ok = all(
        _gap_zero(left, right)
        for left, right in zip(transported.amplitudes, pulled.amplitudes, strict=True)
    )
    ring = state.ring
    ket0 = State((ring.one(), ring.zero()))
    ket1 = State((ring.zero(), ring.one()))
    image = basis.apply(state)

    def bracket(bra: State, ket: State) -> Poly:
        total = ring.zero()
        for left, right in zip(bra.amplitudes, ket.amplitudes, strict=True):
            total = total + left.conj() * right
        return total

    weights = tuple(
        bracket(basis.apply(ket), image).modulus_squared() for ket in (ket0, ket1)
    )
    born_ok = all(
        _gap_zero(weight, amplitude.modulus_squared())
        for weight, amplitude in zip(weights, state.amplitudes, strict=True)
    )
    return _SymbolicBasis(evolution_ok, born_ok)


def change_of_basis(world: QubitUniverse) -> _BasisChange:
    """`V` è `U` nel punto `c = 3/5`, `s = 4/5`, `n = e_x`, a entrate costanti.

    L'uguaglianza è sull'origine libera, prima di `reduce`.
    """
    ring = world.scalars.ring
    real = ring.constant(g(Fraction(3, 5)))
    imag = ring.constant(g(0, Fraction(-4, 5)))
    basis = Operator.from_rows([[real, imag], [imag, real]])
    eye = Operator.eye(ring, 2)
    left_unitary = basis.dagger().matmul(basis)
    right_unitary = basis.matmul(basis.dagger())
    unitary = all(
        _origin_zero(entry, target)
        for operator in (left_unitary, right_unitary)
        for row, goal in zip(operator.rows, eye.rows, strict=True)
        for entry, target in zip(row, goal, strict=True)
    )
    state = world.generic()
    conjugated = basis.matmul(world.U).matmul(basis.dagger())
    transported = basis.apply(world.U.apply(state))
    pulled = conjugated.apply(basis.apply(state))
    evolution_same = unitary and all(
        _origin_zero(left, right)
        for left, right in zip(transported.amplitudes, pulled.amplitudes, strict=True)
    )
    ket0 = State((ring.one(), ring.zero()))
    ket1 = State((ring.zero(), ring.one()))
    image = basis.apply(state)

    def bracket(bra: State, ket: State):
        total = ring.zero()
        for left, right in zip(bra.amplitudes, ket.amplitudes, strict=True):
            total = total + left.conj() * right
        return total

    weights = tuple(
        bracket(basis.apply(ket), image).modulus_squared() for ket in (ket0, ket1)
    )
    born = all(
        _origin_zero(weight, amplitude.modulus_squared())
        for weight, amplitude in zip(weights, state.amplitudes, strict=True)
    )
    axis = {
        "c": g(Fraction(3, 5)),
        "s": g(Fraction(4, 5)),
        "nx": g(1),
        "ny": g(0),
        "nz": g(0),
    }
    ground = basis.apply(world.U.apply(world.ground()))
    conjugated_ground = conjugated.apply(basis.apply(world.ground()))
    same_point = all(
        _origin_zero(left, right)
        for left, right in zip(
            ground.amplitudes, conjugated_ground.amplitudes, strict=True
        )
    )
    image0, image1 = (amplitude.evaluate(axis) for amplitude in ground.amplitudes)
    conj0, conj1 = (
        amplitude.evaluate(axis) for amplitude in conjugated_ground.amplitudes
    )
    weight0, weight1 = (
        bracket(basis.apply(ket), basis.apply(world.ground()))
        .modulus_squared()
        .evaluate(axis)
        for ket in (ket0, ket1)
    )
    return _BasisChange(
        evolution_same and same_point,
        born,
        (image0, image1),
        (weight0, weight1),
        (conj0, conj1),
    )


_LAW = ("c1", "s1", "c2", "s2", "nx", "ny", "nz")


@dataclass(frozen=True)
class _TimeLaw:
    group: bool
    circle: bool
    angle: tuple[Gauss, Gauss]
    image: tuple[Gauss, Gauss]


def _pauli_product() -> bool:
    """`(n·σ)(m·σ) = (n·m) I + i (n×m)·σ` nell'anello libero, senza regole."""
    ring = Ring(("nx", "ny", "nz", "mx", "my", "mz"))
    nx, ny, nz, mx, my, mz = (ring.var(name) for name in ring.variables)
    product = axis_hamiltonian(ring, nx, ny, nz).matmul(
        axis_hamiltonian(ring, mx, my, mz)
    )
    dot = nx * mx + ny * my + nz * mz
    crossed = axis_hamiltonian(
        ring,
        ny * mz - nz * my,
        nz * mx - nx * mz,
        nx * my - ny * mx,
    )
    imag = ring.constant(g(0, 1))
    closed = Operator.eye(ring, 2).scale(dot) + crossed.scale(imag)
    gap = product - closed
    return _free_zero(gap) and _first_certificate(gap) is None


def _composition(ring: Ring) -> tuple[Operator, Poly, Poly, Operator]:
    symbol = {name: ring.var(name) for name in _LAW}
    generator = axis_hamiltonian(ring, symbol["nx"], symbol["ny"], symbol["nz"])
    first = evolution_cs(symbol["c1"], symbol["s1"], generator)
    second = evolution_cs(symbol["c2"], symbol["s2"], generator)
    cosine = symbol["c1"] * symbol["c2"] - symbol["s1"] * symbol["s2"]
    sine = symbol["s1"] * symbol["c2"] + symbol["c1"] * symbol["s2"]
    closed = evolution_cs(cosine, sine, generator)
    return first.matmul(second) - closed, cosine, sine, closed


def _axes_pair(ring: Ring) -> tuple[Poly, Poly, Poly, Poly]:
    """`a` e le tre componenti di `b`, come in `evolution_compose_axes`."""
    c1, s1, c2, s2, nx, ny, nz, mx, my, mz = (
        ring.var(name) for name in (*_LAW, "mx", "my", "mz")
    )
    dotted = nx * mx + ny * my + nz * mz
    return (
        c1 * c2 - s1 * s2 * dotted,
        s1 * c2 * nx + c1 * s2 * mx + s1 * s2 * (ny * mz - nz * my),
        s1 * c2 * ny + c1 * s2 * my + s1 * s2 * (nz * mx - nx * mz),
        s1 * c2 * nz + c1 * s2 * mz + s1 * s2 * (nx * my - ny * mx),
    )


def _axes_factors(ring: Ring) -> tuple[Operator, Operator]:
    """`U(c₁, s₁, n)` e `U(c₂, s₂, m)`, gli stessi fattori di `_axes_composition`."""
    c1, s1, c2, s2, nx, ny, nz, mx, my, mz = (
        ring.var(name) for name in (*_LAW, "mx", "my", "mz")
    )
    first = evolution_cs(c1, s1, axis_hamiltonian(ring, nx, ny, nz))
    second = evolution_cs(c2, s2, axis_hamiltonian(ring, mx, my, mz))
    return first, second


def _axes_composition(ring: Ring) -> Operator:
    """`U(c₁, s₁, n) U(c₂, s₂, m) − (a I − i (b·σ))`, su `_LAW` più `mx my mz`."""
    first, second = _axes_factors(ring)
    amplitude, bx, by, bz = _axes_pair(ring)
    closed = evolution_cs(amplitude, ring.one(), axis_hamiltonian(ring, bx, by, bz))
    return first.matmul(second) - closed


@dataclass(frozen=True)
class _AxesPoint:
    amplitude: Gauss
    vector: tuple[Gauss, Gauss, Gauss]
    forward: tuple[Gauss, Gauss]
    backward: tuple[Gauss, Gauss]
    forward_weights: tuple[Gauss, Gauss]
    backward_weights: tuple[Gauss, Gauss]


def axes_point() -> _AxesPoint:
    """Il punto `n = e_x`, `m = e_z`, `c₁ = c₂ = 3/5`, `s₁ = s₂ = 4/5`.

    `a` e `b` vengono da `_axes_pair`. I due ordini sono i fattori di
    `_axes_composition`, applicati a `|0⟩`.
    """
    ring = Ring((*_LAW, "mx", "my", "mz"))
    amplitude, bx, by, bz = _axes_pair(ring)
    first, second = _axes_factors(ring)
    ket = State((ring.one(), ring.zero()))
    forward = first.matmul(second).apply(ket)
    backward = second.matmul(first).apply(ket)
    point = {
        "c1": g(Fraction(3, 5)),
        "s1": g(Fraction(4, 5)),
        "c2": g(Fraction(3, 5)),
        "s2": g(Fraction(4, 5)),
        "nx": g(1),
        "ny": g(0),
        "nz": g(0),
        "mx": g(0),
        "my": g(0),
        "mz": g(1),
    }

    def image(state: State) -> tuple[Gauss, Gauss]:
        return (
            state.amplitudes[0].evaluate(point),
            state.amplitudes[1].evaluate(point),
        )

    def weights(state: State) -> tuple[Gauss, Gauss]:
        return (
            state.amplitudes[0].modulus_squared().evaluate(point),
            state.amplitudes[1].modulus_squared().evaluate(point),
        )

    return _AxesPoint(
        amplitude.evaluate(point),
        (bx.evaluate(point), by.evaluate(point), bz.evaluate(point)),
        image(forward),
        image(backward),
        weights(forward),
        weights(backward),
    )


def _axes_norm() -> bool:
    """`a² + |b|² − 1` in `(gC, gN, gC2, gM)`. Senza `gM` il resto non è zero.

    `set_square` sbuccia `c1` e `nx`. `c2` e `mx` entrano con `certify_extras`:
    `gC2` e `gM` restano fuori da `reduce`, come `gA`.
    """
    ring = Ring((*_LAW, "mx", "my", "mz"))
    ring.set_square("c1", ring.one() - ring.var("s1") ** 2)
    ring.set_square("nx", ring.one() - ring.var("ny") ** 2 - ring.var("nz") ** 2)
    amplitude, bx, by, bz = _axes_pair(ring)
    gap = amplitude**2 + bx**2 + by**2 + bz**2 - ring.one()
    circle = ("c2", ring.one() - ring.var("s2") ** 2)
    axis = ("mx", ring.one() - ring.var("my") ** 2 - ring.var("mz") ** 2)
    return (
        gap.certify_extras((circle,)) is not None
        and gap.certify_extras((circle, axis)) is None
    )


def _time_composition() -> _TimeLaw:
    """Legge di gruppo in `(gN)` e cerchio in `(gC, gC2)`, su anelli freschi.

    `set_square` sbuccia solo `nx`, poi solo `c1`. `c2` entra con `certify_extra`,
    come `gA`: `reduce` non lo sbuccia.
    """
    axis = Ring(_LAW)
    one = axis.one()
    axis.set_square("nx", one - axis.var("ny") ** 2 - axis.var("nz") ** 2)
    on_axis = _certified(_composition(axis)[0])
    not_free = not _certified(_composition(Ring(_LAW))[0])
    circle_ring = Ring(_LAW)
    circle_ring.set_square("c1", circle_ring.one() - circle_ring.var("s1") ** 2)
    circle_misses = not _certified(_composition(circle_ring)[0])

    sphere = Ring(_LAW)
    sphere.set_square("c1", sphere.one() - sphere.var("s1") ** 2)
    _, cosine, sine, _closed = _composition(sphere)
    gap = cosine**2 + sine**2 - sphere.one()
    needs_extra = gap.certification() is not None
    paid = gap.certify_extra("c2", sphere.one() - sphere.var("s2") ** 2) is None

    drawn = compose_point()
    return _TimeLaw(
        group=on_axis and not_free and circle_misses,
        circle=needs_extra and paid,
        angle=(drawn.cosine, drawn.sine),
        image=drawn.image,
    )


@dataclass(frozen=True)
class ComposePoint:
    """Coseno, seno e stato `U U₂|0⟩` nel punto composto."""

    cosine: Gauss
    sine: Gauss
    image: tuple[Gauss, Gauss]


def compose_point() -> ComposePoint:
    """Coseno, seno e `U U₂|0⟩` a `c₁ = c₂ = 3/5`, `s₁ = s₂ = 4/5`, `n = e_x`."""
    point_ring = Ring(_LAW)
    _, cosine, sine, closed = _composition(point_ring)
    point = {
        "c1": g(Fraction(3, 5)),
        "s1": g(Fraction(4, 5)),
        "c2": g(Fraction(3, 5)),
        "s2": g(Fraction(4, 5)),
        "nx": g(1),
        "ny": g(0),
        "nz": g(0),
    }
    evolved = closed.apply(State((point_ring.one(), point_ring.zero())))
    return ComposePoint(
        cosine=cosine.evaluate(point),
        sine=sine.evaluate(point),
        image=(
            evolved.amplitudes[0].evaluate(point),
            evolved.amplitudes[1].evaluate(point),
        ),
    )


def law(rows: Checks, world: QubitUniverse) -> None:
    ring = world.scalars.ring
    one = world.scalars.one
    # --- Legge ---
    eye = Operator.eye(ring, 2)
    rows.op_zero("Legge", "H† = H", world.H.dagger() - world.H)
    rows.op_zero("Legge", "H² = I", world.H.matmul(world.H) - eye)
    rows.op_zero("Legge", "H³ = H", _power(world.H, 3) - world.H)
    rows.op_zero("Legge", "H⁴ = I", _power(world.H, 4) - eye)
    pauli_free = _pauli_product()
    rows.add(
        "Legge",
        "(n·σ)(m·σ) = (n·m) I + i (n×m)·σ nell'anello libero",
        pauli_free,
        "anello (nx, ny, nz, mx, my, mz), senza regole\nUniverse.Qubit.pauli_product"
        if pauli_free
        else "il prodotto di Pauli non è zero nell'anello libero",
    )
    rows.op_zero("Legge", "U†U = I", world.U.dagger().matmul(world.U) - eye)
    rows.op_zero("Legge", "UU† = I", world.U.matmul(world.U.dagger()) - eye)
    rows.poly_zero("Legge", "det U = 1", determinant(world.U) - one)

    psi = world.generic()
    phi = world.evolve(psi)
    rows.poly_zero(
        "Legge",
        "‖Uψ‖² = ‖ψ‖² per ogni ampiezza",
        norm_squared(phi) - norm_squared(psi),
    )

    commute = world.U.matmul(world.H) - world.H.matmul(world.U)
    commute_free = _free_zero(commute)
    commute_cert = _first_certificate(commute)
    rows.add(
        "Legge",
        "UH = HU nell'anello libero",
        commute_free and commute_cert is None,
        "Universe.Symmetry.evolution_commutes_hamiltonian"
        if commute_free and commute_cert is None
        else (commute_cert or "l'origine libera non è zero"),
    )
    rows.poly_zero(
        "Legge",
        "⟨Uψ|H|Uψ⟩ = ⟨ψ|H|ψ⟩",
        expectation(phi, world.H) - expectation(psi, world.H),
        "stato generico\nUniverse.Symmetry.energy_conserved",
    )


def symmetry(rows: Checks, world: QubitUniverse) -> None:
    change = change_of_basis(world)
    rows.add(
        "Simmetria",
        "V(Uψ) = (V U V†)(Vψ) nell'anello libero",
        change.evolution,
        "V†V = I e VV† = I, V = U(3/5, 4/5, e_x)\n"
        "Universe.Symmetry.conj_evolution, Universe.Symmetry.conj_inverse"
        if change.evolution
        else "il cambio di base non coincide",
    )
    rows.add(
        "Simmetria",
        "i pesi di Born di Vψ nella base V|k⟩ sono quelli di ψ",
        change.born,
        "anello libero, stato generico\nUniverse.Symmetry.conj_born"
        if change.born
        else "i pesi non coincidono",
    )
    conj_drawn = change.image == (
        g(Fraction(-7, 25)),
        g(0, Fraction(-24, 25)),
    ) and change.weights == (g(1), g(0))
    rows.add(
        "Simmetria",
        "nel punto, V(U|0⟩) = −7/25 |0⟩ − 24/25 i |1⟩, pesi 1 e 0",
        conj_drawn and change.evolution,
        "c = 3/5, s = 4/5, n = e_x, ψ = |0⟩\n"
        "Universe.Symmetry.point_conj_evolution, Universe.Symmetry.point_conj_born"
        if conj_drawn and change.evolution
        else f"stato {_format_gauss(change.image[0])}, "
        f"{_format_gauss(change.image[1])}; "
        f"pesi {_format_gauss(change.weights[0])}, {_format_gauss(change.weights[1])}",
    )

    symbolic = _symbolic_conjugation(world)
    rows.add(
        "Simmetria",
        "V(Uψ) − (V U V†)(Vψ) sta in (gC, gN), con V = U",
        symbolic.evolution,
        "resto zero sulle ampiezze, stato generico\n"
        "Universe.Symmetry.conj_evolution_rel, Universe.Symmetry.conj_evolution_law"
        if symbolic.evolution
        else "il trasporto simbolico non sta in (gC, gN)",
    )
    rows.add(
        "Simmetria",
        "i pesi di Born di Vψ nella base V|k⟩ e quelli di ψ stanno in (gC, gN)",
        symbolic.born,
        "V = U, stato generico\n"
        "Universe.Symmetry.conj_born_rel, Universe.Symmetry.conj_born_law"
        if symbolic.born
        else "i pesi simbolici non stanno in (gC, gN)",
    )

    time_law = _time_composition()
    rows.add(
        "Simmetria",
        "U(c₁, s₁) U(c₂, s₂) − U(c, s) sta nell'ideale di gN",
        time_law.group,
        "solo nx² = 1 − ny² − nz²; senza quadrati il resto non è zero\n"
        "Universe.Symmetry.evolution_compose"
        if time_law.group
        else "la legge di gruppo non sta in (gN)",
    )
    axes_gap = _axes_composition(Ring((*_LAW, "mx", "my", "mz")))
    axes_free = _free_zero(axes_gap) and _first_certificate(axes_gap) is None
    rows.add(
        "Simmetria",
        "U(c₁, s₁, n) U(c₂, s₂, m) = a I − i (b·σ) nell'anello libero",
        axes_free,
        "anello (c1, s1, c2, s2, nx, ny, nz, mx, my, mz), senza regole\n"
        "Universe.Symmetry.evolution_compose_axes"
        if axes_free
        else "il prodotto su due assi non è zero nell'anello libero",
    )
    axes_norm = _axes_norm()
    rows.add(
        "Simmetria",
        "a² + |b|² − 1 sta in (gC, gN, gC2, gM)",
        axes_norm,
        "senza gM il resto non è zero; gM fuori da reduce, come gA e gC2\n"
        "Universe.Symmetry.axes_norm_free, Universe.Symmetry.compose_axes_norm"
        if axes_norm
        else "la norma del prodotto non sta in (gC, gN, gC2, gM)",
    )
    axes_drawn = axes_point()
    forward_image = (
        g(Fraction(9, 25), Fraction(-12, 25)),
        g(Fraction(-16, 25), Fraction(-12, 25)),
    )
    backward_image = (
        g(Fraction(9, 25), Fraction(-12, 25)),
        g(Fraction(16, 25), Fraction(-12, 25)),
    )
    axes_weights = (g(Fraction(9, 25)), g(Fraction(16, 25)))
    point_axes_ok = (
        axes_drawn.amplitude == g(Fraction(9, 25))
        and axes_drawn.vector
        == (
            g(Fraction(12, 25)),
            g(Fraction(-16, 25)),
            g(Fraction(12, 25)),
        )
        and axes_drawn.forward == forward_image
    )
    rows.add(
        "Simmetria",
        "nel punto, a = 9/25, b = (12/25, −16/25, 12/25) e "
        "UₙUₘ|0⟩ = (9/25 − 12/25 i)|0⟩ + (−16/25 − 12/25 i)|1⟩",
        point_axes_ok,
        "c₁ = c₂ = 3/5, s₁ = s₂ = 4/5, n = e_x, m = e_z; "
        "evalAt3 legge anche mx my mz\n"
        "Universe.Symmetry.point_axes"
        if point_axes_ok
        else "a {}, b {}; stato {}, {}".format(
            _format_gauss(axes_drawn.amplitude),
            ", ".join(_format_gauss(part) for part in axes_drawn.vector),
            _format_gauss(axes_drawn.forward[0]),
            _format_gauss(axes_drawn.forward[1]),
        ),
    )
    orders_ok = (
        axes_drawn.backward == backward_image
        and axes_drawn.forward[1] != axes_drawn.backward[1]
        and axes_drawn.forward_weights == axes_weights
        and axes_drawn.backward_weights == axes_weights
    )
    rows.add(
        "Simmetria",
        "UₙUₘ|0⟩ e UₘUₙ|0⟩ differiscono su |1⟩, con pesi 9/25 e 16/25",
        orders_ok,
        "lo stesso punto: |1⟩ vale −16/25 − 12/25 i e 16/25 − 12/25 i\n"
        "Universe.Symmetry.rotations_noncommute"
        if orders_ok
        else "ordini {}, {} e {}, {}; pesi {}, {} e {}, {}".format(
            *map(
                _format_gauss,
                axes_drawn.forward
                + axes_drawn.backward
                + axes_drawn.forward_weights
                + axes_drawn.backward_weights,
            )
        ),
    )
    rows.add(
        "Simmetria",
        "se le due coppie stanno sul cerchio, ci sta (c, s)",
        time_law.circle,
        "gC2 fuori da reduce, come gA: regola extra c2² = 1 − s2²\n"
        "Universe.Symmetry.compose_circle"
        if time_law.circle
        else "il composto non sta in (gC, gC2)",
    )
    point_ok = time_law.angle == (
        g(Fraction(-7, 25)),
        g(Fraction(24, 25)),
    ) and time_law.image == (
        g(Fraction(-7, 25)),
        g(0, Fraction(-24, 25)),
    )
    rows.add(
        "Simmetria",
        "nel punto, U|0⟩ = −7/25 |0⟩ − 24/25 i |1⟩ con c = −7/25, s = 24/25",
        point_ok,
        "c₁ = c₂ = 3/5, s₁ = s₂ = 4/5, n = e_x; evalAt2 legge anche c2 e s2\n"
        "Universe.Symmetry.evolution_compose, Universe.Symmetry.compose_circle, "
        "Universe.Symmetry.point_compose"
        if point_ok
        else "angolo {}, {}; stato {}, {}".format(
            *map(_format_gauss, time_law.angle + time_law.image)
        ),
    )
