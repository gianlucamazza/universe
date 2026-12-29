from __future__ import annotations

from universe.certificate.model import Checks
from universe.certificate.samples import _same_state
from universe.dynamics import evolution, hamiltonian
from universe.epistemology import born, marginal, norm_squared
from universe.ontology import Operator, State, tensor_index, tensor_state
from universe.qubits import (
    embed_qubit,
    fanout,
    generic_state,
    marginal_at,
    on_qubit,
    reduce_at,
)
from universe.ring import Ring
from universe.worlds.qubit import QubitUniverse


def _gate_names() -> tuple[str, ...]:
    """Otto reali per ciascuna di due matrici `2×2`."""
    return tuple(
        f"{prefix}{row}{col}{part}"
        for prefix in ("u", "v")
        for row in range(2)
        for col in range(2)
        for part in ("r", "i")
    )


def _matrix(ring: Ring, prefix: str) -> Operator:
    """Matrice `2×2` con entrate `prefix{r}{c}r + i prefix{r}{c}i`."""
    return Operator.from_rows(
        [
            [ring.complex_var(f"{prefix}{row}{col}") for col in range(2)]
            for row in range(2)
        ]
    )


def _gates_commute(max_n: int) -> str | None:
    """Due matrici su qubit diversi, nei due ordini, danno lo stesso stato."""
    for n in range(2, max_n + 1):
        law, state = generic_state(n, _gate_names())
        left, right = _matrix(law.ring, "u"), _matrix(law.ring, "v")
        for source in range(n):
            for target in range(n):
                if source == target:
                    continue
                forward = on_qubit(left, source, n).apply(
                    on_qubit(right, target, n).apply(state)
                )
                backward = on_qubit(right, target, n).apply(
                    on_qubit(left, source, n).apply(state)
                )
                if forward.amplitudes != backward.amplitudes:
                    return f"n = {n}, a = {source}, b = {target}"
    return None


def _reduced_diagonal(max_n: int) -> str | None:
    """La diagonale di `reduce_at` è `marginal_at`."""
    for n in range(1, max_n + 1):
        _, state = generic_state(n)
        for qubit in range(n):
            rho = reduce_at(state, qubit)
            p0, p1 = marginal_at(state, qubit)
            if rho.rows[0][0] != p0 or rho.rows[1][1] != p1:
                return f"n = {n}, qubit {qubit}"
    return None


def _reduced_on_product(max_n: int) -> str | None:
    """`reduce_at` di `|ψ⟩` sul qubit `k` è `‖resto‖² |ψ⟩⟨ψ|`."""
    for n in range(1, max_n + 1):
        rest_dim = 1 << (n - 1)
        names = tuple(f"p{bit}{part}" for bit in range(2) for part in ("r", "i"))
        names += tuple(f"b{k}{part}" for k in range(rest_dim) for part in ("r", "i"))
        ring = Ring(names)
        psi = State(tuple(ring.complex_var(f"p{bit}") for bit in range(2)))
        rest = tuple(ring.complex_var(f"b{k}") for k in range(rest_dim))
        weight = norm_squared(State(rest))
        alpha, beta = psi.amplitudes
        pure = Operator.from_rows(
            [
                [alpha.modulus_squared(), alpha * beta.conj()],
                [beta * alpha.conj(), beta.modulus_squared()],
            ]
        ).scale(weight)
        for qubit in range(n):
            rho = reduce_at(embed_qubit(psi, rest, qubit), qubit)
            if rho.rows != pure.rows:
                return f"n = {n}, qubit {qubit}"
    return None


def _marginal_on_other_qubits(max_n: int) -> str | None:
    """Il marginale del qubit `a` dopo `U` sul qubit `b ≠ a`, resto zero."""
    for n in range(2, max_n + 1):
        law, state = generic_state(n)
        gate = evolution(law, hamiltonian(law))
        before = [marginal_at(state, qubit) for qubit in range(n)]
        for source in range(n):
            moved = on_qubit(gate, source, n).apply(state)
            for target in range(n):
                if target == source:
                    continue
                after = marginal_at(moved, target)
                gaps = (after[0] - before[target][0], after[1] - before[target][1])
                for component, gap in enumerate(gaps):
                    reason = gap.certification()
                    if reason is not None:
                        return (
                            f"n = {n}, a = {target}, b = {source}, "
                            f"P({component}): {reason}"
                        )
    return None


def _fanout_ghz(max_n: int) -> str | None:
    """Il fan-out è `α|0…0⟩ + β|1…1⟩`. Le altre ampiezze sono zero."""
    for n in range(1, max_n + 1):
        _, psi = generic_state(1)
        alpha, beta = psi.amplitudes
        state = fanout(psi, n)
        if state.amplitudes[0] != alpha or state.amplitudes[-1] != beta:
            return f"n = {n}: le ampiezze estreme"
        if any(not amplitude.is_zero() for amplitude in state.amplitudes[1:-1]):
            return f"n = {n}: una foglia interna"
    return None


def _fanout_agree(max_n: int) -> str | None:
    """Ogni coppia di qubit: le celle in cui differiscono hanno peso zero."""
    for n in range(2, max_n + 1):
        _, psi = generic_state(1)
        weights = born(fanout(psi, n))
        for left in range(n):
            for right in range(left + 1, n):
                for index, weight in enumerate(weights):
                    bit_left = (index >> (n - 1 - left)) & 1
                    bit_right = (index >> (n - 1 - right)) & 1
                    if bit_left != bit_right and not weight.is_zero():
                        return f"n = {n}, qubit {left} e {right}, cella {index}"
    return None


def _fanout_decoherence(max_n: int) -> str | None:
    """Per `n ≥ 2` il sistema ridotto è diagonale, con i pesi di Born di `ψ`."""
    for n in range(2, max_n + 1):
        _, psi = generic_state(1)
        weights = born(psi)
        rho = reduce_at(fanout(psi, n), 0)
        if (
            not rho.rows[0][1].is_zero()
            or not rho.rows[1][0].is_zero()
            or rho.rows[0][0] != weights[0]
            or rho.rows[1][1] != weights[1]
        ):
            return f"n = {n}"
    return None


def _norm_on_every_qubit(max_n: int) -> str | None:
    """`‖U_k v‖² − ‖v‖²` in `(gC, gN)` per ogni `n ≤ max_n` e ogni qubit `k`."""
    for n in range(1, max_n + 1):
        law, state = generic_state(n)
        gate = evolution(law, hamiltonian(law))
        before = norm_squared(state)
        for qubit in range(n):
            gap = norm_squared(on_qubit(gate, qubit, n).apply(state)) - before
            reason = gap.certification()
            if reason is not None:
                return f"n = {n}, qubit {qubit}: {reason}"
    return None


def _tensor_associativity() -> tuple[str, bool, str]:
    """Due parentesizzazioni: indici, ampiezze e (U⊗I⊗I) sul primo fattore.

    Gli indici citano `tensor_index` sull'anello `(i, j, k, nb, nc)`.
    Le ampiezze citano `Universe.Composition.tensor_assoc`. L'azione sul
    primo fattore cita `tensor_assoc_ui`. I moduli quadri citano
    `tensor_assoc_obs`.
    """
    name = "(A⊗B)⊗C e A⊗(B⊗C) sono lo stesso stato"
    ring = Ring(("i", "j", "k", "nb", "nc"))
    i, j, k, nb, nc = (ring.var(symbol) for symbol in ring.variables)
    defect = ((i * nb + j) * nc + k) - (i * (nb * nc) + (j * nc + k))
    if not defect.is_zero():
        return name, False, f"resto degli indici = {defect}"
    if not _tensor_layout():
        return name, False, "layout di tensor_state"

    factors = Ring(("u00", "u01", "u10", "u11", "a0", "a1", "b0", "b1", "c0", "c1"))

    def v(symbol: str):
        return factors.var(symbol)

    matrix = Operator.from_rows([[v("u00"), v("u01")], [v("u10"), v("u11")]])
    first = State((v("a0"), v("a1")))
    second = State((v("b0"), v("b1")))
    third = State((v("c0"), v("c1")))
    left = tensor_state(tensor_state(first, second), third)
    right = tensor_state(first, tensor_state(second, third))
    if not _same_state(left, right):
        return name, False, "ampiezze delle due parentesizzazioni"
    if born(left) != born(right):
        return name, False, "moduli quadri delle due parentesizzazioni"

    idle = Operator.eye(factors, 2)
    on_left = matrix.tensor(idle).tensor(idle).apply(left)
    on_right = matrix.tensor(idle.tensor(idle)).apply(right)
    on_blocks = matrix.tensor(Operator.eye(factors, 4)).apply(right)
    evolved = matrix.apply(first)
    factored_left = tensor_state(tensor_state(evolved, second), third)
    factored_right = tensor_state(evolved, tensor_state(second, third))
    phi_ok = (
        _same_state(on_left, factored_left)
        and _same_state(on_right, factored_right)
        and _same_state(on_blocks, factored_right)
        and _same_state(factored_left, factored_right)
        and born(on_left) == born(factored_right)
    )
    if not phi_ok:
        return name, False, "(U⊗I⊗I) sul primo fattore"
    return (
        name,
        True,
        (
            "tensor_index su (i, j, k, nb, nc)\n"
            "ampiezze e (U⊗I⊗I) su (u00, u01, u10, u11, a0, a1, b0, b1, c0, c1)\n"
            "Universe.Composition.tensor_assoc, tensor_assoc_ui, tensor_assoc_obs"
        ),
    )


def _tensor_layout() -> bool:
    ring = Ring(("e",))

    def basis(index: int, dim: int) -> State:
        return State(
            tuple(ring.one() if j == index else ring.zero() for j in range(dim))
        )

    compound = tensor_state(basis(1, 2), basis(2, 3))
    expect = tensor_index(1, 2, 3)
    return (
        compound.dim == 6
        and compound.amplitudes[expect].is_one()
        and all(
            amplitude.is_zero()
            for i, amplitude in enumerate(compound.amplitudes)
            if i != expect
        )
    )


def composition(rows: Checks, world: QubitUniverse) -> None:
    ring = world.scalars.ring
    # --- Composizione ---
    rows.add("Composizione", *_tensor_associativity())

    pair = tensor_state(world.ground(), world.ground())
    pair_ok = (
        pair.dim == 4
        and pair.amplitudes[0].is_one()
        and all(amplitude.is_zero() for amplitude in pair.amplitudes[1:])
    )
    rows.add("Composizione", "|0⟩ ⊗ |0⟩ = |00⟩", pair_ok)

    psi = world.generic()
    idle = world.ground()
    identity = Operator.eye(ring, 2)
    evolved = world.observe(world.evolve(psi))
    ground_evolved = world.observe(world.evolve(idle))
    detail = "|00⟩ è il caso α = 1, β = 0"

    local_left = world.U.tensor(identity).apply(tensor_state(psi, idle))
    left = marginal(local_left, 0, 2, 2)
    left_ground = marginal(world.U.tensor(identity).apply(pair), 0, 2, 2)
    left_ok = (
        left[0] == evolved[0]
        and left[1] == evolved[1]
        and left_ground[0] == ground_evolved[0]
        and left_ground[1] == ground_evolved[1]
    )
    rows.add(
        "Composizione",
        "(U ⊗ I)(|ψ⟩ ⊗ |0⟩) riproduce le probabilità del primo fattore",
        left_ok,
        detail if left_ok else f"P = ({left[0]}, {left[1]})",
    )

    local_right = identity.tensor(world.U).apply(tensor_state(idle, psi))
    right = marginal(local_right, 1, 2, 2)
    right_ground = marginal(identity.tensor(world.U).apply(pair), 1, 2, 2)
    right_ok = (
        right[0] == evolved[0]
        and right[1] == evolved[1]
        and right_ground[0] == ground_evolved[0]
        and right_ground[1] == ground_evolved[1]
    )
    rows.add(
        "Composizione",
        "(I ⊗ U)(|0⟩ ⊗ |ψ⟩) riproduce le probabilità del secondo fattore",
        right_ok,
        detail if right_ok else f"P = ({right[0]}, {right[1]})",
    )

    qubits_reason = _norm_on_every_qubit(4)
    rows.add(
        "Composizione",
        "U su un qubit qualsiasi di n conserva la norma, n ≤ 4",
        qubits_reason is None,
        "stato generico di n qubit; Lean per ogni n\nUniverse.Qubits.norm_applyAt"
        if qubits_reason is None
        else qubits_reason,
    )

    gates = _gates_commute(4)
    rows.add(
        "Composizione",
        "porte su qubit diversi commutano, n ≤ 4",
        gates is None,
        "matrici generiche, stato generico; Lean per ogni n\n"
        "Universe.Qubits.applyAt_comm"
        if gates is None
        else gates,
    )
