from __future__ import annotations

from fractions import Fraction

from universe.certificate.composition import (
    _fanout_agree,
    _fanout_decoherence,
    _fanout_ghz,
    _marginal_on_other_qubits,
    _reduced_diagonal,
    _reduced_on_product,
)
from universe.certificate.model import Checks
from universe.certificate.operators import _first_certificate, _power
from universe.certificate.samples import (
    bell_point,
    cnot_sample,
    friend_point,
    luders_point,
    partial_points,
)
from universe.epistemology import (
    born,
    computational_projector,
    expectation,
    marginal,
    norm_squared,
)
from universe.interaction import (
    closed_generator,
    coherence_factor,
    condition,
    controlled,
    generator,
    partial_reduced,
    projector_one,
    reread,
)
from universe.observer import (
    cnot,
    cnot01,
    cnot02,
    cnot12,
    determinant_2x2,
    no_signalling_gap,
    no_signalling_three,
    reduced,
)
from universe.ontology import Operator, State, tensor_state
from universe.ring import Ring, g
from universe.worlds.qubit import QubitUniverse


def observation(rows: Checks, world: QubitUniverse) -> None:
    scalars = world.scalars
    ring = world.scalars.ring
    one = world.scalars.one
    psi = world.generic()
    phi = world.evolve(psi)
    # --- Osservazione ---
    ground = world.evolve(world.ground())
    p0, p1 = world.observe(ground)
    rows.poly_zero(
        "Osservazione",
        "P(0) + P(1) = 1 sullo stato fondamentale evoluto",
        p0 + p1 - one,
    )

    sphere = one - (scalars.ai**2 + scalars.br**2 + scalars.bi**2)
    defect = norm_squared(phi) - one
    reason = defect.certify_extra("ar", sphere)
    bare = defect.certification()
    if reason is None and bare is not None:
        rows.add(
            "Osservazione",
            "sulla sfera unitaria, P(0) + P(1) = 1",
            True,
            "gA = ar² + ai² + br² + bi² − 1; senza gA il resto non è zero",
        )
    else:
        rows.add(
            "Osservazione",
            "sulla sfera unitaria, P(0) + P(1) = 1",
            False,
            reason or "la sfera non era necessaria",
        )

    q0, q1 = world.observe(phi)
    real = q0.imag_is_zero() and q1.imag_is_zero()
    rows.add(
        "Osservazione",
        "P(0) e P(1) sono reali",
        real,
        "" if real else "parte immaginaria residua",
    )

    squares_ok = True
    squares_rest = ""
    for amplitude in phi.amplitudes:
        re, im = amplitude.real_imag()
        defect = amplitude.modulus_squared() - (re**2 + im**2)
        if not defect.is_zero():
            squares_ok = False
            squares_rest = f"resto = {defect}"
            break
    rows.add(
        "Osservazione",
        "|z|² è la somma dei quadrati delle parti reale e immaginaria",
        squares_ok,
        squares_rest,
    )

    projector = computational_projector(ring, 0)
    alpha_mod = psi.amplitudes[0].modulus_squared()
    rows.poly_zero(
        "Osservazione",
        "⟨ψ|Π₀|ψ⟩ = |α|²",
        expectation(psi, projector) - alpha_mod,
    )

    along_x = {"nx": g(1), "ny": g(0), "nz": g(0)}
    along_z = {"nx": g(0), "ny": g(0), "nz": g(1)}
    p0x, p1x = p0.substitute(along_x), p1.substitute(along_x)
    p0z, p1z = p0.substitute(along_z), p1.substitute(along_z)
    x_ok = p0x == (one - scalars.s**2) and p1x == (scalars.s**2)
    z_ok = p0z.is_one() and p1z.is_zero()
    rows.add(
        "Osservazione",
        "asse x: P(0) = 1 − s², P(1) = s²",
        x_ok,
        "" if x_ok else f"P(0) = {p0x}, P(1) = {p1x}",
    )
    rows.add(
        "Osservazione",
        "asse z: |0⟩ è autostato, P(0) = 1",
        z_ok,
        "" if z_ok else f"P(0) = {p0z}, P(1) = {p1z}",
    )


def observer(rows: Checks, world: QubitUniverse) -> None:
    phi = world.evolve(world.generic())
    ground = world.evolve(world.ground())
    # --- Osservatore: CNOT e il primo stato entangled ---
    gate_ring = Ring(())
    gate = cnot(gate_ring)
    cnot_square = gate.matmul(gate)
    eye4 = Operator.eye(gate_ring, 4)
    rows.add(
        "Osservatore",
        "CNOT² = I",
        cnot_square.rows == eye4.rows,
        "Universe.Observer.cnot_involutive",
    )

    quad_ring = Ring(("a0r", "a0i", "a1r", "a1i", "a2r", "a2i", "a3r", "a3i"))
    generic_quad = State(
        tuple(quad_ring.complex_var(f"a{index}") for index in range(4))
    )
    quad_gate = cnot(quad_ring)
    norm_ok = norm_squared(quad_gate.apply(generic_quad)) == norm_squared(generic_quad)
    rows.add(
        "Osservatore",
        "‖CNOT v‖² = ‖v‖² su uno stato generico",
        norm_ok,
        "anello (a0r, a0i, a1r, a1i, a2r, a2i, a3r, a3i)\nUniverse.Observer.cnot_norm",
    )

    factor_ring = Ring(("p0r", "p0i", "p1r", "p1i", "q0r", "q0i", "q1r", "q1i"))
    factor_i = factor_ring.constant(g(0, 1))

    def factor_amp(prefix: str, index: int):
        return (
            factor_ring.var(f"{prefix}{index}r")
            + factor_ring.var(f"{prefix}{index}i") * factor_i
        )

    psi_factor = State((factor_amp("p", 0), factor_amp("p", 1)))
    phi_factor = State((factor_amp("q", 0), factor_amp("q", 1)))
    product_det_ok = determinant_2x2(tensor_state(psi_factor, phi_factor)).is_zero()
    rows.add(
        "Osservatore",
        "|ψ⟩ ⊗ |φ⟩ ha determinante zero",
        product_det_ok,
        "Universe.Observer.product_det, Universe.Observer.entangled_det",
    )

    bell = bell_point(world)
    det_point = bell.determinant
    point_ok = det_point == g(0, Fraction(-12, 25))
    rows.add(
        "Osservatore",
        "nel punto razionale, det CNOT(Φ|0⟩ ⊗ |0⟩) = −12/25 i",
        point_ok,
        "non è un prodotto\n"
        "Universe.Observer.point_entangled, Universe.Observer.point_not_product"
        if point_ok
        else f"det = {det_point}",
    )

    coh_ring = Ring(("p0r", "p0i", "p1r", "p1i"))
    coh_i = coh_ring.constant(g(0, 1))
    alpha = coh_ring.var("p0r") + coh_ring.var("p0i") * coh_i
    beta = coh_ring.var("p1r") + coh_ring.var("p1i") * coh_i
    psi_coh = State((alpha, beta))
    ket = State((coh_ring.one(), coh_ring.zero()))
    product = tensor_state(psi_coh, ket)
    before = reduced(product, 0, 2, 2)
    after = reduced(cnot(coh_ring).apply(product), 0, 2, 2)
    weights = born(psi_coh)
    decoherence_ok = (
        before.rows[0][1] == alpha * beta.conj()
        and after.rows[0][1].is_zero()
        and after.rows[1][0].is_zero()
        and after.rows[0][0] == weights[0]
        and after.rows[1][1] == weights[1]
    )
    rows.add(
        "Osservatore",
        "dopo CNOT il sistema ridotto è diagonale, con i pesi di Born",
        decoherence_ok,
        "prima, l'antidiagonale è α β̄\n"
        "Universe.Observer.decoherence, Universe.Observer.coherence_before",
    )

    def _pointer(state: State) -> bool:
        idle = State((state.ring.one(), state.ring.zero()))
        apparatus = reduced(cnot(state.ring).apply(tensor_state(state, idle)), 1, 2, 2)
        diagonal = born(state)
        return (
            apparatus.rows[0][1].is_zero()
            and apparatus.rows[1][0].is_zero()
            and apparatus.rows[0][0] == diagonal[0]
            and apparatus.rows[1][1] == diagonal[1]
        )

    pointer_ok = _pointer(ground) and _pointer(phi)
    rows.add(
        "Osservatore",
        "l'apparato legge P(Φ|ψ⟩) su |0⟩ e sullo stato generico",
        pointer_ok,
        "Obs è la diagonale\nUniverse.Observer.pointer_born",
    )

    purity_value = bell.purity
    purity_ok = purity_value == g(Fraction(337, 625))
    rows.add(
        "Osservatore",
        "nel punto, la purezza del sistema ridotto è 337/625",
        purity_ok,
        "337/625 < 1, stato ridotto misto\nUniverse.Observer.point_purity"
        if purity_ok
        else f"purezza = {purity_value}",
    )

    agree_ring = Ring(("p0r", "p0i", "p1r", "p1i"))
    agree_i = agree_ring.constant(g(0, 1))
    agree_alpha = agree_ring.var("p0r") + agree_ring.var("p0i") * agree_i
    agree_beta = agree_ring.var("p1r") + agree_ring.var("p1i") * agree_i
    agree_psi = State((agree_alpha, agree_beta))
    agree_ket = State((agree_ring.one(), agree_ring.zero()))
    agree_zero = agree_ring.zero()
    prepared_left = tensor_state(tensor_state(agree_psi, agree_ket), agree_ket)
    prepared_right = tensor_state(agree_psi, tensor_state(agree_ket, agree_ket))
    first_observer = cnot01(agree_ring)
    second_observer = cnot02(agree_ring)
    ghz = second_observer.apply(first_observer.apply(prepared_left))
    expected_ghz = (
        agree_alpha,
        agree_zero,
        agree_zero,
        agree_zero,
        agree_zero,
        agree_zero,
        agree_zero,
        agree_beta,
    )
    ghz_weights = born(ghz)
    agree_ok = (
        ghz.amplitudes == expected_ghz
        and first_observer.apply(second_observer.apply(prepared_left)).amplitudes
        == expected_ghz
        and second_observer.apply(first_observer.apply(prepared_right)).amplitudes
        == expected_ghz
        and first_observer.apply(second_observer.apply(prepared_right)).amplitudes
        == expected_ghz
        and ghz_weights[0] == agree_alpha.modulus_squared()
        and ghz_weights[7] == agree_beta.modulus_squared()
        and all(weight.is_zero() for weight in ghz_weights[1:7])
    )
    rows.add(
        "Osservatore",
        "due osservatori non sono mai in disaccordo",
        agree_ok,
        "α|000⟩ + β|111⟩, celle 1–6 nulle\n"
        "Universe.Observer.two_pointers, Universe.Observer.observers_agree,\n"
        "Universe.Observer.order_irrelevant, Universe.Observer.two_pointers_right,\n"
        "Universe.Observer.observers_agree_right, "
        "Universe.Observer.order_irrelevant_right"
        if agree_ok
        else "le due porte non coincidono",
    )

    wigner = cnot12(agree_ring)
    chain = wigner.apply(first_observer.apply(prepared_left))
    chain_state_ok = (
        chain.amplitudes == expected_ghz
        and chain.amplitudes == ghz.amplitudes
        and wigner.matmul(wigner).rows == Operator.eye(agree_ring, 8).rows
    )
    rows.add(
        "Osservatore",
        "Wigner, leggendo l'amico, legge il sistema",
        chain_state_ok,
        "α|000⟩ + β|111⟩, come cnot02 ∘ cnot01\n"
        "Universe.Observer.chain_pointers, Universe.Observer.chain_is_fanout,\n"
        "Universe.Observer.cnot12_involutive"
        if chain_state_ok
        else "la catena non è il fan-out",
    )
    chain_weights = born(chain)
    chain_agree_ok = (
        chain_weights[0] == agree_alpha.modulus_squared()
        and chain_weights[7] == agree_beta.modulus_squared()
        and all(weight.is_zero() for weight in chain_weights[1:7])
    )
    rows.add(
        "Osservatore",
        "Wigner e l'amico non sono mai in disaccordo",
        chain_agree_ok,
        "celle 1–6 con peso zero\nUniverse.Observer.chain_agree"
        if chain_agree_ok
        else "i puntatori discordano",
    )

    restored = first_observer.apply(first_observer.apply(prepared_left))
    prepared_system = reduced(prepared_left, 0, 2, 4)
    restored_system = reduced(restored, 0, 2, 4)
    born_alpha = agree_alpha.modulus_squared()
    born_beta = agree_beta.modulus_squared()
    restored_coherence = agree_alpha * agree_beta.conj()
    undone_ok = (
        restored.amplitudes == prepared_left.amplitudes
        and prepared_system.rows[0][0] == born_alpha
        and prepared_system.rows[1][1] == born_beta
        and prepared_system.rows[0][1] == restored_coherence
        and prepared_system.rows[1][0] == agree_beta * agree_alpha.conj()
        and restored_system.rows[0][1] == restored_coherence
    )
    rows.add(
        "Osservatore",
        "disfare l'amico restituisce la coerenza α β̄",
        undone_ok,
        "cnot01 due volte, su |ψ⟩ ⊗ |0⟩ ⊗ |0⟩\n"
        "Universe.Observer.friend_undone, Universe.Observer.reduceSystem_product"
        if undone_ok
        else "la coerenza non torna",
    )

    copied_undone = first_observer.apply(chain)
    irreversible = reduced(copied_undone, 0, 2, 4)
    irreversible_ok = (
        copied_undone.amplitudes
        == (
            agree_alpha,
            agree_zero,
            agree_zero,
            agree_zero,
            agree_zero,
            agree_beta,
            agree_zero,
            agree_zero,
        )
        and irreversible.rows[0][1].is_zero()
        and irreversible.rows[1][0].is_zero()
        and irreversible.rows[0][0] == born_alpha
        and irreversible.rows[1][1] == born_beta
    )
    rows.add(
        "Osservatore",
        "dopo la copia, disfare l'amico lascia il sistema diagonale",
        irreversible_ok,
        "α|000⟩ + β|101⟩, antidiagonale zero\nUniverse.Observer.copy_irreversible"
        if irreversible_ok
        else "la copia non blocca il disfacimento",
    )

    wigner_record = reduced(copied_undone, 1, 4, 2)
    record_ok = (
        wigner_record.rows[0][0] == born_alpha and wigner_record.rows[1][1] == born_beta
    )
    rows.add(
        "Osservatore",
        "Wigner conserva il peso di Born",
        record_ok,
        "marginale del bit basso\nUniverse.Observer.wigner_keeps_record"
        if record_ok
        else "Wigner non legge più il sistema",
    )

    friend = friend_point(world)
    undone_coherence = friend.undone_coherence
    undone_purity = friend.undone_purity
    copied_coherence = friend.copied_coherence
    copied_other = friend.copied_other
    copied_purity = friend.copied_purity
    weight0 = friend.weight0
    weight1 = friend.weight1
    coherence_ok = undone_coherence == g(0, Fraction(12, 25))
    purity_ok = undone_purity == g(1)
    undone_point_ok = coherence_ok and purity_ok
    rows.add(
        "Osservatore",
        "nel punto, disfare l'amico dà coerenza 12/25 i e purezza 1",
        undone_point_ok,
        "ψ = Φ|0⟩, c = 3/5, s = 4/5, n = e_x\nUniverse.Observer.point_undone"
        if undone_point_ok
        else f"coerenza {undone_coherence}, purezza {undone_purity}",
    )
    copied_point_ok = (
        copied_coherence == g(0)
        and copied_other == g(0)
        and copied_purity == g(Fraction(337, 625))
        and weight0 == g(Fraction(9, 25))
        and weight1 == g(Fraction(16, 25))
    )
    rows.add(
        "Osservatore",
        "nel punto, dopo la copia: coerenza 0, purezza 337/625, pesi 9/25 e 16/25",
        copied_point_ok,
        "Wigner legge ancora il sistema\nUniverse.Observer.point_copied"
        if copied_point_ok
        else (
            f"coerenza {copied_coherence}, purezza {copied_purity}, "
            f"pesi {weight0}, {weight1}"
        ),
    )

    gap0, gap1 = no_signalling_gap()
    gap0_reason = gap0.certification()
    gap1_reason = gap1.certification()
    signal_ok = gap0_reason is None and gap1_reason is None
    rows.add(
        "Osservatore",
        "un unitario locale sull'apparato non cambia i pesi del sistema",
        signal_ok,
        "stato generico, anello (c, s, nx, ny, nz, a0r, …, a3i)\n"
        "Universe.Observer.no_signalling_gen_0, Universe.Observer.no_signalling_gen_1"
        if signal_ok
        else (gap0_reason or gap1_reason or ""),
    )

    w0, w1, f0, f1 = no_signalling_three()
    w0_reason, w1_reason = w0.certification(), w1.certification()
    f0_reason, f1_reason = f0.certification(), f1.certification()
    three = "stato generico di tre qubit, anello (c, s, nx, ny, nz, a0r, …, a7i)\n"
    wigner_ok = w0_reason is None and w1_reason is None
    rows.add(
        "Osservatore",
        "un unitario sul qubit di Wigner non cambia i pesi del sistema",
        wigner_ok,
        three + "Universe.Observer.no_signalling_wigner"
        if wigner_ok
        else (w0_reason or w1_reason or ""),
    )
    friend_ok = f0_reason is None and f1_reason is None
    rows.add(
        "Osservatore",
        "un unitario sul qubit dell'amico non cambia i pesi del sistema",
        friend_ok,
        three + "Universe.Observer.no_signalling_friend"
        if friend_ok
        else (f0_reason or f1_reason or ""),
    )

    qubits_signal = _marginal_on_other_qubits(4)
    rows.add(
        "Osservatore",
        "un unitario su un altro qubit non cambia il marginale, n ≤ 4",
        qubits_signal is None,
        "stato generico, n = 2, 3, 4; Lean per ogni n\nUniverse.Qubits.no_signalling_at"
        if qubits_signal is None
        else qubits_signal,
    )

    diagonal = _reduced_diagonal(4)
    rows.add(
        "Osservatore",
        "la diagonale dello stato ridotto è il marginale, n ≤ 4",
        diagonal is None,
        "stato generico, n ≤ 4; Lean per ogni n\nUniverse.Qubits.reduceAt_diag"
        if diagonal is None
        else diagonal,
    )
    on_product = _reduced_on_product(4)
    rows.add(
        "Osservatore",
        "su un prodotto lo stato ridotto è ‖resto‖² |ψ⟩⟨ψ|, n ≤ 4",
        on_product is None,
        "ψ e resto generici, n ≤ 4; Lean per ogni n\nUniverse.Qubits.reduceAt_product"
        if on_product is None
        else on_product,
    )

    copied = _fanout_ghz(5)
    rows.add(
        "Osservatore",
        "il fan-out su |ψ⟩ ⊗ |0…0⟩ è α|0…0⟩ + β|1…1⟩, n ≤ 5",
        copied is None,
        "ψ generico; Lean per ogni n\nUniverse.Qubits.fanout_ghz"
        if copied is None
        else copied,
    )
    agreed = _fanout_agree(5)
    rows.add(
        "Osservatore",
        "nel fan-out ogni coppia di osservatori concorda, n ≤ 5",
        agreed is None,
        "ψ generico, ogni coppia di qubit; Lean per ogni n\n"
        "Universe.Qubits.fanout_agree"
        if agreed is None
        else agreed,
    )
    decohered = _fanout_decoherence(5)
    rows.add(
        "Osservatore",
        "dopo il fan-out il sistema è diagonale con i pesi di Born, n ≤ 5",
        decohered is None,
        "ψ generico, n ≥ 2; Lean per ogni n\nUniverse.Qubits.fanout_decoherence"
        if decohered is None
        else decohered,
    )


def interaction(rows: Checks, world: QubitUniverse) -> None:
    scalars = world.scalars
    ring = world.scalars.ring
    generated = generator(scalars)
    cube = _power(generated, 3) - generated
    generated_square = generated.matmul(generated) - projector_one(scalars)
    cube_reason = _first_certificate(cube)
    square_reason = _first_certificate(generated_square)
    powers_ok = cube_reason is None and square_reason is None
    rows.add(
        "Interazione",
        "G³ = G e G² = |1⟩⟨1| ⊗ I",
        powers_ok,
        "Universe.Interaction.generator_cube, Universe.Series.expCoeff_idem"
        if powers_ok
        else (cube_reason or square_reason or ""),
    )
    gap = closed_generator(scalars, generated) - controlled(world.U)
    gap_reason = _first_certificate(gap)
    rows.add(
        "Interazione",
        "(1 − G²) + c G² − i s G = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U",
        gap_reason is None,
        "Universe.Interaction.controlled_from_hamiltonian"
        if gap_reason is None
        else gap_reason,
    )
    law = {
        "c": g(0),
        "s": g(1),
        "nx": g(1),
        "ny": g(0),
        "nz": g(0),
    }
    minus_i = ring.constant(g(0, -1))
    alpha = scalars.ar + scalars.ai * ring.constant(g(0, 1))
    beta = scalars.br + scalars.bi * ring.constant(g(0, 1))
    idle = tensor_state(world.generic(), world.ground())
    phased = tuple(
        amplitude.substitute(law)
        for amplitude in controlled(world.U).apply(idle).amplitudes
    )
    expected = (
        alpha.substitute(law),
        ring.zero(),
        ring.zero(),
        (minus_i * beta).substitute(law),
    )
    flipped = cnot(ring).apply(idle)
    born_ok = all(
        left.modulus_squared() == right.substitute(law).modulus_squared()
        for left, right in zip(phased, flipped.amplitudes, strict=True)
    )
    drawn, phased_weights = cnot_sample(world)
    drawn_ok = drawn == (
        g(Fraction(3, 5)),
        g(0),
        g(0),
        g(Fraction(-4, 5)),
    ) and phased_weights == (
        Fraction(9, 25),
        Fraction(0),
        Fraction(0),
        Fraction(16, 25),
    )
    point_ok = phased == expected and born_ok and drawn_ok
    rows.add(
        "Interazione",
        "nel punto c = 0, s = 1, n = e_x: α|00⟩ − i β|11⟩",
        point_ok,
        "α = 3/5, β = −4/5 i → 3/5|00⟩ − 4/5|11⟩, pesi 9/25 e 16/25\n"
        "Universe.Interaction.cnot_point, Universe.Interaction.cnot_point_born"
        if point_ok
        else f"stato {phased}; pesi {phased_weights}",
    )

    system = world.generic()
    reduced_system = partial_reduced(world.U, system)
    bracket = world.U.rows[0][0]
    bracket_form = scalars.c + ring.constant(g(0, -1)) * scalars.s * scalars.nz
    alpha, beta = system.amplitudes
    factor_ok = (
        reduced_system.rows[0][1] == coherence_factor(world.U, system)
        and reduced_system.rows[1][0] == beta * alpha.conj() * bracket
        and bracket == bracket_form
    )
    rows.add(
        "Interazione",
        "la coerenza parziale è α β̄ · conj(⟨0|U|0⟩)",
        factor_ok,
        "⟨0|U|0⟩ = c − i s nz, anello libero\nUniverse.Interaction.partial_coherence"
        if factor_ok
        else f"⟨0|U|0⟩ = {bracket}",
    )
    born_weights = born(system)
    gap_zero = (reduced_system.rows[0][0] - born_weights[0]).certification()
    gap_one = (reduced_system.rows[1][1] - born_weights[1]).certification()
    diagonal_ok = gap_zero is None and gap_one is None
    rows.add(
        "Interazione",
        "la diagonale parziale è il peso di Born",
        diagonal_ok,
        "modulo (gC, gN), norma di colonna di U\nUniverse.Interaction.partial_diagonal"
        if diagonal_ok
        else (gap_zero or gap_one or ""),
    )
    partial_idle, partial_mid, partial_flip = partial_points(world)
    expected_points = (
        (Fraction(1), Fraction(0), g(0, Fraction(12, 25)), g(1)),
        (
            Fraction(3, 5),
            Fraction(4, 5),
            g(0, Fraction(36, 125)),
            g(Fraction(11017, 15625)),
        ),
        (Fraction(0), Fraction(1), g(0), g(Fraction(337, 625))),
    )
    point_rows: list[str] = []
    points_hold = True
    for (coupling_c, coupling_s, coherence, pure), reading in zip(
        expected_points, (partial_idle, partial_mid, partial_flip), strict=True
    ):
        points_hold = (
            points_hold and reading.coherence == coherence and reading.purity == pure
        )
        point_rows.append(
            f"({coupling_c}, {coupling_s}): "
            f"{reading.coherence}, purezza {reading.purity}"
        )
    rows.add(
        "Interazione",
        "tre punti della misura parziale, lungo e_x",
        points_hold,
        "α = 3/5, β = −4/5 i\n"
        "(1, 0): 12/25 i, purezza 1\n"
        "(3/5, 4/5): 36/125 i, purezza 11017/15625\n"
        "(0, 1): 0, purezza 337/625\n"
        "Universe.Interaction.point_partial_idle, "
        "Universe.Interaction.point_partial_mid,\n"
        "Universe.Interaction.point_partial_flip"
        if points_hold
        else "\n".join(point_rows),
    )

    system = world.generic()
    zero = system.ring.zero()
    alpha, beta = system.amplitudes
    coupled = cnot(system.ring).apply(tensor_state(system, world.ground()))
    read0 = condition(coupled, 0)
    read1 = condition(coupled, 1)
    born_weights = born(system)
    luders_ok = (
        read0.amplitudes == (alpha, zero)
        and read1.amplitudes == (zero, beta)
        and norm_squared(read0) == born_weights[0]
        and norm_squared(read1) == born_weights[1]
    )
    rows.add(
        "Interazione",
        "dopo CNOT, la lettura 0 è (α, 0) e la lettura 1 è (0, β)",
        luders_ok,
        "le norme sono i pesi di Born, anello libero\n"
        "Universe.Composition.condition, Universe.Interaction.luders"
        if luders_ok
        else f"0 = {read0.amplitudes}; 1 = {read1.amplitudes}",
    )
    second0 = marginal(reread(system, 0), 1, 2, 2)
    second1 = marginal(reread(system, 1), 1, 2, 2)
    repeat_ok = (
        second0[0] == norm_squared(read0)
        and second0[1] == zero
        and second1[1] == norm_squared(read1)
        and second1[0] == zero
    )
    rows.add(
        "Interazione",
        "una seconda lettura ripete l'esito e azzera l'altro",
        repeat_ok,
        "il peso è la norma dello stato condizionato\nUniverse.Interaction.repeatable"
        if repeat_ok
        else f"0 → {second0}; 1 → {second1}",
    )
    luders = luders_point(world)
    got0 = luders.read0
    got1 = luders.read1
    norm0 = luders.norm0
    norm1 = luders.norm1
    point_luders_ok = (
        got0 == (g(Fraction(3, 5)), g(0))
        and got1 == (g(0), g(0, Fraction(-4, 5)))
        and norm0 == g(Fraction(9, 25))
        and norm1 == g(Fraction(16, 25))
    )
    rows.add(
        "Interazione",
        "nel punto, lo stato condizionato è 3/5|0⟩ e −4/5 i|1⟩",
        point_luders_ok,
        "norme 9/25 e 16/25\nUniverse.Interaction.point_luders"
        if point_luders_ok
        else f"0 = {got0}, norma {norm0}; 1 = {got1}, norma {norm1}",
    )
    again0 = luders.again0
    again1 = luders.again1
    point_repeat_ok = (
        again0[0] == g(Fraction(9, 25))
        and again0[1] == g(0)
        and again1[0] == g(0)
        and again1[1] == g(Fraction(16, 25))
    )
    rows.add(
        "Interazione",
        "nel punto, la seconda lettura ripete 9/25 e 16/25",
        point_repeat_ok,
        "l'altro esito pesa 0\nUniverse.Interaction.point_repeatable"
        if point_repeat_ok
        else f"0 → ({again0[0]}, {again0[1]}); 1 → ({again1[0]}, {again1[1]})",
    )
