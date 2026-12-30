"""Lean theorems behind each line of the certificate.

Every line printed by `python -m universe` names at least one Lean theorem.
`tests/test_lean_map.py` checks that the keys are exactly the certificate
lines and that every name is declared in `Universe/`.
"""

LEAN: dict[str, tuple[str, ...]] = {
    "2.0: minore negativo con minori iniziali non negativi": (
        "Universe.BatchPoints.minor_point",
        "Universe.PrincipalMinors.leading_not_enough",
    ),
    "2.0: riduzione PSD respinge diag(0,−1)": (
        "Universe.BatchPoints.shrink_point",
        "Universe.PsdShrink.shrink_iff",
    ),
    "2.0: informazione di parità con cinque lettori": (
        "Universe.BatchPoints.parity_point",
        "Universe.ParityReaders.five_readers_point",
    ),
    "2.0: tre blocchi alla soglia 1/3": (
        "Universe.BatchPoints.redundancy_point",
        "Universe.RedundancySquares.irrational_count_point",
    ),
    "2.0: distanza di due miscele diagonali normalizzate": (
        "Universe.BatchPoints.mixed_point",
        "Universe.MixedCut.mixed_point",
    ),
    "2.0: massa 3/4 con quattro quadrati": (
        "Universe.BatchPoints.four_point",
        "Universe.FourSquares.rational_iff",
    ),
    "2.0: scala del certificato a 79/500": (
        "Universe.BatchPoints.scale_point",
        "Universe.CertificateCut.irrational_bracket",
    ),
    "2.0: fedeltà certificata a 5/4": (
        "Universe.BatchPoints.fidelity_point",
        "Universe.CollectiveFidelity.fidelity_points",
    ),
    "2.0: voto di maggioranza su cinque copie": (
        "Universe.BatchPoints.majority_point",
        "Universe.CollectiveCommuting.majority_points",
    ),
    "2.0: probabilità di ++ nello stato correlato": (
        "Universe.BatchPoints.overlap_point",
        "Universe.CollectiveCorrelated.entangled_overlap",
    ),
    "2.0: trasposta parziale dello stato di Bell, forma −1 sul singoletto": (
        "Universe.BatchPoints.bell_point",
        "Universe.CompletePositivity.transpose_bell",
    ),
    "2.0: inversione comune di tre registri": (
        "Universe.BatchPoints.flip_point",
        "Universe.CorrelatedRecords.flip_sharp_point",
    ),
    "2.0: norma di Frobenius al quadrato dopo halved": (
        "Universe.BatchPoints.channel_point",
        "Universe.ChannelOptimum.halved_invariants",
    ),
    "2.0: rischio direzionale a scala 1/2": (
        "Universe.BatchPoints.risk_point",
        "Universe.DirectionRisk.direction_two_point",
    ),
    "2.0: errore individuale minimo di quattro lettori pari": (
        "Universe.BatchPoints.even_point",
        "Universe.EvenReaders.even_parity_errors_iff",
    ),
    "2.0: massimo razionale del taglio spettrale": (
        "Universe.BatchPoints.spectral_point",
        "Universe.SpectralCut.spectral_maximum",
    ),
    "2.0: limite dei numeri del certificato piccolo": (
        "Universe.BatchPoints.witness_point",
        "Universe.WitnessBound.small_certificate",
    ),
    "2.0: massimo di diag(1, i, 2)": (
        "Universe.BatchPoints.diagonal_point",
        "Universe.DiagonalWords.sufficient",
    ),
    "2.0: rango uno di valore 3/4 senza porta massima": (
        "Universe.BatchPoints.rank_point",
        "Universe.RankOne.maximum_iff",
    ),
    "2.0: scarto fra ottimo locale ed effetto congiunto": (
        "Universe.BatchPoints.separation_point",
        "Universe.CollectiveSeparation.separation",
    ),
    "2.0: infedeltà armonica a 3/5": (
        "Universe.BatchPoints.harmonic_point",
        "Universe.CollectiveHarmonic.joint_harmonic_samples",
    ),
    "2.0: elemento di Choi del canale third": (
        "Universe.BatchPoints.choi_point",
        "Universe.ChoiKraus.choi_iff",
    ),
    "2.0: due canali halved, 9/16 raggiunto ma non da prodotti razionali": (
        "Universe.BatchPoints.product_point",
        "Universe.ProductOptimum.product_upper",
        "Universe.ProductOptimum.halved_pair",
    ),
    "2.0: rischio a due stadi con la regola largest": (
        "Universe.BatchPoints.gain_point",
        "Universe.TwoStageGain.two_stage_risk",
    ),
    "2.0: visibilità entangled ottima 576/625": (
        "Universe.ResearchPoints.visibility_point",
    ),
    "2.0: copie e parità, errori dei lettori": (
        "Universe.ResearchPoints.readers_point",
    ),
    "2.0: le fasi +i e −i sono distinguibili con XX e XY": (
        "Universe.ResearchPoints.phase_point",
    ),
    "2.0: errore esatto di una quadratura e limite sui campioni": (
        "Universe.ResearchPoints.sample_point",
    ),
    "2.0: due lettori a errore 9/25, limite congiunto minimo 63/625 mai raggiunto": (
        "Universe.ResearchPoints.joint_point",
    ),
    "2.0: quattro calibrazioni fissano la risposta su un effetto non diagonale": (
        "Universe.ResearchPoints.effects_point",
    ),
    "2.0: ottimo con due parole accessibili, massimo 576/625 raggiunto": (
        "Universe.ResearchPoints.optimum_point",
    ),
    "2.0: matrice ostruita, estremo 3/4 mai raggiunto e porta a 121/162": (
        "Universe.ResearchPoints.obstructed_point",
    ),
    "2.0: tre lettori a errore 9/25, limite congiunto zero e informazione uno": (
        "Universe.ResearchPoints.triple_point",
    ),
    "2.0: decodificatore a errore 1/5, il tetto 4e(1−e) = 16/25 è raggiunto": (
        "Universe.ResearchPoints.decoder_point",
    ),
    "2.0: due lettori diseguali, il taglio minimo è 16/81 misto e 16/125 speculare": (
        "Universe.ResearchPoints.two_unequal_point",
    ),
    "2.0: tre lettori diseguali, affinità zero e 9/25 a errore congiunto 1/10": (
        "Universe.ResearchPoints.three_unequal_point",
    ),
    "2.0: copie e parità, stessa quota di Shapley 49/1250 e dividendi ∓49/625": (
        "Universe.ResearchPoints.shapley_point",
    ),
    "2.0: guadagno ignoto, rischi 41/25 e 41/50 e visibilità stimata 9/25": (
        "Universe.ResearchPoints.gain_point",
    ),
    "2.0: canali di rumore, fattori 9/25 e 16/25 e tetto 576/625 raggiunto": (
        "Universe.ResearchPoints.noise_point",
    ),
    "2.0: nove calibrazioni fissano la risposta 13/81 su un effetto del qutrit": (
        "Universe.ResearchPoints.qutrit_point",
    ),
    "2.0: porta massima allineata sull'esempio, traccia 24/25 e valore 576/625": (
        "Universe.ResearchPoints.maximum_point",
        "Universe.VisibilityMaximum.criterion",
    ),
    "2.0: certificato polare, tetto 576/625 raggiunto e 3/4 non è una norma": (
        "Universe.ResearchPoints.polar_point",
        "Universe.VisibilityPolar.certified_optimum",
    ),
    "2.0: due copie, effetto collettivo a errore 11/16 e limite 25/256 raggiunto": (
        "Universe.ResearchPoints.collective_point",
        "Universe.CollectiveMeasurements.collective_two",
    ),
    "2.0: tre copie a maggioranza, somma errori 26/125, guadagno² sotto 11529/15625": (
        "Universe.ResearchPoints.joint_copies_point",
        "Universe.CollectiveCopies.joint_copies",
        "Universe.CollectiveCopies.povm_copies",
    ),
    "2.0: moduli diversi, infedeltà 1/10; su altra coppia guadagno² 9/16 sotto 3/4": (
        "Universe.ResearchPoints.tightness_point",
        "Universe.CollectiveTightness.joint_fidelity",
    ),
    "2.0: rumore su due registri, masse 9/100 e 144/625, smorzamento a 16/25": (
        "Universe.ResearchPoints.records_point",
        "Universe.NoiseRecords.damp_ceiling",
    ),
    "2.0: canali di Kraus, flip correlato a 16/25 e rotazione 49/50 contro 1/2": (
        "Universe.ResearchPoints.kraus_point",
        "Universe.KrausChannels.correlated_ceiling",
        "Universe.KrausChannels.copy_best_gain",
    ),
    "2.0: guadagno ignoto, il rischio della direzione scalata va da 9/5 a 41/50": (
        "Universe.ResearchPoints.adaptive_point",
        "Universe.AdaptiveGain.adaptive_amplitude_samples",
        "Universe.AdaptiveGain.scaled_direction_risk",
    ),
    "2.0: blocchi contro ogni effetto, errore minimo 72/25 e frammento cieco a 4": (
        "Universe.ResearchPoints.blocks_point",
        "Universe.BlockEffects.whole_block",
    ),
    "2.0: ridondanza dei blocchi (2, 2, 1), zero sotto 9/25, tre da lì e 5 da 1/2": (
        "Universe.ResearchPoints.redundancy_point",
        "Universe.RedundancyCount.redundancy_count",
    ),
    "2.0: sedici calibrazioni fissano la risposta 1/2 su un effetto di due qubit": (
        "Universe.ResearchPoints.dimension_point",
        "Universe.EffectsDimension.unique_cal",
        "Universe.EffectsDimension.born",
    ),
    "2.0: stato normalizzato, la traccia rende la calibrazione diagonale 2/5": (
        "Universe.ResearchPoints.state_point",
        "Universe.EffectsState.normalized_unique_cal",
        "Universe.EffectsState.state_probability_bounds",
    ),
    "2.0: due stati di un qubit diversi su una sola calibrazione, 11/20 contro 1/2": (
        "Universe.ResearchPoints.minimal_point",
        "Universe.StateMinimality.minimal_count",
    ),
    "2.0: decisione di positività, pivot −3 rifiutato e pivot singolare 0 ammesso": (
        "Universe.ResearchPoints.psd_point",
        "Universe.PsdDecision.psd_iff",
    ),
    "2.0: la legge (1/4, 3/4) è realizzata con un bit ancillare e non senza": (
        "Universe.ResearchPoints.realization_point",
        "Universe.StateRealization.realizable_iff",
    ),
    "(1+i)(1−i) = 2": ("Universe.Ring.Gauss.one_add_i_mul_one_sub_i",),
    "c² + s² − 1 ≡ 0": (
        "Universe.Dynamics.inIdeal_gC",
        "Universe.Quotient.reduce_sound",
        "Universe.Dynamics.reduce_complete",
    ),
    "nx² + ny² + nz² − 1 ≡ 0": (
        "Universe.Dynamics.inIdeal_gN",
        "Universe.Quotient.reduce_sound",
        "Universe.Dynamics.reduce_complete",
    ),
    "H† = H": ("Universe.Qubit.hamiltonian_dagger",),
    "H² = I": ("Universe.Qubit.hamiltonian_sq",),
    "H³ = H": ("Universe.Qubit.hamiltonian_cube",),
    "H⁴ = I": ("Universe.Qubit.hamiltonian_fourth",),
    "(n·σ)(m·σ) = (n·m) I + i (n×m)·σ nell'anello libero": (
        "Universe.Qubit.pauli_product",
    ),
    "U†U = I": ("Universe.Qubit.evolution_unitary",),
    "UU† = I": ("Universe.Qubit.evolution_unitary_rev",),
    "det U = 1": ("Universe.Qubit.evolution_det",),
    "‖Uψ‖² = ‖ψ‖² per ogni ampiezza": (
        "Universe.Epistemology.literal_evolution_norm",
        "Universe.Qubit.evolution_norm",
    ),
    "UH = HU nell'anello libero": ("Universe.Symmetry.evolution_commutes_hamiltonian",),
    "⟨Uψ|H|Uψ⟩ = ⟨ψ|H|ψ⟩": ("Universe.Symmetry.energy_conserved",),
    "P(0) + P(1) = 1 sullo stato fondamentale evoluto": (
        "Universe.Epistemology.ground_prob_sum",
    ),
    "sulla sfera unitaria, P(0) + P(1) = 1": (
        "Universe.Epistemology.sphere_prob_sum",
        "Universe.Epistemology.literal_sphere",
    ),
    "P(0) e P(1) sono reali": (
        "Universe.Epistemology.columnBorn_real",
        "Universe.Epistemology.ground_prob_real",
    ),
    "|z|² è la somma dei quadrati delle parti reale e immaginaria": (
        "Universe.Epistemology.modulus_squares",
        "Universe.Epistemology.modulus_imag_zero",
    ),
    "⟨ψ|Π₀|ψ⟩ = |α|²": ("Universe.Epistemology.projector_born",),
    "asse x: P(0) = 1 − s², P(1) = s²": (
        "Universe.Epistemology.axis_x_born0",
        "Universe.Epistemology.axis_x_born1",
    ),
    "asse z: |0⟩ è autostato, P(0) = 1": (
        "Universe.Epistemology.axis_z_born0",
        "Universe.Epistemology.axis_z_born1",
    ),
    "(A⊗B)⊗C e A⊗(B⊗C) sono lo stesso stato": (
        "Universe.Ontology.tensorIndexAssoc",
        "Universe.Composition.tensor_assoc",
        "Universe.Composition.tensor_assoc_ui",
        "Universe.Composition.tensor_assoc_obs",
    ),
    "|0⟩ ⊗ |0⟩ = |00⟩": ("Universe.Composition.ground_tensor",),
    "(U ⊗ I)(|ψ⟩ ⊗ |0⟩) riproduce le probabilità del primo fattore": (
        "Universe.Composition.kronecker_ui_gen",
        "Universe.Composition.marginal_left_gen",
    ),
    "(I ⊗ U)(|0⟩ ⊗ |ψ⟩) riproduce le probabilità del secondo fattore": (
        "Universe.Composition.kronecker_iu_gen",
        "Universe.Composition.marginal_right_gen",
    ),
    "CNOT² = I": ("Universe.Observer.cnot_involutive",),
    "‖CNOT v‖² = ‖v‖² su uno stato generico": ("Universe.Observer.cnot_norm",),
    "|ψ⟩ ⊗ |φ⟩ ha determinante zero": (
        "Universe.Observer.entangled_det",
        "Universe.Observer.product_det",
    ),
    "nel punto razionale, det CNOT(Φ|0⟩ ⊗ |0⟩) = −12/25 i": (
        "Universe.Observer.point_entangled",
        "Universe.Observer.point_not_product",
    ),
    "dopo CNOT il sistema ridotto è diagonale, con i pesi di Born": (
        "Universe.Observer.coherence_before",
        "Universe.Observer.decoherence",
    ),
    "l'apparato legge P(Φ|ψ⟩) su |0⟩ e sullo stato generico": (
        "Universe.Observer.pointer_born",
    ),
    "nel punto, la purezza del sistema ridotto è 337/625": (
        "Universe.Observer.point_purity",
    ),
    "due osservatori non sono mai in disaccordo": (
        "Universe.Observer.observers_agree",
        "Universe.Observer.observers_agree_right",
        "Universe.Observer.order_irrelevant",
        "Universe.Observer.order_irrelevant_right",
        "Universe.Observer.two_pointers",
        "Universe.Observer.two_pointers_right",
    ),
    "Wigner, leggendo l'amico, legge il sistema": (
        "Universe.Observer.chain_pointers",
        "Universe.Observer.chain_is_fanout",
        "Universe.Observer.cnot12_involutive",
    ),
    "Wigner e l'amico non sono mai in disaccordo": ("Universe.Observer.chain_agree",),
    "disfare l'amico restituisce la coerenza α β̄": (
        "Universe.Observer.friend_undone",
        "Universe.Observer.reduceSystem_product",
    ),
    "dopo la copia, disfare l'amico lascia il sistema diagonale": (
        "Universe.Observer.copy_irreversible",
    ),
    "Wigner conserva il peso di Born": ("Universe.Observer.wigner_keeps_record",),
    "nel punto, disfare l'amico dà coerenza 12/25 i e purezza 1": (
        "Universe.Observer.point_undone",
    ),
    "nel punto, dopo la copia: coerenza 0, purezza 337/625, pesi 9/25 e 16/25": (
        "Universe.Observer.point_copied",
    ),
    "un unitario locale sull'apparato non cambia i pesi del sistema": (
        "Universe.Observer.no_signalling_any_0",
        "Universe.Observer.no_signalling_any_1",
        "Universe.Observer.no_signalling_gen_0",
        "Universe.Observer.no_signalling_gen_1",
    ),
    "un unitario sul qubit di Wigner non cambia i pesi del sistema": (
        "Universe.Observer.no_signalling_wigner",
    ),
    "un unitario sul qubit dell'amico non cambia i pesi del sistema": (
        "Universe.Observer.no_signalling_friend",
    ),
    "un unitario su un altro qubit non cambia il marginale, n ≤ 4": (
        "Universe.Qubits.no_signalling_at",
    ),
    "la diagonale dello stato ridotto è il marginale, n ≤ 4": (
        "Universe.Qubits.reduceAt_diag",
    ),
    "su un prodotto lo stato ridotto è ‖resto‖² |ψ⟩⟨ψ|, n ≤ 4": (
        "Universe.Qubits.reduceAt_product",
    ),
    "U su un qubit qualsiasi di n conserva la norma, n ≤ 4": (
        "Universe.Qubits.norm_applyAt",
    ),
    "porte su qubit diversi commutano, n ≤ 4": ("Universe.Qubits.applyAt_comm",),
    "il fan-out su |ψ⟩ ⊗ |0…0⟩ è α|0…0⟩ + β|1…1⟩, n ≤ 5": (
        "Universe.Qubits.fanout_ghz",
    ),
    "nel fan-out ogni coppia di osservatori concorda, n ≤ 5": (
        "Universe.Qubits.fanout_agree",
    ),
    "dopo il fan-out il sistema è diagonale con i pesi di Born, n ≤ 5": (
        "Universe.Qubits.fanout_decoherence",
    ),
    "c = 3/5, s = 4/5, n = e_x: U†U = I nei razionali di Gauss": (
        "Universe.Epistemology.point_unitary",
    ),
    "nello stesso punto, P(0) = 9/25 e P(1) = 16/25": (
        "Universe.Epistemology.point_prob0",
        "Universe.Epistemology.point_prob1",
    ),
    "n = e_x: ⟨H⟩ = 0; n = e_z: ⟨H⟩ = 1, prima e dopo Φ": (
        "Universe.Symmetry.point_energy_x",
        "Universe.Symmetry.point_energy_z",
    ),
    "G³ = G e G² = |1⟩⟨1| ⊗ I": (
        "Universe.Interaction.generator_cube",
        "Universe.Series.expCoeff_idem",
    ),
    "(1 − G²) + c G² − i s G = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U": (
        "Universe.Interaction.controlled_from_hamiltonian",
    ),
    "nel punto c = 0, s = 1, n = e_x: α|00⟩ − i β|11⟩": (
        "Universe.Interaction.cnot_point",
        "Universe.Interaction.cnot_point_born",
    ),
    "la coerenza parziale è α β̄ · conj(⟨0|U|0⟩)": (
        "Universe.Interaction.partial_coherence",
    ),
    "la diagonale parziale è il peso di Born": (
        "Universe.Interaction.partial_diagonal",
    ),
    "tre punti della misura parziale, lungo e_x": (
        "Universe.Interaction.point_partial_flip",
        "Universe.Interaction.point_partial_idle",
        "Universe.Interaction.point_partial_mid",
    ),
    "dopo CNOT, la lettura 0 è (α, 0) e la lettura 1 è (0, β)": (
        "Universe.Composition.condition_norm",
        "Universe.Interaction.luders",
    ),
    "una seconda lettura ripete l'esito e azzera l'altro": (
        "Universe.Interaction.repeatable",
    ),
    "nel punto, lo stato condizionato è 3/5|0⟩ e −4/5 i|1⟩": (
        "Universe.Interaction.point_luders",
    ),
    "nel punto, la seconda lettura ripete 9/25 e 16/25": (
        "Universe.Interaction.point_repeatable",
    ),
    "V(Uψ) = (V U V†)(Vψ) nell'anello libero": (
        "Universe.Symmetry.conj_evolution",
        "Universe.Symmetry.conj_inverse",
    ),
    "i pesi di Born di Vψ nella base V|k⟩ sono quelli di ψ": (
        "Universe.Symmetry.conj_born",
    ),
    "nel punto, V(U|0⟩) = −7/25 |0⟩ − 24/25 i |1⟩, pesi 1 e 0": (
        "Universe.Symmetry.point_conj_born",
        "Universe.Symmetry.point_conj_evolution",
    ),
    "V(Uψ) − (V U V†)(Vψ) sta in (gC, gN), con V = U": (
        "Universe.Symmetry.conj_evolution_law",
        "Universe.Symmetry.conj_evolution_rel",
    ),
    "i pesi di Born di Vψ nella base V|k⟩ e quelli di ψ stanno in (gC, gN)": (
        "Universe.Symmetry.conj_born_law",
        "Universe.Symmetry.conj_born_rel",
    ),
    "U(c₁, s₁) U(c₂, s₂) − U(c, s) sta nell'ideale di gN": (
        "Universe.Symmetry.evolution_compose",
    ),
    "U(c₁, s₁, n) U(c₂, s₂, m) = a I − i (b·σ) nell'anello libero": (
        "Universe.Symmetry.evolution_compose_axes",
    ),
    "a² + |b|² − 1 sta in (gC, gN, gC2, gM)": (
        "Universe.Symmetry.axes_norm_free",
        "Universe.Symmetry.compose_axes_norm",
    ),
    "nel punto, a = 9/25, b = (12/25, −16/25, 12/25) e "
    "UₙUₘ|0⟩ = (9/25 − 12/25 i)|0⟩ + (−16/25 − 12/25 i)|1⟩": (
        "Universe.Symmetry.point_axes",
    ),
    "UₙUₘ|0⟩ e UₘUₙ|0⟩ differiscono su |1⟩, con pesi 9/25 e 16/25": (
        "Universe.Symmetry.rotations_noncommute",
    ),
    "se le due coppie stanno sul cerchio, ci sta (c, s)": (
        "Universe.Symmetry.compose_circle",
    ),
    "nel punto, U|0⟩ = −7/25 |0⟩ − 24/25 i |1⟩ con c = −7/25, s = 24/25": (
        "Universe.Symmetry.compose_circle",
        "Universe.Symmetry.evolution_compose",
        "Universe.Symmetry.point_compose",
    ),
    "la legge di addizione di coseno e seno, a ogni grado": (
        "Universe.Angle.angle_add_cos",
        "Universe.Angle.angle_add_sin",
    ),
    "per N ≤ 12, C_N² + S_N² − 1 è la coda e |scarto| ≤ resto": (
        "Universe.Angle.circle_tail",
        "Universe.Angle.circle_bound",
        "Universe.Angle.exp_add",
    ),
    "a φ = 1, N = 8: C = 4357/8064, S = 4241/5040, "
    "scarto = −6991/1625702400, resto = 373426/212837625": (
        "Universe.Angle.circle_eight",
    ),
    "per N ≤ 12, lo scarto della legge di gruppo sta sotto la coda di exp(|x| + |y|)": (
        "Universe.Angle.group_cos_tail",
        "Universe.Angle.group_sin_tail",
        "Universe.Angle.group_bound_cos",
        "Universe.Angle.group_bound_sin",
        "Universe.Angle.group_half",
    ),
    "se 2|x| ≤ (N + 2) / 2, il resto sta sotto il doppio del primo termine": (
        "Universe.Angle.remainder_small",
        "Universe.Angle.remainder_half",
    ),
    "lungo e_x, i pesi di U|0⟩ in (C_N(φ), S_N(φ)) sono C_N² e S_N², "
    "entro il resto da 1": (
        "Universe.Angle.angle_born",
        "Universe.Angle.angle_half",
        "Universe.Evaluation.born_axis_x",
        "Universe.Evaluation.eval_bracket_axis_x",
        "Universe.Evaluation.eval_columnBorn",
        "Universe.Angle.circle_bound",
    ),
}
