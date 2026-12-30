/-
Contratti della versione 1.0. I tipi sono fissati qui per la revisione.
Ogni modifica alla mappa richiede un confronto tra la riga del certificato
e la proposizione Lean corrispondente. Non rigenerare in CI.
-/
import Universe
import Lean

open Universe

-- claim (1+i)(1−i) = 2
-- refs Universe.Ring.Gauss.one_add_i_mul_one_sub_i
-- claim c² + s² − 1 ≡ 0
-- refs Universe.Dynamics.inIdeal_gC Universe.Quotient.reduce_sound Universe.Dynamics.reduce_complete
-- claim nx² + ny² + nz² − 1 ≡ 0
-- refs Universe.Dynamics.inIdeal_gN Universe.Quotient.reduce_sound Universe.Dynamics.reduce_complete
-- claim H† = H
-- refs Universe.Qubit.hamiltonian_dagger
-- claim H² = I
-- refs Universe.Qubit.hamiltonian_sq
-- claim H³ = H
-- refs Universe.Qubit.hamiltonian_cube
-- claim H⁴ = I
-- refs Universe.Qubit.hamiltonian_fourth
-- claim (n·σ)(m·σ) = (n·m) I + i (n×m)·σ nell'anello libero
-- refs Universe.Qubit.pauli_product
-- claim U†U = I
-- refs Universe.Qubit.evolution_unitary
-- claim UU† = I
-- refs Universe.Qubit.evolution_unitary_rev
-- claim det U = 1
-- refs Universe.Qubit.evolution_det
-- claim ‖Uψ‖² = ‖ψ‖² per ogni ampiezza
-- refs Universe.Epistemology.literal_evolution_norm Universe.Qubit.evolution_norm
-- claim UH = HU nell'anello libero
-- refs Universe.Symmetry.evolution_commutes_hamiltonian
-- claim ⟨Uψ|H|Uψ⟩ = ⟨ψ|H|ψ⟩
-- refs Universe.Symmetry.energy_conserved
-- claim P(0) + P(1) = 1 sullo stato fondamentale evoluto
-- refs Universe.Epistemology.ground_prob_sum
-- claim sulla sfera unitaria, P(0) + P(1) = 1
-- refs Universe.Epistemology.sphere_prob_sum Universe.Epistemology.literal_sphere
-- claim P(0) e P(1) sono reali
-- refs Universe.Epistemology.columnBorn_real Universe.Epistemology.ground_prob_real
-- claim |z|² è la somma dei quadrati delle parti reale e immaginaria
-- refs Universe.Epistemology.modulus_squares Universe.Epistemology.modulus_imag_zero
-- claim ⟨ψ|Π₀|ψ⟩ = |α|²
-- refs Universe.Epistemology.projector_born
-- claim asse x: P(0) = 1 − s², P(1) = s²
-- refs Universe.Epistemology.axis_x_born0 Universe.Epistemology.axis_x_born1
-- claim asse z: |0⟩ è autostato, P(0) = 1
-- refs Universe.Epistemology.axis_z_born0 Universe.Epistemology.axis_z_born1
-- claim (A⊗B)⊗C e A⊗(B⊗C) sono lo stesso stato
-- refs Universe.Ontology.tensorIndexAssoc Universe.Composition.tensor_assoc Universe.Composition.tensor_assoc_ui Universe.Composition.tensor_assoc_obs
-- claim |0⟩ ⊗ |0⟩ = |00⟩
-- refs Universe.Composition.ground_tensor
-- claim (U ⊗ I)(|ψ⟩ ⊗ |0⟩) riproduce le probabilità del primo fattore
-- refs Universe.Composition.kronecker_ui_gen Universe.Composition.marginal_left_gen
-- claim (I ⊗ U)(|0⟩ ⊗ |ψ⟩) riproduce le probabilità del secondo fattore
-- refs Universe.Composition.kronecker_iu_gen Universe.Composition.marginal_right_gen
-- claim CNOT² = I
-- refs Universe.Observer.cnot_involutive
-- claim ‖CNOT v‖² = ‖v‖² su uno stato generico
-- refs Universe.Observer.cnot_norm
-- claim |ψ⟩ ⊗ |φ⟩ ha determinante zero
-- refs Universe.Observer.entangled_det Universe.Observer.product_det
-- claim nel punto razionale, det CNOT(Φ|0⟩ ⊗ |0⟩) = −12/25 i
-- refs Universe.Observer.point_entangled Universe.Observer.point_not_product
-- claim dopo CNOT il sistema ridotto è diagonale, con i pesi di Born
-- refs Universe.Observer.coherence_before Universe.Observer.decoherence
-- claim l'apparato legge P(Φ|ψ⟩) su |0⟩ e sullo stato generico
-- refs Universe.Observer.pointer_born
-- claim nel punto, la purezza del sistema ridotto è 337/625
-- refs Universe.Observer.point_purity
-- claim due osservatori non sono mai in disaccordo
-- refs Universe.Observer.observers_agree Universe.Observer.observers_agree_right Universe.Observer.order_irrelevant Universe.Observer.order_irrelevant_right Universe.Observer.two_pointers Universe.Observer.two_pointers_right
-- claim Wigner, leggendo l'amico, legge il sistema
-- refs Universe.Observer.chain_pointers Universe.Observer.chain_is_fanout Universe.Observer.cnot12_involutive
-- claim Wigner e l'amico non sono mai in disaccordo
-- refs Universe.Observer.chain_agree
-- claim disfare l'amico restituisce la coerenza α β̄
-- refs Universe.Observer.friend_undone Universe.Observer.reduceSystem_product
-- claim dopo la copia, disfare l'amico lascia il sistema diagonale
-- refs Universe.Observer.copy_irreversible
-- claim Wigner conserva il peso di Born
-- refs Universe.Observer.wigner_keeps_record
-- claim nel punto, disfare l'amico dà coerenza 12/25 i e purezza 1
-- refs Universe.Observer.point_undone
-- claim nel punto, dopo la copia: coerenza 0, purezza 337/625, pesi 9/25 e 16/25
-- refs Universe.Observer.point_copied
-- claim un unitario locale sull'apparato non cambia i pesi del sistema
-- refs Universe.Observer.no_signalling_any_0 Universe.Observer.no_signalling_any_1 Universe.Observer.no_signalling_gen_0 Universe.Observer.no_signalling_gen_1
-- claim un unitario sul qubit di Wigner non cambia i pesi del sistema
-- refs Universe.Observer.no_signalling_wigner
-- claim un unitario sul qubit dell'amico non cambia i pesi del sistema
-- refs Universe.Observer.no_signalling_friend
-- claim un unitario su un altro qubit non cambia il marginale, n ≤ 4
-- refs Universe.Qubits.no_signalling_at
-- claim la diagonale dello stato ridotto è il marginale, n ≤ 4
-- refs Universe.Qubits.reduceAt_diag
-- claim su un prodotto lo stato ridotto è ‖resto‖² |ψ⟩⟨ψ|, n ≤ 4
-- refs Universe.Qubits.reduceAt_product
-- claim U su un qubit qualsiasi di n conserva la norma, n ≤ 4
-- refs Universe.Qubits.norm_applyAt
-- claim porte su qubit diversi commutano, n ≤ 4
-- refs Universe.Qubits.applyAt_comm
-- claim il fan-out su |ψ⟩ ⊗ |0…0⟩ è α|0…0⟩ + β|1…1⟩, n ≤ 5
-- refs Universe.Qubits.fanout_ghz
-- claim nel fan-out ogni coppia di osservatori concorda, n ≤ 5
-- refs Universe.Qubits.fanout_agree
-- claim dopo il fan-out il sistema è diagonale con i pesi di Born, n ≤ 5
-- refs Universe.Qubits.fanout_decoherence
-- claim c = 3/5, s = 4/5, n = e_x: U†U = I nei razionali di Gauss
-- refs Universe.Epistemology.point_unitary
-- claim nello stesso punto, P(0) = 9/25 e P(1) = 16/25
-- refs Universe.Epistemology.point_prob0 Universe.Epistemology.point_prob1
-- claim n = e_x: ⟨H⟩ = 0; n = e_z: ⟨H⟩ = 1, prima e dopo Φ
-- refs Universe.Symmetry.point_energy_x Universe.Symmetry.point_energy_z
-- claim G³ = G e G² = |1⟩⟨1| ⊗ I
-- refs Universe.Interaction.generator_cube Universe.Series.expCoeff_idem
-- claim (1 − G²) + c G² − i s G = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U
-- refs Universe.Interaction.controlled_from_hamiltonian
-- claim nel punto c = 0, s = 1, n = e_x: α|00⟩ − i β|11⟩
-- refs Universe.Interaction.cnot_point Universe.Interaction.cnot_point_born
-- claim la coerenza parziale è α β̄ · conj(⟨0|U|0⟩)
-- refs Universe.Interaction.partial_coherence
-- claim la diagonale parziale è il peso di Born
-- refs Universe.Interaction.partial_diagonal
-- claim tre punti della misura parziale, lungo e_x
-- refs Universe.Interaction.point_partial_flip Universe.Interaction.point_partial_idle Universe.Interaction.point_partial_mid
-- claim dopo CNOT, la lettura 0 è (α, 0) e la lettura 1 è (0, β)
-- refs Universe.Composition.condition_norm Universe.Interaction.luders
-- claim una seconda lettura ripete l'esito e azzera l'altro
-- refs Universe.Interaction.repeatable
-- claim nel punto, lo stato condizionato è 3/5|0⟩ e −4/5 i|1⟩
-- refs Universe.Interaction.point_luders
-- claim nel punto, la seconda lettura ripete 9/25 e 16/25
-- refs Universe.Interaction.point_repeatable
-- claim V(Uψ) = (V U V†)(Vψ) nell'anello libero
-- refs Universe.Symmetry.conj_evolution Universe.Symmetry.conj_inverse
-- claim i pesi di Born di Vψ nella base V|k⟩ sono quelli di ψ
-- refs Universe.Symmetry.conj_born
-- claim nel punto, V(U|0⟩) = −7/25 |0⟩ − 24/25 i |1⟩, pesi 1 e 0
-- refs Universe.Symmetry.point_conj_born Universe.Symmetry.point_conj_evolution
-- claim V(Uψ) − (V U V†)(Vψ) sta in (gC, gN), con V = U
-- refs Universe.Symmetry.conj_evolution_law Universe.Symmetry.conj_evolution_rel
-- claim i pesi di Born di Vψ nella base V|k⟩ e quelli di ψ stanno in (gC, gN)
-- refs Universe.Symmetry.conj_born_law Universe.Symmetry.conj_born_rel
-- claim U(c₁, s₁) U(c₂, s₂) − U(c, s) sta nell'ideale di gN
-- refs Universe.Symmetry.evolution_compose
-- claim U(c₁, s₁, n) U(c₂, s₂, m) = a I − i (b·σ) nell'anello libero
-- refs Universe.Symmetry.evolution_compose_axes
-- claim a² + |b|² − 1 sta in (gC, gN, gC2, gM)
-- refs Universe.Symmetry.axes_norm_free Universe.Symmetry.compose_axes_norm
-- claim nel punto, a = 9/25, b = (12/25, −16/25, 12/25) e UₙUₘ|0⟩ = (9/25 − 12/25 i)|0⟩ + (−16/25 − 12/25 i)|1⟩
-- refs Universe.Symmetry.point_axes
-- claim UₙUₘ|0⟩ e UₘUₙ|0⟩ differiscono su |1⟩, con pesi 9/25 e 16/25
-- refs Universe.Symmetry.rotations_noncommute
-- claim se le due coppie stanno sul cerchio, ci sta (c, s)
-- refs Universe.Symmetry.compose_circle
-- claim nel punto, U|0⟩ = −7/25 |0⟩ − 24/25 i |1⟩ con c = −7/25, s = 24/25
-- refs Universe.Symmetry.compose_circle Universe.Symmetry.evolution_compose Universe.Symmetry.point_compose
-- claim la legge di addizione di coseno e seno, a ogni grado
-- refs Universe.Angle.angle_add_cos Universe.Angle.angle_add_sin
-- claim per N ≤ 12, C_N² + S_N² − 1 è la coda e |scarto| ≤ resto
-- refs Universe.Angle.circle_tail Universe.Angle.circle_bound Universe.Angle.exp_add
-- claim a φ = 1, N = 8: C = 4357/8064, S = 4241/5040, scarto = −6991/1625702400, resto = 373426/212837625
-- refs Universe.Angle.circle_eight
-- claim per N ≤ 12, lo scarto della legge di gruppo sta sotto la coda di exp(|x| + |y|)
-- refs Universe.Angle.group_cos_tail Universe.Angle.group_sin_tail Universe.Angle.group_bound_cos Universe.Angle.group_bound_sin Universe.Angle.group_half
-- claim se 2|x| ≤ (N + 2) / 2, il resto sta sotto il doppio del primo termine
-- refs Universe.Angle.remainder_small Universe.Angle.remainder_half
-- claim lungo e_x, i pesi di U|0⟩ in (C_N(φ), S_N(φ)) sono C_N² e S_N², entro il resto da 1
-- refs Universe.Angle.angle_born Universe.Angle.angle_half Universe.Evaluation.born_axis_x Universe.Evaluation.eval_bracket_axis_x Universe.Evaluation.eval_columnBorn Universe.Angle.circle_bound

-- claim 2.0: visibilità entangled ottima 576/625
-- refs Universe.ResearchPoints.visibility_point
-- claim 2.0: copie e parità, errori dei lettori
-- refs Universe.ResearchPoints.readers_point
-- claim 2.0: le fasi +i e −i sono distinguibili con XX e XY
-- refs Universe.ResearchPoints.phase_point
-- claim 2.0: errore esatto di una quadratura e limite sui campioni
-- refs Universe.ResearchPoints.sample_point
-- claim 2.0: due lettori a errore 9/25, limite congiunto minimo 63/625 mai raggiunto
-- refs Universe.ResearchPoints.joint_point
-- claim 2.0: quattro calibrazioni fissano la risposta su un effetto non diagonale
-- refs Universe.ResearchPoints.effects_point
-- claim 2.0: ottimo con due parole accessibili, massimo 576/625 raggiunto
-- refs Universe.ResearchPoints.optimum_point
-- claim 2.0: matrice ostruita, estremo 3/4 mai raggiunto e porta a 121/162
-- refs Universe.ResearchPoints.obstructed_point
-- claim 2.0: tre lettori a errore 9/25, limite congiunto zero e informazione uno
-- refs Universe.ResearchPoints.triple_point
-- claim 2.0: decodificatore a errore 1/5, il tetto 4e(1−e) = 16/25 è raggiunto
-- refs Universe.ResearchPoints.decoder_point
-- claim 2.0: due lettori diseguali, il taglio minimo è 16/81 misto e 16/125 speculare
-- refs Universe.ResearchPoints.two_unequal_point
-- claim 2.0: tre lettori diseguali, affinità zero e 9/25 a errore congiunto 1/10
-- refs Universe.ResearchPoints.three_unequal_point
-- claim 2.0: copie e parità, stessa quota di Shapley 49/1250 e dividendi ∓49/625
-- refs Universe.ResearchPoints.shapley_point
-- claim 2.0: guadagno ignoto, rischi 41/25 e 41/50 e visibilità stimata 9/25
-- refs Universe.ResearchPoints.gain_point
-- claim 2.0: canali di rumore, fattori 9/25 e 16/25 e tetto 576/625 raggiunto
-- refs Universe.ResearchPoints.noise_point
-- claim 2.0: nove calibrazioni fissano la risposta 13/81 su un effetto del qutrit
-- refs Universe.ResearchPoints.qutrit_point
-- claim 2.0: porta massima allineata sull'esempio, traccia 24/25 e valore 576/625
-- refs Universe.ResearchPoints.maximum_point Universe.VisibilityMaximum.criterion
-- claim 2.0: certificato polare, tetto 576/625 raggiunto e 3/4 non è una norma
-- refs Universe.ResearchPoints.polar_point Universe.VisibilityPolar.certified_optimum
-- claim 2.0: due copie, effetto collettivo a errore 11/16 e limite 25/256 raggiunto
-- refs Universe.ResearchPoints.collective_point Universe.CollectiveMeasurements.collective_two
-- claim 2.0: tre copie a maggioranza, somma errori 26/125, guadagno² sotto 11529/15625
-- refs Universe.ResearchPoints.joint_copies_point Universe.CollectiveCopies.joint_copies Universe.CollectiveCopies.povm_copies
-- claim 2.0: moduli diversi, infedeltà 1/10; su altra coppia guadagno² 9/16 sotto 3/4
-- refs Universe.ResearchPoints.tightness_point Universe.CollectiveTightness.joint_fidelity
-- claim 2.0: rumore su due registri, masse 9/100 e 144/625, smorzamento a 16/25
-- refs Universe.ResearchPoints.records_point Universe.NoiseRecords.damp_ceiling
-- claim 2.0: canali di Kraus, flip correlato a 16/25 e rotazione 49/50 contro 1/2
-- refs Universe.ResearchPoints.kraus_point Universe.KrausChannels.correlated_ceiling Universe.KrausChannels.copy_best_gain
-- claim 2.0: guadagno ignoto, il rischio della direzione scalata va da 9/5 a 41/50
-- refs Universe.ResearchPoints.adaptive_point Universe.AdaptiveGain.adaptive_amplitude_samples Universe.AdaptiveGain.scaled_direction_risk
-- claim 2.0: blocchi contro ogni effetto, errore minimo 72/25 e frammento cieco a 4
-- refs Universe.ResearchPoints.blocks_point Universe.BlockEffects.whole_block
-- claim 2.0: ridondanza dei blocchi (2, 2, 1), zero sotto 9/25, tre da lì e 5 da 1/2
-- refs Universe.ResearchPoints.redundancy_point Universe.RedundancyCount.redundancy_count
-- claim 2.0: sedici calibrazioni fissano la risposta 1/2 su un effetto di due qubit
-- refs Universe.ResearchPoints.dimension_point Universe.EffectsDimension.unique_cal Universe.EffectsDimension.born
-- claim 2.0: stato normalizzato, la traccia rende la calibrazione diagonale 2/5
-- refs Universe.ResearchPoints.state_point Universe.EffectsState.normalized_unique_cal Universe.EffectsState.state_probability_bounds
-- claim 2.0: due stati di un qubit diversi su una sola calibrazione, 11/20 contro 1/2
-- refs Universe.ResearchPoints.minimal_point Universe.StateMinimality.minimal_count
-- claim 2.0: decisione di positività, pivot −3 rifiutato e pivot singolare 0 ammesso
-- refs Universe.ResearchPoints.psd_point Universe.PsdDecision.psd_iff
-- claim 2.0: la legge (1/4, 3/4) è realizzata con un bit ancillare e non senza
-- refs Universe.ResearchPoints.realization_point Universe.StateRealization.realizable_iff

-- claim 2.0: minore negativo con minori iniziali non negativi
-- refs Universe.BatchPoints.minor_point Universe.PrincipalMinors.leading_not_enough
-- claim 2.0: riduzione PSD respinge diag(0,−1)
-- refs Universe.BatchPoints.shrink_point Universe.PsdShrink.shrink_iff
-- claim 2.0: informazione di parità con cinque lettori
-- refs Universe.BatchPoints.parity_point Universe.ParityReaders.five_readers_point
-- claim 2.0: tre blocchi alla soglia 1/3
-- refs Universe.BatchPoints.redundancy_point Universe.RedundancySquares.irrational_count_point
-- claim 2.0: distanza di due miscele diagonali normalizzate
-- refs Universe.BatchPoints.mixed_point Universe.MixedCut.mixed_point
-- claim 2.0: massa 3/4 con quattro quadrati
-- refs Universe.BatchPoints.four_point Universe.FourSquares.rational_iff
-- claim 2.0: scala del certificato a 79/500
-- refs Universe.BatchPoints.scale_point Universe.CertificateCut.irrational_bracket
-- claim 2.0: fedeltà certificata a 5/4
-- refs Universe.BatchPoints.fidelity_point Universe.CollectiveFidelity.fidelity_points
-- claim 2.0: voto di maggioranza su cinque copie
-- refs Universe.BatchPoints.majority_point Universe.CollectiveCommuting.majority_points
-- claim 2.0: probabilità di ++ nello stato correlato
-- refs Universe.BatchPoints.overlap_point Universe.CollectiveCorrelated.entangled_overlap
-- claim 2.0: trasposta parziale dello stato di Bell, forma −1 sul singoletto
-- refs Universe.BatchPoints.bell_point Universe.CompletePositivity.transpose_bell
-- claim 2.0: inversione comune di tre registri
-- refs Universe.BatchPoints.flip_point Universe.CorrelatedRecords.flip_sharp_point
-- claim 2.0: norma di Frobenius al quadrato dopo halved
-- refs Universe.BatchPoints.channel_point Universe.ChannelOptimum.halved_invariants
-- claim 2.0: rischio direzionale a scala 1/2
-- refs Universe.BatchPoints.risk_point Universe.DirectionRisk.direction_two_point
-- claim 2.0: errore individuale minimo di quattro lettori pari
-- refs Universe.BatchPoints.even_point Universe.EvenReaders.even_parity_errors_iff
-- claim 2.0: massimo razionale del taglio spettrale
-- refs Universe.BatchPoints.spectral_point Universe.SpectralCut.spectral_maximum
-- claim 2.0: limite dei numeri del certificato piccolo
-- refs Universe.BatchPoints.witness_point Universe.WitnessBound.small_certificate
-- claim 2.0: massimo di diag(1, i, 2)
-- refs Universe.BatchPoints.diagonal_point Universe.DiagonalWords.sufficient
-- claim 2.0: rango uno di valore 3/4 senza porta massima
-- refs Universe.BatchPoints.rank_point Universe.RankOne.maximum_iff
-- claim 2.0: scarto fra ottimo locale ed effetto congiunto
-- refs Universe.BatchPoints.separation_point Universe.CollectiveSeparation.separation
-- claim 2.0: infedeltà armonica a 3/5
-- refs Universe.BatchPoints.harmonic_point Universe.CollectiveHarmonic.joint_harmonic_samples
-- claim 2.0: elemento di Choi del canale third
-- refs Universe.BatchPoints.choi_point Universe.ChoiKraus.choi_iff
-- claim 2.0: due canali halved, 9/16 raggiunto ma non da prodotti razionali
-- refs Universe.BatchPoints.product_point Universe.ProductOptimum.product_upper Universe.ProductOptimum.halved_pair
-- claim 2.0: rischio a due stadi con la regola largest
-- refs Universe.BatchPoints.gain_point Universe.TwoStageGain.two_stage_risk

open Lean Elab Command

/-- Richiede un teorema con il tipo atteso e controlla le dipendenze transitive. -/
elab "contract " id:ident " : " ty:term : command => do
  let name := id.getId
  let some (.thmInfo _) := (← getEnv).find? name
    | throwErrorAt id "expected a theorem, got {name}"
  for ax in ← collectAxioms name do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwErrorAt id "unexpected axiom {ax} in {name}"
  elabCommand (← `(example : $ty := @$id))

contract Universe.Angle.angle_add_cos :
  ∀ (m : Nat) (x y : Rat),
  (Angle.sumTo m fun k =>
      Angle.cTerm k x * Angle.cTerm (m - k) y -
        Angle.sTerm k x * Angle.sTerm (m - k) y) =
    Angle.cTerm m (x + y)

contract Universe.Angle.angle_add_sin :
  ∀ (m : Nat) (x y : Rat),
  (Angle.sumTo m fun k =>
      Angle.sTerm k x * Angle.cTerm (m - k) y +
        Angle.cTerm k x * Angle.sTerm (m - k) y) =
    Angle.sTerm m (x + y)

contract Universe.Angle.angle_born :
  ∀ (n : Nat) (φ : Rat),
  Epistemology.evalAt (Angle.cosSum n φ) (Angle.sinSum n φ) 1 0 0
        (Composition.applyMat Qubit.evolution Composition.ket0).a0 =
      { re := Angle.cosSum n φ, im := 0 } ∧
    Epistemology.evalAt (Angle.cosSum n φ) (Angle.sinSum n φ) 1 0 0
          (Composition.applyMat Qubit.evolution Composition.ket0).a1 =
        { re := 0, im := -Angle.sinSum n φ } ∧
      Epistemology.evalAt (Angle.cosSum n φ) (Angle.sinSum n φ) 1 0 0
            (Composition.bornPair
                (Composition.applyMat Qubit.evolution Composition.ket0)).a0 =
          { re := Angle.cosSum n φ * Angle.cosSum n φ, im := 0 } ∧
        Epistemology.evalAt (Angle.cosSum n φ) (Angle.sinSum n φ) 1 0 0
              (Composition.bornPair
                  (Composition.applyMat Qubit.evolution Composition.ket0)).a1 =
            { re := Angle.sinSum n φ * Angle.sinSum n φ, im := 0 } ∧
          (Angle.cosSum n φ * Angle.cosSum n φ +
                  Angle.sinSum n φ * Angle.sinSum n φ -
                1).abs ≤
            Angle.remainder n φ

contract Universe.Angle.angle_half :
  Angle.cosSum 4 (1 / 2) = 337 / 384 ∧
  Angle.sinSum 4 (1 / 2) = 23 / 48 ∧
    Epistemology.evalAt (Angle.cosSum 4 (1 / 2)) (Angle.sinSum 4 (1 / 2)) 1 0 0
          (Composition.applyMat Qubit.evolution Composition.ket0).a0 =
        { re := 337 / 384, im := 0 } ∧
      Epistemology.evalAt (Angle.cosSum 4 (1 / 2)) (Angle.sinSum 4 (1 / 2)) 1 0 0
            (Composition.applyMat Qubit.evolution Composition.ket0).a1 =
          { re := 0, im := -(23 / 48) } ∧
        Epistemology.evalAt (Angle.cosSum 4 (1 / 2)) (Angle.sinSum 4 (1 / 2)) 1 0 0
              (Composition.bornPair
                  (Composition.applyMat Qubit.evolution Composition.ket0)).a0 =
            { re := 113569 / 147456, im := 0 } ∧
          Epistemology.evalAt (Angle.cosSum 4 (1 / 2)) (Angle.sinSum 4 (1 / 2)) 1 0 0
                (Composition.bornPair
                    (Composition.applyMat Qubit.evolution Composition.ket0)).a1 =
              { re := 529 / 2304, im := 0 } ∧
            Angle.cosSum 4 (1 / 2) * Angle.cosSum 4 (1 / 2) +
                    Angle.sinSum 4 (1 / 2) * Angle.sinSum 4 (1 / 2) -
                  1 =
                -(31 / 147456) ∧
              Angle.remainder 4 (1 / 2) = 401 / 40320

contract Universe.Angle.circle_bound :
  ∀ (n : Nat) (x : Rat),
  (Angle.cosSum n x * Angle.cosSum n x + Angle.sinSum n x * Angle.sinSum n x -
        1).abs ≤
    Angle.remainder n x

contract Universe.Angle.circle_eight :
  Angle.cosSum 8 1 = 4357 / 8064 ∧
  Angle.sinSum 8 1 = 4241 / 5040 ∧
    Angle.cosSum 8 1 * Angle.cosSum 8 1 + Angle.sinSum 8 1 * Angle.sinSum 8 1 - 1 =
        -6991 / 1625702400 ∧
      Angle.remainder 8 1 = 373426 / 212837625

contract Universe.Angle.circle_tail :
  ∀ (n : Nat) (x : Rat),
  Angle.cosSum n x * Angle.cosSum n x + Angle.sinSum n x * Angle.sinSum n x - 1 =
    Angle.tailSum n x

contract Universe.Angle.exp_add :
  ∀ (m : Nat) (x y : Rat),
  (Angle.sumTo m fun k => Angle.expTerm k x * Angle.expTerm (m - k) y) =
    Angle.expTerm m (x + y)

contract Universe.Angle.group_bound_cos :
  ∀ (n : Nat) (x y : Rat),
  (Angle.cosSum n (x + y) -
        (Angle.cosSum n x * Angle.cosSum n y -
          Angle.sinSum n x * Angle.sinSum n y)).abs ≤
    Angle.sumRange (n + 1) (2 * n) fun m => Angle.expTerm m (x.abs + y.abs)

contract Universe.Angle.group_bound_sin :
  ∀ (n : Nat) (x y : Rat),
  (Angle.sinSum n (x + y) -
        (Angle.sinSum n x * Angle.cosSum n y +
          Angle.cosSum n x * Angle.sinSum n y)).abs ≤
    Angle.sumRange (n + 1) (2 * n) fun m => Angle.expTerm m (x.abs + y.abs)

contract Universe.Angle.group_cos_tail :
  ∀ (n : Nat) (x y : Rat),
  Angle.cosSum n x * Angle.cosSum n y - Angle.sinSum n x * Angle.sinSum n y -
      Angle.cosSum n (x + y) =
    Angle.highBand n (Angle.cosCell x y)

contract Universe.Angle.group_half :
  Angle.cosSum 4 (1 / 2 + 1 / 2) -
      (Angle.cosSum 4 (1 / 2) * Angle.cosSum 4 (1 / 2) -
        Angle.sinSum 4 (1 / 2) * Angle.sinSum 4 (1 / 2)) =
    53 / 49152 ∧
  Angle.sinSum 4 (1 / 2 + 1 / 2) -
        (Angle.sinSum 4 (1 / 2) * Angle.cosSum 4 (1 / 2) +
          Angle.cosSum 4 (1 / 2) * Angle.sinSum 4 (1 / 2)) =
      -71 / 9216 ∧
    (Angle.sumRange (4 + 1) (2 * 4) fun m => Angle.expTerm m (((1 : Rat) / 2).abs + ((1 : Rat) / 2).abs)) =
      401 / 40320

contract Universe.Angle.group_sin_tail :
  ∀ (n : Nat) (x y : Rat),
  Angle.sinSum n x * Angle.cosSum n y + Angle.cosSum n x * Angle.sinSum n y -
      Angle.sinSum n (x + y) =
    Angle.highBand n (Angle.sinCell x y)

contract Universe.Angle.remainder_half :
  2 * ((1 : Rat) / 2).abs ≤ ((4 + 2 : Nat) : Rat) / 2 ∧
  Angle.remainder 4 (1 / 2) = 401 / 40320 ∧ 2 * Angle.expTerm (4 + 1) (2 * ((1 : Rat) / 2).abs) = 1 / 60

contract Universe.Angle.remainder_small :
  ∀ (n : Nat) (x : Rat),
  2 * x.abs ≤ ↑(n + 2) / 2 → Angle.remainder n x ≤ 2 * Angle.expTerm (n + 1) (2 * x.abs)

contract Universe.Composition.condition_norm :
  ∀ (v : Composition.Quad),
    Composition.normPair (Composition.condition 0 v) = (Composition.marginalRight v).a0 ∧
    Composition.normPair (Composition.condition 1 v) = (Composition.marginalRight v).a1

contract Universe.Composition.ground_tensor :
  Composition.tensorPair Composition.ket0
    Composition.ket0 =
  { a0 := Quotient.single 1 Quotient.Mono.one, a1 := [], a2 := [], a3 := [] }

contract Universe.Composition.kronecker_iu_gen :
  ∀ (U : Dynamics.Mat) (ψ φ : Composition.Pair),
  Composition.quadSame (Composition.applyIU U (Composition.tensorPair ψ φ))
    (Composition.tensorPair ψ (Composition.applyMat U φ))

contract Universe.Composition.kronecker_ui_gen :
  ∀ (U : Dynamics.Mat) (ψ φ : Composition.Pair),
  Composition.applyUI U (Composition.tensorPair ψ φ) =
    Composition.tensorPair (Composition.applyMat U ψ) φ

contract Universe.Composition.marginal_left_gen :
  ∀ (U : Dynamics.Mat) (ψ φ : Composition.Pair),
  Composition.pairSame
    (Composition.marginalLeft (Composition.applyUI U (Composition.tensorPair ψ φ)))
    (Composition.scalePair (Composition.normPair φ)
      (Composition.bornPair (Composition.applyMat U ψ)))

contract Universe.Composition.marginal_right_gen :
  ∀ (U : Dynamics.Mat) (ψ φ : Composition.Pair),
  Composition.pairSame
    (Composition.marginalRight (Composition.applyIU U (Composition.tensorPair ψ φ)))
    (Composition.scalePair (Composition.normPair ψ)
      (Composition.bornPair (Composition.applyMat U φ)))

contract Universe.Composition.tensor_assoc :
  ∀ (ψ φ χ : Composition.Pair),
  Composition.tensorLeft (Composition.tensorPair ψ φ) χ =
    Composition.tensorRight ψ (Composition.tensorPair φ χ)

contract Universe.Composition.tensor_assoc_obs :
  ∀ (ψ φ χ : Composition.Pair),
  Composition.bornOct (Composition.tensorLeft (Composition.tensorPair ψ φ) χ) =
    Composition.bornOct (Composition.tensorRight ψ (Composition.tensorPair φ χ))

contract Universe.Composition.tensor_assoc_ui :
  ∀ (U : Dynamics.Mat) (ψ φ χ : Composition.Pair),
  Composition.applyUII U (Composition.tensorLeft (Composition.tensorPair ψ φ) χ) =
    Composition.tensorLeft (Composition.tensorPair (Composition.applyMat U ψ) φ) χ

contract Universe.Dynamics.inIdeal_gC :
  Dynamics.inIdeal Quotient.gC

contract Universe.Dynamics.inIdeal_gN :
  Dynamics.inIdeal Quotient.gN

contract Universe.Dynamics.reduce_complete :
  ∀ (p : Quotient.Poly),
  Dynamics.inIdeal p →
    ∀ (t : Quotient.Mono), Quotient.coeffOf (Quotient.reduce p).rem t = 0

contract Universe.Epistemology.axis_x_born0 :
  Dynamics.polySame
  (Dynamics.psub (Epistemology.specPoly Epistemology.keepX Epistemology.groundP0)
    Epistemology.oneMinusS)
  Quotient.gC

contract Universe.Epistemology.axis_x_born1 :
  Dynamics.polySame
  (Epistemology.specPoly Epistemology.keepX Epistemology.groundP1)
  (Quotient.single 1 Quotient.sSq)

contract Universe.Epistemology.axis_z_born0 :
  Dynamics.polySame
  (Dynamics.psub (Epistemology.specPoly Epistemology.keepZ Epistemology.groundP0)
    (Quotient.single 1 Quotient.Mono.one))
  Quotient.gC

contract Universe.Epistemology.axis_z_born1 :
  Dynamics.polySame
  (Epistemology.specPoly Epistemology.keepZ Epistemology.groundP1) []

contract Universe.Epistemology.columnBorn_real :
  ∀ (z : Quotient.Poly) (t : Quotient.Mono),
  (Quotient.coeffOf (Epistemology.columnBorn z) t).im = 0

contract Universe.Epistemology.ground_prob_real :
  ∀ (t : Quotient.Mono),
  (Quotient.coeffOf Epistemology.groundP0 t).im = 0 ∧
    (Quotient.coeffOf Epistemology.groundP1 t).im = 0

contract Universe.Epistemology.ground_prob_sum :
  Dynamics.inIdeal
  (Dynamics.psub (Epistemology.groundP0 ++ Epistemology.groundP1)
    (Quotient.single 1 Quotient.Mono.one))

contract Universe.Epistemology.literal_evolution_norm :
  ∀ (α β : Quotient.Poly),
  Dynamics.inIdeal
    (Dynamics.psub (Epistemology.literalNorm Qubit.evolution α β)
      (Epistemology.columnBorn α ++ Epistemology.columnBorn β))

contract Universe.Epistemology.literal_sphere :
  Epistemology.inIdeal3
  (Dynamics.psub
    (Epistemology.literalNorm Qubit.evolution Epistemology.genericA
      Epistemology.genericB)
    (Quotient.single 1 Quotient.Mono.one))

contract Universe.Epistemology.modulus_imag_zero :
  ∀ (p : Quotient.Poly) (t : Quotient.Mono),
  (Quotient.coeffOf (Epistemology.modulusSq p) t).im = 0

contract Universe.Epistemology.modulus_squares :
  ∀ (p : Quotient.Poly) (t : Quotient.Mono),
  Quotient.coeffOf (Epistemology.modulusSq p) t =
    Quotient.coeffOf (Epistemology.partSquares p) t

contract Universe.Epistemology.point_prob0 :
  Epistemology.evalAt Epistemology.pointC
    Epistemology.pointS 1 0 0
    (Epistemology.columnBorn
      (Epistemology.specPoly Epistemology.keepX Qubit.evolution.a00)) =
  { re := 9 / 25, im := 0 }

contract Universe.Epistemology.point_prob1 :
  Epistemology.evalAt Epistemology.pointC
    Epistemology.pointS 1 0 0
    (Epistemology.columnBorn
      (Epistemology.specPoly Epistemology.keepX Qubit.evolution.a10)) =
  { re := 16 / 25, im := 0 }

contract Universe.Epistemology.point_unitary :
  Epistemology.evalAt Epistemology.pointC
    Epistemology.pointS 1 0 0 Qubit.unitaryDefect =
  0

contract Universe.Epistemology.projector_born :
  ∀ (α β : Quotient.Poly),
  Dynamics.polySame (Qubit.sandwich Epistemology.pi0 α β)
    (Epistemology.columnBorn α)

contract Universe.Epistemology.sphere_prob_sum :
  Epistemology.inIdeal3
  (Dynamics.psub
    (Qubit.sandwich
      (Dynamics.matMul (Dynamics.matDagger Qubit.evolution) Qubit.evolution)
      Epistemology.genericA Epistemology.genericB)
    (Quotient.single 1 Quotient.Mono.one))

contract Universe.Evaluation.born_axis_x :
  ∀ (c s : Rat),
  Epistemology.evalAt c s 1 0 0 (Epistemology.columnBorn Qubit.evolution.a00) =
      { re := c * c, im := 0 } ∧
    Epistemology.evalAt c s 1 0 0 (Epistemology.columnBorn Qubit.evolution.a10) =
      { re := s * s, im := 0 }

contract Universe.Evaluation.eval_bracket_axis_x :
  ∀ (c s : Rat),
  Epistemology.evalAt c s 1 0 0 Qubit.evolution.a00 = { re := c, im := 0 }

contract Universe.Evaluation.eval_columnBorn :
  ∀ (c s nx ny nz : Rat) (p : Quotient.Poly),
  Epistemology.evalAt c s nx ny nz (Epistemology.columnBorn p) =
    Epistemology.evalAt c s nx ny nz p * (Epistemology.evalAt c s nx ny nz p).conj

contract Universe.Interaction.cnot_point :
  ∀ (ψ : Composition.Pair),
  Composition.quadSame
    (Interaction.specQuad Interaction.keepFlip
      (Interaction.applyCtrl Qubit.evolution
        (Composition.tensorPair ψ Composition.ket0)))
    (Interaction.specQuad Interaction.keepFlip
      (Interaction.phaseControl (-Ring.Gauss.i)
        (Observer.applyCNOT (Composition.tensorPair ψ Composition.ket0))))

contract Universe.Interaction.cnot_point_born :
  ∀ (ψ : Composition.Pair),
  (Dynamics.polySame (Observer.reduceLeft (Interaction.phasedPoint ψ)).a01 [] ∧
      Dynamics.polySame (Observer.reduceLeft (Interaction.phasedPoint ψ)).a10 [] ∧
        Composition.pairSame
          { a0 := (Observer.reduceLeft (Interaction.phasedPoint ψ)).a00,
            a1 := (Observer.reduceLeft (Interaction.phasedPoint ψ)).a11 }
          (Composition.bornPair ψ)) ∧
    Dynamics.polySame (Observer.reduceRight (Interaction.phasedPoint ψ)).a01 [] ∧
      Dynamics.polySame (Observer.reduceRight (Interaction.phasedPoint ψ)).a10 [] ∧
        Composition.pairSame
          { a0 := (Observer.reduceRight (Interaction.phasedPoint ψ)).a00,
            a1 := (Observer.reduceRight (Interaction.phasedPoint ψ)).a11 }
          (Composition.bornPair ψ)

contract Universe.Interaction.controlled_from_hamiltonian :
  Interaction.gateRel Interaction.closedGenerator
  Interaction.controlledEvolution

contract Universe.Interaction.generator_cube :
  Interaction.gateDyn.mul
    (Interaction.gateDyn.mul Interaction.GQ Interaction.GQ) Interaction.GQ =
  Interaction.GQ

contract Universe.Interaction.luders :
  ∀ (ψ : Composition.Pair),
  Composition.condition 0
        (Observer.applyCNOT (Composition.tensorPair ψ Composition.ket0)) =
      { a0 := ψ.a0, a1 := [] } ∧
    Composition.condition 1
          (Observer.applyCNOT (Composition.tensorPair ψ Composition.ket0)) =
        { a0 := [], a1 := ψ.a1 } ∧
      Composition.pairSame
        {
          a0 :=
            Composition.normPair
              (Composition.condition 0
                (Observer.applyCNOT (Composition.tensorPair ψ Composition.ket0))),
          a1 :=
            Composition.normPair
              (Composition.condition 1
                (Observer.applyCNOT (Composition.tensorPair ψ Composition.ket0))) }
        (Composition.bornPair ψ)

contract Universe.Interaction.partial_coherence :
  ∀ (ψ : Composition.Pair),
  Dynamics.polySame (Observer.reduceLeft (Interaction.partialState ψ)).a01
      (Dynamics.pmul (Dynamics.pmul ψ.a0 (Dynamics.conjP ψ.a1))
        (Dynamics.conjP Qubit.evolution.a00)) ∧
    Dynamics.polySame (Observer.reduceLeft (Interaction.partialState ψ)).a10
        (Dynamics.pmul (Dynamics.pmul ψ.a1 (Dynamics.conjP ψ.a0))
          Qubit.evolution.a00) ∧
      Qubit.evolution.a00 =
        Quotient.single 1 Qubit.c1 ++
          Quotient.single (-Ring.Gauss.i) (Qubit.s1.mul Qubit.nz1)

contract Universe.Interaction.partial_diagonal :
  ∀ (ψ : Composition.Pair),
  Dynamics.inIdeal
      (Dynamics.psub (Observer.reduceLeft (Interaction.partialState ψ)).a00
        (Epistemology.columnBorn ψ.a0)) ∧
    Dynamics.inIdeal
      (Dynamics.psub (Observer.reduceLeft (Interaction.partialState ψ)).a11
        (Epistemology.columnBorn ψ.a1))

contract Universe.Interaction.point_luders :
  Epistemology.evalAt Epistemology.pointC
      Epistemology.pointS 1 0 0
      (Epistemology.specPoly Epistemology.keepX
        (Composition.condition 0
            (Observer.applyCNOT
              (Composition.tensorPair
                (Composition.applyMat Qubit.evolution Composition.ket0)
                Composition.ket0))).a0) =
    Observer.pointAlpha ∧
  Epistemology.evalAt Epistemology.pointC Epistemology.pointS 1 0 0
        (Epistemology.specPoly Epistemology.keepX
          (Composition.condition 0
              (Observer.applyCNOT
                (Composition.tensorPair
                  (Composition.applyMat Qubit.evolution Composition.ket0)
                  Composition.ket0))).a1) =
      0 ∧
    Epistemology.evalAt Epistemology.pointC Epistemology.pointS 1 0 0
          (Epistemology.specPoly Epistemology.keepX
            (Composition.condition 1
                (Observer.applyCNOT
                  (Composition.tensorPair
                    (Composition.applyMat Qubit.evolution Composition.ket0)
                    Composition.ket0))).a0) =
        0 ∧
      Epistemology.evalAt Epistemology.pointC Epistemology.pointS 1 0 0
            (Epistemology.specPoly Epistemology.keepX
              (Composition.condition 1
                  (Observer.applyCNOT
                    (Composition.tensorPair
                      (Composition.applyMat Qubit.evolution Composition.ket0)
                      Composition.ket0))).a1) =
          Observer.pointBeta ∧
        Epistemology.evalAt Epistemology.pointC Epistemology.pointS 1 0 0
              (Epistemology.specPoly Epistemology.keepX
                (Composition.normPair
                  (Composition.condition 0
                    (Observer.applyCNOT
                      (Composition.tensorPair
                        (Composition.applyMat Qubit.evolution Composition.ket0)
                        Composition.ket0))))) =
            { re := 9 / 25, im := 0 } ∧
          Epistemology.evalAt Epistemology.pointC Epistemology.pointS 1 0 0
              (Epistemology.specPoly Epistemology.keepX
                (Composition.normPair
                  (Composition.condition 1
                    (Observer.applyCNOT
                      (Composition.tensorPair
                        (Composition.applyMat Qubit.evolution Composition.ket0)
                        Composition.ket0))))) =
            { re := 16 / 25, im := 0 }

contract Universe.Interaction.point_partial_flip :
  Epistemology.evalAt 0 1 1 0 0
      (Observer.reduceLeft (Interaction.partialState Interaction.probePair)).a01 =
    0 ∧
  Epistemology.evalAt 0 1 1 0 0
      (Observer.purity
        (Observer.reduceLeft (Interaction.partialState Interaction.probePair))) =
    { re := 337 / 625, im := 0 }

contract Universe.Interaction.point_partial_idle :
  Epistemology.evalAt 1 0 1 0 0
      (Observer.reduceLeft (Interaction.partialState Interaction.probePair)).a01 =
    { re := 0, im := 12 / 25 } ∧
  Epistemology.evalAt 1 0 1 0 0
      (Observer.purity
        (Observer.reduceLeft (Interaction.partialState Interaction.probePair))) =
    { re := 1, im := 0 }

contract Universe.Interaction.point_partial_mid :
  Epistemology.evalAt Epistemology.pointC
      Epistemology.pointS 1 0 0
      (Observer.reduceLeft (Interaction.partialState Interaction.probePair)).a01 =
    { re := 0, im := 36 / 125 } ∧
  Epistemology.evalAt Epistemology.pointC Epistemology.pointS 1 0 0
      (Observer.purity
        (Observer.reduceLeft (Interaction.partialState Interaction.probePair))) =
    { re := 11017 / 15625, im := 0 }

contract Universe.Interaction.point_repeatable :
  Epistemology.evalAt Epistemology.pointC
      Epistemology.pointS 1 0 0
      (Epistemology.specPoly Epistemology.keepX
        (Composition.marginalRight
            (Interaction.reread 0
              (Composition.applyMat Qubit.evolution Composition.ket0))).a0) =
    { re := 9 / 25, im := 0 } ∧
  Epistemology.evalAt Epistemology.pointC Epistemology.pointS 1 0 0
        (Epistemology.specPoly Epistemology.keepX
          (Composition.marginalRight
              (Interaction.reread 0
                (Composition.applyMat Qubit.evolution Composition.ket0))).a1) =
      0 ∧
    Epistemology.evalAt Epistemology.pointC Epistemology.pointS 1 0 0
          (Epistemology.specPoly Epistemology.keepX
            (Composition.marginalRight
                (Interaction.reread 1
                  (Composition.applyMat Qubit.evolution Composition.ket0))).a0) =
        0 ∧
      Epistemology.evalAt Epistemology.pointC Epistemology.pointS 1 0 0
          (Epistemology.specPoly Epistemology.keepX
            (Composition.marginalRight
                (Interaction.reread 1
                  (Composition.applyMat Qubit.evolution Composition.ket0))).a1) =
        { re := 16 / 25, im := 0 }

contract Universe.Interaction.repeatable :
  ∀ (ψ : Composition.Pair),
  (Dynamics.polySame (Composition.marginalRight (Interaction.reread 0 ψ)).a0
        (Composition.normPair
          (Composition.condition 0
            (Observer.applyCNOT (Composition.tensorPair ψ Composition.ket0)))) ∧
      Dynamics.polySame (Composition.marginalRight (Interaction.reread 0 ψ)).a1 []) ∧
    Dynamics.polySame (Composition.marginalRight (Interaction.reread 1 ψ)).a1
        (Composition.normPair
          (Composition.condition 1
            (Observer.applyCNOT (Composition.tensorPair ψ Composition.ket0)))) ∧
      Dynamics.polySame (Composition.marginalRight (Interaction.reread 1 ψ)).a0 []

contract Universe.Observer.chain_agree :
  ∀ (ψ : Composition.Pair),
  Composition.bornOct
      (Observer.cnot12
        (Observer.cnot01
          (Composition.tensorLeft (Composition.tensorPair ψ Composition.ket0)
            Composition.ket0))) =
    { a0 := Epistemology.columnBorn ψ.a0, a1 := [], a2 := [], a3 := [], a4 := [], a5 := [], a6 := [],
      a7 := Epistemology.columnBorn ψ.a1 }

contract Universe.Observer.chain_is_fanout :
  ∀ (ψ : Composition.Pair),
  Observer.cnot12
      (Observer.cnot01
        (Composition.tensorLeft (Composition.tensorPair ψ Composition.ket0)
          Composition.ket0)) =
    Observer.cnot02
      (Observer.cnot01
        (Composition.tensorLeft (Composition.tensorPair ψ Composition.ket0)
          Composition.ket0))

contract Universe.Observer.chain_pointers :
  ∀ (ψ : Composition.Pair),
  Observer.cnot12
      (Observer.cnot01
        (Composition.tensorLeft (Composition.tensorPair ψ Composition.ket0)
          Composition.ket0)) =
    { a0 := ψ.a0, a1 := [], a2 := [], a3 := [], a4 := [], a5 := [], a6 := [], a7 := ψ.a1 }

contract Universe.Observer.cnot12_involutive :
  ∀ (v : Composition.Oct),
  Observer.cnot12 (Observer.cnot12 v) = v

contract Universe.Observer.cnot_involutive :
  ∀ (v : Composition.Quad),
  Observer.applyCNOT (Observer.applyCNOT v) = v

contract Universe.Observer.cnot_norm :
  ∀ (v : Composition.Quad),
  Dynamics.polySame (Observer.quadNorm (Observer.applyCNOT v)) (Observer.quadNorm v)

contract Universe.Observer.coherence_before :
  ∀ (ψ : Composition.Pair),
  Dynamics.polySame
    (Observer.reduceLeft (Composition.tensorPair ψ Composition.ket0)).a01
    (Dynamics.pmul ψ.a0 (Dynamics.conjP ψ.a1))

contract Universe.Observer.copy_irreversible :
  ∀ (ψ : Composition.Pair),
  Observer.cnot01
        (Observer.cnot12
          (Observer.cnot01
            (Composition.tensorLeft (Composition.tensorPair ψ Composition.ket0)
              Composition.ket0))) =
      { a0 := ψ.a0, a1 := [], a2 := [], a3 := [], a4 := [], a5 := ψ.a1, a6 := [], a7 := [] } ∧
    Dynamics.polySame
        (Observer.reduceSystem
            (Observer.cnot01
              (Observer.cnot12
                (Observer.cnot01
                  (Composition.tensorLeft (Composition.tensorPair ψ Composition.ket0)
                    Composition.ket0))))).a01
        [] ∧
      Dynamics.polySame
          (Observer.reduceSystem
              (Observer.cnot01
                (Observer.cnot12
                  (Observer.cnot01
                    (Composition.tensorLeft (Composition.tensorPair ψ Composition.ket0)
                      Composition.ket0))))).a10
          [] ∧
        Composition.pairSame
          {
            a0 :=
              (Observer.reduceSystem
                  (Observer.cnot01
                    (Observer.cnot12
                      (Observer.cnot01
                        (Composition.tensorLeft (Composition.tensorPair ψ Composition.ket0)
                          Composition.ket0))))).a00,
            a1 :=
              (Observer.reduceSystem
                  (Observer.cnot01
                    (Observer.cnot12
                      (Observer.cnot01
                        (Composition.tensorLeft (Composition.tensorPair ψ Composition.ket0)
                          Composition.ket0))))).a11 }
          (Composition.bornPair ψ)

contract Universe.Observer.decoherence :
  ∀ (ψ : Composition.Pair),
  Dynamics.polySame
      (Observer.reduceLeft
          (Observer.applyCNOT (Composition.tensorPair ψ Composition.ket0))).a01
      [] ∧
    Dynamics.polySame
        (Observer.reduceLeft
            (Observer.applyCNOT (Composition.tensorPair ψ Composition.ket0))).a10
        [] ∧
      Composition.pairSame
        {
          a0 :=
            (Observer.reduceLeft
                (Observer.applyCNOT (Composition.tensorPair ψ Composition.ket0))).a00,
          a1 :=
            (Observer.reduceLeft
                (Observer.applyCNOT (Composition.tensorPair ψ Composition.ket0))).a11 }
        (Composition.bornPair ψ)

contract Universe.Observer.entangled_det :
  ∀ (ψ : Composition.Pair),
  Dynamics.polySame
    (Observer.quadDet
      (Observer.applyCNOT (Composition.tensorPair ψ Composition.ket0)))
    (Dynamics.pmul ψ.a0 ψ.a1)

contract Universe.Observer.friend_undone :
  ∀ (ψ : Composition.Pair),
  Observer.cnot01
        (Observer.cnot01
          (Composition.tensorLeft (Composition.tensorPair ψ Composition.ket0)
            Composition.ket0)) =
      Composition.tensorLeft (Composition.tensorPair ψ Composition.ket0)
        Composition.ket0 ∧
    Dynamics.polySame
      (Observer.reduceSystem
          (Observer.cnot01
            (Observer.cnot01
              (Composition.tensorLeft (Composition.tensorPair ψ Composition.ket0)
                Composition.ket0)))).a01
      (Dynamics.pmul ψ.a0 (Dynamics.conjP ψ.a1))

contract Universe.Observer.no_signalling_any_0 :
  ∀ (v : Composition.Quad),
  Dynamics.inIdeal
    (Dynamics.psub
      (Composition.marginalLeft (Composition.applyIU Qubit.evolution v)).a0
      (Composition.marginalLeft v).a0)

contract Universe.Observer.no_signalling_any_1 :
  ∀ (v : Composition.Quad),
  Dynamics.inIdeal
    (Dynamics.psub
      (Composition.marginalLeft (Composition.applyIU Qubit.evolution v)).a1
      (Composition.marginalLeft v).a1)

contract Universe.Observer.no_signalling_friend :
  ∀ (v : Composition.Oct),
  Dynamics.inIdeal
      (Dynamics.psub
        (Observer.reduceSystem (Observer.applyIUI Qubit.evolution v)).a00
        (Observer.reduceSystem v).a00) ∧
    Dynamics.inIdeal
      (Dynamics.psub
        (Observer.reduceSystem (Observer.applyIUI Qubit.evolution v)).a11
        (Observer.reduceSystem v).a11)

contract Universe.Observer.no_signalling_gen_0 :
  Dynamics.inIdeal
  (Dynamics.psub
    (Composition.marginalLeft
        (Composition.applyIU Qubit.evolution Composition.genericQuad)).a0
    (Composition.marginalLeft Composition.genericQuad).a0)

contract Universe.Observer.no_signalling_gen_1 :
  Dynamics.inIdeal
  (Dynamics.psub
    (Composition.marginalLeft
        (Composition.applyIU Qubit.evolution Composition.genericQuad)).a1
    (Composition.marginalLeft Composition.genericQuad).a1)

contract Universe.Observer.no_signalling_wigner :
  ∀ (v : Composition.Oct),
  Dynamics.inIdeal
      (Dynamics.psub
        (Observer.reduceSystem (Observer.applyIIU Qubit.evolution v)).a00
        (Observer.reduceSystem v).a00) ∧
    Dynamics.inIdeal
      (Dynamics.psub
        (Observer.reduceSystem (Observer.applyIIU Qubit.evolution v)).a11
        (Observer.reduceSystem v).a11)

contract Universe.Observer.observers_agree :
  ∀ (ψ : Composition.Pair),
  Composition.bornOct
      (Observer.cnot02
        (Observer.cnot01
          (Composition.tensorLeft (Composition.tensorPair ψ Composition.ket0)
            Composition.ket0))) =
    { a0 := Epistemology.columnBorn ψ.a0, a1 := [], a2 := [], a3 := [], a4 := [], a5 := [], a6 := [],
      a7 := Epistemology.columnBorn ψ.a1 }

contract Universe.Observer.observers_agree_right :
  ∀ (ψ : Composition.Pair),
  Composition.bornOct
      (Observer.cnot02
        (Observer.cnot01
          (Composition.tensorRight ψ
            (Composition.tensorPair Composition.ket0 Composition.ket0)))) =
    { a0 := Epistemology.columnBorn ψ.a0, a1 := [], a2 := [], a3 := [], a4 := [], a5 := [], a6 := [],
      a7 := Epistemology.columnBorn ψ.a1 }

contract Universe.Observer.order_irrelevant :
  ∀ (ψ : Composition.Pair),
  Observer.cnot01
      (Observer.cnot02
        (Composition.tensorLeft (Composition.tensorPair ψ Composition.ket0)
          Composition.ket0)) =
    Observer.cnot02
      (Observer.cnot01
        (Composition.tensorLeft (Composition.tensorPair ψ Composition.ket0)
          Composition.ket0))

contract Universe.Observer.order_irrelevant_right :
  ∀ (ψ : Composition.Pair),
  Observer.cnot01
      (Observer.cnot02
        (Composition.tensorRight ψ
          (Composition.tensorPair Composition.ket0 Composition.ket0))) =
    Observer.cnot02
      (Observer.cnot01
        (Composition.tensorRight ψ
          (Composition.tensorPair Composition.ket0 Composition.ket0)))

contract Universe.Observer.point_copied :
  Epistemology.evalAt Epistemology.pointC Epistemology.pointS
      1 0 0
      (Observer.reduceSystem
          (Observer.cnot01
            (Observer.cnot12
              (Observer.cnot01
                (Composition.tensorLeft
                  (Composition.tensorPair
                    (Composition.applyMat Qubit.evolution Composition.ket0)
                    Composition.ket0)
                  Composition.ket0))))).a01 =
    0 ∧
  Epistemology.evalAt Epistemology.pointC Epistemology.pointS 1 0 0
        (Observer.purity
          (Observer.reduceSystem
            (Observer.cnot01
              (Observer.cnot12
                (Observer.cnot01
                  (Composition.tensorLeft
                    (Composition.tensorPair
                      (Composition.applyMat Qubit.evolution Composition.ket0)
                      Composition.ket0)
                    Composition.ket0)))))) =
      { re := 337 / 625, im := 0 } ∧
    Epistemology.evalAt Epistemology.pointC Epistemology.pointS 1 0 0
          (Observer.marginalWigner
              (Observer.cnot01
                (Observer.cnot12
                  (Observer.cnot01
                    (Composition.tensorLeft
                      (Composition.tensorPair
                        (Composition.applyMat Qubit.evolution Composition.ket0)
                        Composition.ket0)
                      Composition.ket0))))).a0 =
        { re := 9 / 25, im := 0 } ∧
      Epistemology.evalAt Epistemology.pointC Epistemology.pointS 1 0 0
          (Observer.marginalWigner
              (Observer.cnot01
                (Observer.cnot12
                  (Observer.cnot01
                    (Composition.tensorLeft
                      (Composition.tensorPair
                        (Composition.applyMat Qubit.evolution Composition.ket0)
                        Composition.ket0)
                      Composition.ket0))))).a1 =
        { re := 16 / 25, im := 0 }

contract Universe.Observer.point_entangled :
  Epistemology.evalAt Epistemology.pointC
    Epistemology.pointS 1 0 0
    (Epistemology.specPoly Epistemology.keepX
      (Observer.quadDet
        (Observer.applyCNOT
          (Composition.tensorPair
            (Composition.applyMat Qubit.evolution Composition.ket0)
            Composition.ket0)))) =
  { re := 0, im := -(12 / 25) }

contract Universe.Observer.point_not_product :
  ¬∃ x0 x1 y0 y1,
    x0 * y0 = Observer.pointAlpha ∧ x0 * y1 = 0 ∧ x1 * y0 = 0 ∧ x1 * y1 = Observer.pointBeta

contract Universe.Observer.point_purity :
  Epistemology.evalAt Epistemology.pointC Epistemology.pointS
      1 0 0
      (Observer.purity
        (Observer.reduceLeft
          (Observer.applyCNOT
            (Composition.tensorPair
              (Composition.applyMat Qubit.evolution Composition.ket0)
              Composition.ket0)))) =
    { re := 337 / 625, im := 0 } ∧
  (337 : Rat) / 625 < 1

contract Universe.Observer.point_undone :
  Epistemology.evalAt Epistemology.pointC Epistemology.pointS
      1 0 0
      (Observer.reduceSystem
          (Observer.cnot01
            (Observer.cnot01
              (Composition.tensorLeft
                (Composition.tensorPair
                  (Composition.applyMat Qubit.evolution Composition.ket0)
                  Composition.ket0)
                Composition.ket0)))).a01 =
    { re := 0, im := 12 / 25 } ∧
  Epistemology.evalAt Epistemology.pointC Epistemology.pointS 1 0 0
      (Observer.purity
        (Observer.reduceSystem
          (Observer.cnot01
            (Observer.cnot01
              (Composition.tensorLeft
                (Composition.tensorPair
                  (Composition.applyMat Qubit.evolution Composition.ket0)
                  Composition.ket0)
                Composition.ket0))))) =
    { re := 1, im := 0 }

contract Universe.Observer.pointer_born :
  ∀ (ψ : Composition.Pair),
  Dynamics.polySame
      (Observer.reduceRight
          (Observer.applyCNOT
            (Composition.tensorPair (Composition.applyMat Qubit.evolution ψ)
              Composition.ket0))).a01
      [] ∧
    Dynamics.polySame
        (Observer.reduceRight
            (Observer.applyCNOT
              (Composition.tensorPair (Composition.applyMat Qubit.evolution ψ)
                Composition.ket0))).a10
        [] ∧
      Composition.pairSame
        {
          a0 :=
            (Observer.reduceRight
                (Observer.applyCNOT
                  (Composition.tensorPair (Composition.applyMat Qubit.evolution ψ)
                    Composition.ket0))).a00,
          a1 :=
            (Observer.reduceRight
                (Observer.applyCNOT
                  (Composition.tensorPair (Composition.applyMat Qubit.evolution ψ)
                    Composition.ket0))).a11 }
        (Composition.bornPair (Composition.applyMat Qubit.evolution ψ))

contract Universe.Observer.product_det :
  ∀ (ψ φ : Composition.Pair),
  Dynamics.polySame (Observer.quadDet (Composition.tensorPair ψ φ)) []

contract Universe.Observer.reduceSystem_product :
  ∀ (ψ : Composition.Pair),
  Dynamics.matSame
    (Observer.reduceSystem
      (Composition.tensorLeft (Composition.tensorPair ψ Composition.ket0)
        Composition.ket0))
    (Composition.outer ψ)

contract Universe.Observer.two_pointers :
  ∀ (ψ : Composition.Pair),
  Observer.cnot02
      (Observer.cnot01
        (Composition.tensorLeft (Composition.tensorPair ψ Composition.ket0)
          Composition.ket0)) =
    { a0 := ψ.a0, a1 := [], a2 := [], a3 := [], a4 := [], a5 := [], a6 := [], a7 := ψ.a1 }

contract Universe.Observer.two_pointers_right :
  ∀ (ψ : Composition.Pair),
  Observer.cnot02
      (Observer.cnot01
        (Composition.tensorRight ψ
          (Composition.tensorPair Composition.ket0 Composition.ket0))) =
    { a0 := ψ.a0, a1 := [], a2 := [], a3 := [], a4 := [], a5 := [], a6 := [], a7 := ψ.a1 }

contract Universe.Observer.wigner_keeps_record :
  ∀ (ψ : Composition.Pair),
  Composition.pairSame
    (Observer.marginalWigner
      (Observer.cnot01
        (Observer.cnot12
          (Observer.cnot01
            (Composition.tensorLeft (Composition.tensorPair ψ Composition.ket0)
              Composition.ket0)))))
    (Composition.bornPair ψ)

contract Universe.Ontology.tensorIndexAssoc :
  ∀ (i j k nb nc : Nat), (i * nb + j) * nc + k = i * (nb * nc) + (j * nc + k)

contract Universe.Qubit.evolution_det :
  Dynamics.inIdeal
  (Dynamics.psub (Qubit.detEntry Qubit.evolution)
    (Quotient.single 1 Quotient.Mono.one))

contract Universe.Qubit.evolution_norm :
  ∀ (α β : Quotient.Poly),
  Dynamics.inIdeal
    (Dynamics.psub
      (Qubit.sandwich
        (Dynamics.matMul (Dynamics.matDagger Qubit.evolution) Qubit.evolution) α β)
      (Qubit.normAmp α β))

contract Universe.Qubit.evolution_unitary :
  Dynamics.matRel
  (Dynamics.matMul (Dynamics.matDagger Qubit.evolution) Qubit.evolution)
  Dynamics.matOne

contract Universe.Qubit.evolution_unitary_rev :
  Dynamics.matRel
  (Dynamics.matMul Qubit.evolution (Dynamics.matDagger Qubit.evolution))
  Dynamics.matOne

contract Universe.Qubit.hamiltonian_cube :
  Dynamics.qubitDyn.mul
    (Dynamics.qubitDyn.mul Qubit.HQ Qubit.HQ) Qubit.HQ =
  Qubit.HQ

contract Universe.Qubit.hamiltonian_dagger :
  Dynamics.matDagger Qubit.hamiltonian = Qubit.hamiltonian

contract Universe.Qubit.hamiltonian_fourth :
  Dynamics.qubitDyn.mul
    (Dynamics.qubitDyn.mul Qubit.HQ Qubit.HQ)
    (Dynamics.qubitDyn.mul Qubit.HQ Qubit.HQ) =
  Dynamics.qubitDyn.one

contract Universe.Qubit.hamiltonian_sq :
  Dynamics.matRel
  (Dynamics.matMul Qubit.hamiltonian Qubit.hamiltonian) Dynamics.matOne

contract Universe.Qubit.pauli_product :
  ∀ (x y z x' y' z' : Quotient.Poly),
  Dynamics.matSame (Dynamics.matMul (Qubit.axisMat x y z) (Qubit.axisMat x' y' z'))
    (Qubit.lin (Qubit.dot { x := x, y := y, z := z } { x := x', y := y', z := z' })
      (Quotient.single Ring.Gauss.i Quotient.Mono.one)
      (Qubit.axisMat (Qubit.cross { x := x, y := y, z := z } { x := x', y := y', z := z' }).x
        (Qubit.cross { x := x, y := y, z := z } { x := x', y := y', z := z' }).y
        (Qubit.cross { x := x, y := y, z := z } { x := x', y := y', z := z' }).z))

contract Universe.Qubits.applyAt_comm :
  ∀ {n : Nat} (a b : Fin n),
  a ≠ b →
    ∀ (U V : Dynamics.Mat) (v : Qubits.QState n),
      Qubits.qstateSame (Qubits.applyAt a U (Qubits.applyAt b V v))
        (Qubits.applyAt b V (Qubits.applyAt a U v))

contract Universe.Qubits.fanout_agree :
  ∀ {n : Nat} (a b : Fin n),
  a ≠ b → ∀ (ψ : Composition.Pair), Qubits.disagreeBorn (↑a) (↑b) (Qubits.fanout ψ : Qubits.QState n) = []

contract Universe.Qubits.fanout_decoherence :
  ∀ {n : Nat} (ψ : Composition.Pair),
  Qubits.reduceAt ⟨0, Nat.succ_pos (n + 1)⟩ (Qubits.fanout ψ) =
    { a00 := (Composition.bornPair ψ).a0, a01 := [], a10 := [], a11 := (Composition.bornPair ψ).a1 }

contract Universe.Qubits.fanout_ghz :
  ∀ (ψ : Composition.Pair) {n : Nat},
  (Qubits.fanout ψ : Qubits.QState n) = Qubits.ghz ψ

contract Universe.Qubits.no_signalling_at :
  ∀ {n : Nat} (a b : Fin n),
  a ≠ b →
    ∀ (v : Qubits.QState n),
      Dynamics.inIdeal
          (Dynamics.psub
            (Qubits.marginalAt a (Qubits.applyAt b Qubit.evolution v)).a0
            (Qubits.marginalAt a v).a0) ∧
        Dynamics.inIdeal
          (Dynamics.psub
            (Qubits.marginalAt a (Qubits.applyAt b Qubit.evolution v)).a1
            (Qubits.marginalAt a v).a1)

contract Universe.Qubits.norm_applyAt :
  ∀ {n : Nat} (k : Fin n) (v : Qubits.QState n),
  Dynamics.inIdeal
    (Dynamics.psub (Qubits.normQ (Qubits.applyAt k Qubit.evolution v))
      (Qubits.normQ v))

contract Universe.Qubits.reduceAt_diag :
  ∀ {n : Nat} (k : Fin n) (v : Qubits.QState n),
  { a0 := (Qubits.reduceAt k v).a00, a1 := (Qubits.reduceAt k v).a11 } =
    Qubits.marginalAt k v

contract Universe.Qubits.reduceAt_product :
  ∀ (ψ : Composition.Pair) {n : Nat} (k : Fin (n + 1))
  (rest : Qubits.QState n),
  Dynamics.matSame (Qubits.reduceAt k (Qubits.embedAt ψ k rest))
    (Dynamics.matScale (Qubits.normQ rest) (Composition.outer ψ))

contract Universe.Quotient.reduce_sound :
  ∀ (p : Quotient.Poly) (t : Quotient.Mono),
  Quotient.coeffOf p t = Quotient.coeffOf (Quotient.assemble (Quotient.reduce p)) t

contract Universe.Ring.Gauss.one_add_i_mul_one_sub_i :
  (1 + Ring.Gauss.i) * (1 - Ring.Gauss.i) = 2

contract Universe.Series.expCoeff_idem :
  ∀ {M : Type} (D : Series.Dyn M) (a : M),
  D.mul (D.mul a a) a = a → ∀ (n : Nat), Series.expSeries D a n = Series.closedIdem D a n

contract Universe.Symmetry.axes_norm_free :
  Dynamics.polySame
  (Dynamics.pmul Symmetry.axesA Symmetry.axesA ++
    Qubit.dot Symmetry.axesB Symmetry.axesB)
  (Dynamics.pmul Symmetry.radiusN Symmetry.radiusM)

contract Universe.Symmetry.compose_axes_norm :
  Symmetry.inIdeal4
  (Dynamics.psub
    (Dynamics.pmul Symmetry.axesA Symmetry.axesA ++
      Qubit.dot Symmetry.axesB Symmetry.axesB)
    (Quotient.single 1 Quotient.Mono.one))

contract Universe.Symmetry.compose_circle :
  Symmetry.inIdealCircle
  (Dynamics.psub
    (Dynamics.pmul Symmetry.angleC Symmetry.angleC ++
      Dynamics.pmul Symmetry.angleS Symmetry.angleS)
    (Quotient.single 1 Quotient.Mono.one))

contract Universe.Symmetry.conj_born :
  ∀ (V : Dynamics.Mat) (ψ : Composition.Pair),
  Dynamics.matSame (Dynamics.matMul (Dynamics.matDagger V) V) Dynamics.matOne →
    Dynamics.polySame
        (Epistemology.columnBorn
          (Symmetry.braket (Symmetry.matColumn V 0) (Composition.applyMat V ψ)))
        (Epistemology.columnBorn ψ.a0) ∧
      Dynamics.polySame
        (Epistemology.columnBorn
          (Symmetry.braket (Symmetry.matColumn V 1) (Composition.applyMat V ψ)))
        (Epistemology.columnBorn ψ.a1)

contract Universe.Symmetry.conj_born_law :
  ∀ (ψ : Composition.Pair),
  Dynamics.inIdeal
      (Dynamics.psub
        (Epistemology.columnBorn
          (Symmetry.braket (Symmetry.matColumn Qubit.evolution 0)
            (Composition.applyMat Qubit.evolution ψ)))
        (Epistemology.columnBorn ψ.a0)) ∧
    Dynamics.inIdeal
      (Dynamics.psub
        (Epistemology.columnBorn
          (Symmetry.braket (Symmetry.matColumn Qubit.evolution 1)
            (Composition.applyMat Qubit.evolution ψ)))
        (Epistemology.columnBorn ψ.a1))

contract Universe.Symmetry.conj_born_rel :
  ∀ (V : Dynamics.Mat) (ψ : Composition.Pair),
  Dynamics.matRel (Dynamics.matMul (Dynamics.matDagger V) V) Dynamics.matOne →
    Dynamics.inIdeal
        (Dynamics.psub
          (Epistemology.columnBorn
            (Symmetry.braket (Symmetry.matColumn V 0) (Composition.applyMat V ψ)))
          (Epistemology.columnBorn ψ.a0)) ∧
      Dynamics.inIdeal
        (Dynamics.psub
          (Epistemology.columnBorn
            (Symmetry.braket (Symmetry.matColumn V 1) (Composition.applyMat V ψ)))
          (Epistemology.columnBorn ψ.a1))

contract Universe.Symmetry.conj_evolution :
  ∀ (V U : Dynamics.Mat) (ψ : Composition.Pair),
  Dynamics.matSame (Dynamics.matMul (Dynamics.matDagger V) V) Dynamics.matOne →
    Composition.pairSame (Composition.applyMat V (Composition.applyMat U ψ))
      (Composition.applyMat
        (Dynamics.matMul (Dynamics.matMul V U) (Dynamics.matDagger V))
        (Composition.applyMat V ψ))

contract Universe.Symmetry.conj_evolution_law :
  ∀ (U : Dynamics.Mat) (ψ : Composition.Pair),
  Composition.pairRel
    (Composition.applyMat Qubit.evolution (Composition.applyMat U ψ))
    (Composition.applyMat
      (Dynamics.matMul (Dynamics.matMul Qubit.evolution U)
        (Dynamics.matDagger Qubit.evolution))
      (Composition.applyMat Qubit.evolution ψ))

contract Universe.Symmetry.conj_evolution_rel :
  ∀ (V U : Dynamics.Mat) (ψ : Composition.Pair),
  Dynamics.matRel (Dynamics.matMul (Dynamics.matDagger V) V) Dynamics.matOne →
    Composition.pairRel (Composition.applyMat V (Composition.applyMat U ψ))
      (Composition.applyMat
        (Dynamics.matMul (Dynamics.matMul V U) (Dynamics.matDagger V))
        (Composition.applyMat V ψ))

contract Universe.Symmetry.conj_inverse :
  ∀ (V : Dynamics.Mat) (φ : Composition.Pair),
  Dynamics.matSame (Dynamics.matMul V (Dynamics.matDagger V)) Dynamics.matOne →
    Composition.pairSame
      (Composition.applyMat V (Composition.applyMat (Dynamics.matDagger V) φ)) φ

contract Universe.Symmetry.energy_conserved :
  ∀ (α β : Quotient.Poly),
  Dynamics.inIdeal
    (Dynamics.psub
      (Qubit.sandwich Qubit.hamiltonian
        (Composition.applyMat Qubit.evolution { a0 := α, a1 := β }).a0
        (Composition.applyMat Qubit.evolution { a0 := α, a1 := β }).a1)
      (Qubit.sandwich Qubit.hamiltonian α β))

contract Universe.Symmetry.evolution_commutes_hamiltonian :
  Dynamics.matSame
  (Dynamics.matMul Qubit.evolution Qubit.hamiltonian)
  (Dynamics.matMul Qubit.hamiltonian Qubit.evolution)

contract Universe.Symmetry.evolution_compose :
  Symmetry.matRelN
  (Dynamics.matMul Qubit.evolution Symmetry.evolution2) Symmetry.evolutionAdd

contract Universe.Symmetry.evolution_compose_axes :
  Dynamics.matSame
  (Dynamics.matMul Qubit.evolution Symmetry.evolutionM)
  (Qubit.lin Symmetry.axesA
    (Quotient.single (-Ring.Gauss.i) Quotient.Mono.one)
    (Qubit.axisMat Symmetry.axesB.x Symmetry.axesB.y Symmetry.axesB.z))

contract Universe.Symmetry.point_axes :
  Evaluation.evalAt3 Epistemology.pointC Epistemology.pointS 1 0
      0 Epistemology.pointC Epistemology.pointS 0 0 1 Symmetry.axesA =
    { re := 9 / 25, im := 0 } ∧
  Evaluation.evalAt3 Epistemology.pointC Epistemology.pointS 1 0 0
        Epistemology.pointC Epistemology.pointS 0 0 1 Symmetry.axesB.x =
      { re := 12 / 25, im := 0 } ∧
    Evaluation.evalAt3 Epistemology.pointC Epistemology.pointS 1 0 0
          Epistemology.pointC Epistemology.pointS 0 0 1 Symmetry.axesB.y =
        { re := -16 / 25, im := 0 } ∧
      Evaluation.evalAt3 Epistemology.pointC Epistemology.pointS 1 0 0
            Epistemology.pointC Epistemology.pointS 0 0 1 Symmetry.axesB.z =
          { re := 12 / 25, im := 0 } ∧
        Evaluation.evalAt3 Epistemology.pointC Epistemology.pointS 1 0 0
              Epistemology.pointC Epistemology.pointS 0 0 1
              (Composition.applyMat
                  (Dynamics.matMul Qubit.evolution Symmetry.evolutionM)
                  Composition.ket0).a0 =
            { re := 9 / 25, im := -12 / 25 } ∧
          Evaluation.evalAt3 Epistemology.pointC Epistemology.pointS 1 0 0
              Epistemology.pointC Epistemology.pointS 0 0 1
              (Composition.applyMat
                  (Dynamics.matMul Qubit.evolution Symmetry.evolutionM)
                  Composition.ket0).a1 =
            { re := -16 / 25, im := -12 / 25 }

contract Universe.Symmetry.point_compose :
  Evaluation.evalAt2 Epistemology.pointC Epistemology.pointS
      1 0 0 Epistemology.pointC Epistemology.pointS Symmetry.angleC =
    { re := -7 / 25, im := 0 } ∧
  Evaluation.evalAt2 Epistemology.pointC Epistemology.pointS 1 0 0
        Epistemology.pointC Epistemology.pointS Symmetry.angleS =
      { re := 24 / 25, im := 0 } ∧
    Evaluation.evalAt2 Epistemology.pointC Epistemology.pointS 1 0 0
          Epistemology.pointC Epistemology.pointS
          (Composition.applyMat
              (Dynamics.matMul Qubit.evolution Symmetry.evolution2)
              Composition.ket0).a0 =
        { re := -7 / 25, im := 0 } ∧
      Evaluation.evalAt2 Epistemology.pointC Epistemology.pointS 1 0 0
          Epistemology.pointC Epistemology.pointS
          (Composition.applyMat
              (Dynamics.matMul Qubit.evolution Symmetry.evolution2)
              Composition.ket0).a1 =
        { re := 0, im := -24 / 25 }

contract Universe.Symmetry.point_conj_born :
  Epistemology.evalAt Epistemology.pointC
      Epistemology.pointS 1 0 0
      (Epistemology.columnBorn
        (Symmetry.braket (Symmetry.matColumn Symmetry.pointBasis 0)
          (Composition.applyMat Symmetry.pointBasis Composition.ket0))) =
    1 ∧
  Epistemology.evalAt Epistemology.pointC Epistemology.pointS 1 0 0
      (Epistemology.columnBorn
        (Symmetry.braket (Symmetry.matColumn Symmetry.pointBasis 1)
          (Composition.applyMat Symmetry.pointBasis Composition.ket0))) =
    0

contract Universe.Symmetry.point_conj_evolution :
  Epistemology.evalAt Epistemology.pointC
      Epistemology.pointS 1 0 0
      (Composition.applyMat Symmetry.pointBasis
          (Composition.applyMat Qubit.evolution Composition.ket0)).a0 =
    { re := -7 / 25, im := 0 } ∧
  Epistemology.evalAt Epistemology.pointC Epistemology.pointS 1 0 0
        (Composition.applyMat Symmetry.pointBasis
            (Composition.applyMat Qubit.evolution Composition.ket0)).a1 =
      { re := 0, im := -24 / 25 } ∧
    Epistemology.evalAt Epistemology.pointC Epistemology.pointS 1 0 0
          (Composition.applyMat
              (Dynamics.matMul (Dynamics.matMul Symmetry.pointBasis Qubit.evolution)
                (Dynamics.matDagger Symmetry.pointBasis))
              (Composition.applyMat Symmetry.pointBasis Composition.ket0)).a0 =
        { re := -7 / 25, im := 0 } ∧
      Epistemology.evalAt Epistemology.pointC Epistemology.pointS 1 0 0
          (Composition.applyMat
              (Dynamics.matMul (Dynamics.matMul Symmetry.pointBasis Qubit.evolution)
                (Dynamics.matDagger Symmetry.pointBasis))
              (Composition.applyMat Symmetry.pointBasis Composition.ket0)).a1 =
        { re := 0, im := -24 / 25 }

contract Universe.Symmetry.point_energy_x :
  Epistemology.evalAt Epistemology.pointC
      Epistemology.pointS 1 0 0
      (Qubit.sandwich Qubit.hamiltonian Composition.ket0.a0 Composition.ket0.a1) =
    0 ∧
  Epistemology.evalAt Epistemology.pointC Epistemology.pointS 1 0 0
      (Qubit.sandwich Qubit.hamiltonian
        (Composition.applyMat Qubit.evolution Composition.ket0).a0
        (Composition.applyMat Qubit.evolution Composition.ket0).a1) =
    0

contract Universe.Symmetry.point_energy_z :
  Epistemology.evalAt Epistemology.pointC
      Epistemology.pointS 0 0 1
      (Qubit.sandwich Qubit.hamiltonian Composition.ket0.a0 Composition.ket0.a1) =
    1 ∧
  Epistemology.evalAt Epistemology.pointC Epistemology.pointS 0 0 1
      (Qubit.sandwich Qubit.hamiltonian
        (Composition.applyMat Qubit.evolution Composition.ket0).a0
        (Composition.applyMat Qubit.evolution Composition.ket0).a1) =
    1

contract Universe.Symmetry.rotations_noncommute :
  Evaluation.evalAt3 Epistemology.pointC
      Epistemology.pointS 1 0 0 Epistemology.pointC Epistemology.pointS 0 0 1
      (Composition.applyMat (Dynamics.matMul Symmetry.evolutionM Qubit.evolution)
          Composition.ket0).a0 =
    { re := 9 / 25, im := -12 / 25 } ∧
  Evaluation.evalAt3 Epistemology.pointC Epistemology.pointS 1 0 0
        Epistemology.pointC Epistemology.pointS 0 0 1
        (Composition.applyMat (Dynamics.matMul Symmetry.evolutionM Qubit.evolution)
            Composition.ket0).a1 =
      { re := 16 / 25, im := -12 / 25 } ∧
    Evaluation.evalAt3 Epistemology.pointC Epistemology.pointS 1 0 0
          Epistemology.pointC Epistemology.pointS 0 0 1
          (Composition.applyMat
              (Dynamics.matMul Qubit.evolution Symmetry.evolutionM)
              Composition.ket0).a1 ≠
        Evaluation.evalAt3 Epistemology.pointC Epistemology.pointS 1 0 0
          Epistemology.pointC Epistemology.pointS 0 0 1
          (Composition.applyMat
              (Dynamics.matMul Symmetry.evolutionM Qubit.evolution)
              Composition.ket0).a1 ∧
      Evaluation.evalAt3 Epistemology.pointC Epistemology.pointS 1 0 0
            Epistemology.pointC Epistemology.pointS 0 0 1
            (Epistemology.columnBorn
              (Composition.applyMat
                  (Dynamics.matMul Qubit.evolution Symmetry.evolutionM)
                  Composition.ket0).a0) =
          { re := 9 / 25, im := 0 } ∧
        Evaluation.evalAt3 Epistemology.pointC Epistemology.pointS 1 0 0
              Epistemology.pointC Epistemology.pointS 0 0 1
              (Epistemology.columnBorn
                (Composition.applyMat
                    (Dynamics.matMul Qubit.evolution Symmetry.evolutionM)
                    Composition.ket0).a1) =
            { re := 16 / 25, im := 0 } ∧
          Evaluation.evalAt3 Epistemology.pointC Epistemology.pointS 1 0 0
                Epistemology.pointC Epistemology.pointS 0 0 1
                (Epistemology.columnBorn
                  (Composition.applyMat
                      (Dynamics.matMul Symmetry.evolutionM Qubit.evolution)
                      Composition.ket0).a0) =
              { re := 9 / 25, im := 0 } ∧
            Evaluation.evalAt3 Epistemology.pointC Epistemology.pointS 1 0 0
                Epistemology.pointC Epistemology.pointS 0 0 1
                (Epistemology.columnBorn
                  (Composition.applyMat
                      (Dynamics.matMul Symmetry.evolutionM Qubit.evolution)
                      Composition.ket0).a1) =
              { re := 16 / 25, im := 0 }


contract Universe.ResearchPoints.visibility_point :
  ResearchPoints.visibility = 576/625 ∧
  ∀ W, RationalRecovery.Unitary (VisibilityBounds.act W) →
    LocalRecovery.normSq (RationalRecovery.signal VisibilityBounds.Example.u
      (VisibilityBounds.act W ∘ VisibilityBounds.Example.v)) ≤ ResearchPoints.visibility

contract Universe.ResearchPoints.readers_point :
  ResearchPoints.copiesLeft = 0 ∧ ResearchPoints.parityLeft = 1/2 ∧
    ResearchPoints.parityXor = 0

contract Universe.ResearchPoints.phase_point :
  ResearchPoints.phasePlus = Ring.Gauss.i ∧ ResearchPoints.phaseMinus = -Ring.Gauss.i

contract Universe.ResearchPoints.sample_point :
  ResearchPoints.sampleError = 2/5 ∧
    4*((1-ResearchPoints.sampleError)*(1-ResearchPoints.sampleError)) =
      LocalRecovery.normSq ResearchPoints.sampleGain *
        LocalRecovery.normSq ((1 : Ring.Gauss)-(-1))

contract Universe.ResearchPoints.joint_point :
  ResearchPoints.jointLeast = 63/625 ∧ ResearchPoints.jointLeast < 4*(9/25)*(9/25) ∧
  Interference.Normalized
    (FragmentBudget.view (LeastJointBound.near (82/31) (1/31)) FragmentBudget.blind) ∧
  Interference.total Interference.wrong
    (FragmentBudget.view (LeastJointBound.near (82/31) (1/31)) (FragmentBudget.reader 0)) =
      2*(9/25) ∧
  Interference.total Interference.wrong
    (FragmentBudget.view (LeastJointBound.near (82/31) (1/31)) (FragmentBudget.reader 1)) =
      2*(9/25) ∧
  ResearchPoints.jointNear = 63/625 - 18/600625 ∧ 62/625 < ResearchPoints.jointNear ∧
  ResearchPoints.jointNear < ResearchPoints.jointLeast ∧
  (∀ t, JointReaders.Upper ReaderIndependence.outcomes (LeastJointBound.law (9/25) 0 false)
    (LeastJointBound.law (9/25) (9/25) true) t ↔
      0 ≤ t ∧ ResearchPoints.jointLeast < t*t) ∧
  ∀ a b : Rat, a*a + b*b ≠ ResearchPoints.jointLeast

contract Universe.ResearchPoints.effects_point :
  EffectsGeneral.Valid ResearchPoints.effectsEffect ∧
  ResearchPoints.effectsResponse = 11/125 ∧
  (∀ f : EffectsGeneral.Herm → Rat, EffectsGeneral.Additive f →
    f EffectsGeneral.unit = 1 → f EffectsGeneral.up = 9/25 →
    f EffectsGeneral.xPlus = 1/2 → f EffectsGeneral.yPlus = 1/50 →
    f ResearchPoints.effectsEffect = ResearchPoints.effectsResponse) ∧
  EffectsGeneral.response 0 0 0 EffectsGeneral.unit =
    EffectsGeneral.response 0 1 0 EffectsGeneral.unit ∧
  EffectsGeneral.response 0 0 0 EffectsGeneral.up =
    EffectsGeneral.response 0 1 0 EffectsGeneral.up ∧
  EffectsGeneral.response 0 0 0 EffectsGeneral.xPlus =
    EffectsGeneral.response 0 1 0 EffectsGeneral.xPlus ∧
  ResearchPoints.effectsYZero = 1/2 ∧ ResearchPoints.effectsYOne = 1

contract Universe.ResearchPoints.optimum_point :
  VisibilityOptimum.frobenius VisibilityOptimum.exampleMatrix = 288/625 ∧
  VisibilityOptimum.detNorm VisibilityOptimum.exampleMatrix = (144/625) * (144/625) ∧
  RationalRecovery.Unitary (VisibilityBounds.act ResearchPoints.optimumGate) ∧
  ResearchPoints.optimumValue = 576/625 ∧
  ResearchPoints.optimumValue =
    VisibilityOptimum.frobenius VisibilityOptimum.exampleMatrix + 2 * (144/625) ∧
  ∀ W, RationalRecovery.Unitary (VisibilityBounds.act W) →
    VisibilityOptimum.visibilitySq W VisibilityOptimum.exampleMatrix ≤
      ResearchPoints.optimumValue

contract Universe.ResearchPoints.obstructed_point :
  VisibilityOptimum.frobenius VisibilityOptimum.obstructed = 3/8 ∧
  VisibilityOptimum.detNorm VisibilityOptimum.obstructed = (3/16) * (3/16) ∧
  RationalRecovery.Unitary (VisibilityBounds.act ResearchPoints.obstructedGate) ∧
  ResearchPoints.obstructedValue = 121/162 ∧ 37/50 < ResearchPoints.obstructedValue ∧
  (∀ W, RationalRecovery.Unitary (VisibilityBounds.act W) →
    VisibilityOptimum.visibilitySq W VisibilityOptimum.obstructed < 3/4) ∧
  ∀ q : Rat, q < 3/4 → ∃ W, RationalRecovery.Unitary (VisibilityBounds.act W) ∧
    q < VisibilityOptimum.visibilitySq W VisibilityOptimum.obstructed

contract Universe.ResearchPoints.triple_point :
  Interference.Normalized (FragmentBudget.view TripleReaders.witness FragmentBudget.blind) ∧
  ResearchPoints.tripleOverlap = 0 ∧
  Interference.total Interference.wrong
    (FragmentBudget.view TripleReaders.witness TripleReaders.parityReader) = 0 ∧
  ResearchPoints.tripleError = 9/25 ∧
  (∀ i, Interference.total Interference.wrong
    (FragmentBudget.view TripleReaders.witness (FragmentBudget.reader i)) =
      2 * ResearchPoints.tripleError) ∧
  (∀ branch w, TripleReaders.witnessMass branch w = TripleReaders.law (9/25) branch w) ∧
  ResearchPoints.tripleInformation = 1 ∧
  ReaderIndependence.Exact TripleReaders.words (TripleReaders.witnessMass false)
    (TripleReaders.witnessMass true) 0

contract Universe.ResearchPoints.decoder_point :
  ResearchPoints.decoderError = 1/5 ∧ ResearchPoints.decoderInformation = 9/25 ∧
  ResearchPoints.decoderVisibility = 16/25 ∧
  ResearchPoints.decoderVisibility =
    4 * ResearchPoints.decoderError * (1 - ResearchPoints.decoderError) ∧
  ResearchPoints.decoderVisibility = 1 - ResearchPoints.decoderInformation ∧
  (∀ b, LocalRecovery.normSq (ResearchPoints.decoderG b) ≤
    ResearchPoints.decoderP b * ResearchPoints.decoderQ b) ∧
  ∀ G : Bool → Ring.Gauss,
    (∀ b, LocalRecovery.normSq (G b) ≤
      ResearchPoints.decoderP b * ResearchPoints.decoderQ b) →
    LocalRecovery.normSq (Recoverability.total [false, true] G) ≤
      ResearchPoints.decoderVisibility

contract Universe.ResearchPoints.two_unequal_point :
  ResearchPoints.twoMixed = 16/81 ∧ ResearchPoints.twoMixed < 4*(2/9)*(5/18) ∧
  ResearchPoints.twoSpecular = 16/125 ∧
  ResearchPoints.twoSpecular < (8/25 + 2/25)*(8/25 + 2/25) ∧
  (∀ v : Rat, 0 ≤ v →
    ((∀ t u : Rat, 0 ≤ t → t ≤ 2/9 → 0 ≤ u → u ≤ 2/9 →
      ReaderIndependence.Lower ReaderIndependence.outcomes
        (TwoUnequalReaders.law (2/9) (5/18) t false)
        (TwoUnequalReaders.law (2/9) (5/18) u true) v) ↔
      v*v ≤ ResearchPoints.twoMixed)) ∧
  ∀ v : Rat, 0 ≤ v →
    ((∀ t u : Rat, 0 ≤ t → t ≤ 4/25 → 0 ≤ u → u ≤ 4/25 →
      ReaderIndependence.Lower ReaderIndependence.outcomes
        (TwoUnequalReaders.law (4/25) (1/5) t false)
        (TwoUnequalReaders.law (4/25) (1/5) u true) v) ↔
      v*v ≤ ResearchPoints.twoSpecular)

contract Universe.ResearchPoints.three_unequal_point :
  (∀ branch i, UnequalReaders.marginal (3/20) (1/4) (9/20) branch i =
    UnequalReaders.errors (3/20) (1/4) (9/20) i) ∧
  ReaderIndependence.Exact TripleReaders.words
    (UnequalReaders.law (3/20) (1/4) (9/20) false)
    (UnequalReaders.law (3/20) (1/4) (9/20) true) 0 ∧
  ResearchPoints.threeInformation = 1 ∧
  (∀ branch w, 0 ≤ ResearchPoints.threeLaw branch w) ∧
  (∀ branch, JointReaders.sum TripleReaders.words (ResearchPoints.threeLaw branch) = 1) ∧
  (∀ branch i, (JointReaders.sum TripleReaders.words fun w =>
    if TripleReaders.bit w i = branch then 0 else ResearchPoints.threeLaw branch w) =
      UnequalReaders.errors (3/20) (1/4) (9/20) i) ∧
  ResearchPoints.threeError = 1/10 ∧
  (∀ d : TripleReaders.Word → Bool, 2 * ResearchPoints.threeError ≤
    DecoderRobustness.wrongMass TripleReaders.words (ResearchPoints.threeLaw false)
      (ResearchPoints.threeLaw true) d) ∧
  ResearchPoints.threeAffinity = 9/25 ∧
  ReaderIndependence.Lower TripleReaders.words (ResearchPoints.threeLaw false)
    (ResearchPoints.threeLaw true) (3/5) ∧
  ∀ s : Rat, 0 ≤ s →
    ReaderIndependence.Lower TripleReaders.words (ResearchPoints.threeLaw false)
      (ResearchPoints.threeLaw true) s →
    s*s ≤ ResearchPoints.threeAffinity

contract Universe.ResearchPoints.shapley_point :
  ResearchPoints.shapleyCopies [true,true] = 49/625 ∧
  ResearchPoints.shapleyParity [true,true] = 49/625 ∧
  ResearchPoints.shapleyShare = 49/1250 ∧
  ShapleyReaders.shapley ResearchPoints.shapleyCopies [true,true] 1 =
    ResearchPoints.shapleyShare ∧
  ShapleyReaders.shapley ResearchPoints.shapleyParity [true,true] 0 =
    ResearchPoints.shapleyShare ∧
  ShapleyReaders.shapley ResearchPoints.shapleyParity [true,true] 1 =
    ResearchPoints.shapleyShare ∧
  ResearchPoints.shapleyRedundancy = -49/625 ∧ ResearchPoints.shapleySynergy = 49/625 ∧
  ResearchPoints.shapleySynergy = -ResearchPoints.shapleyRedundancy ∧
  ResearchPoints.shapleyTriple [true,true,true] = 1 ∧
  ResearchPoints.shapleyTripleDividend = 8677/10000 ∧
  ShapleyReaders.shapley ResearchPoints.shapleyTriple [true,true,true] 0 = 1/3 ∧
  ShapleyReaders.shapley ResearchPoints.shapleyTriple [true,true,true] 1 = 1/3 ∧
  ShapleyReaders.shapley ResearchPoints.shapleyTriple [true,true,true] 2 = 1/3

contract Universe.ResearchPoints.gain_point :
  ResearchPoints.gainRiskOne = 41/25 ∧ ResearchPoints.gainRiskTwo = 41/50 ∧
  ResearchPoints.gainRiskOne = 2 - LocalRecovery.normSq ResearchPoints.gainCoherence ∧
  2 * ResearchPoints.gainRiskTwo = 2 - LocalRecovery.normSq ResearchPoints.gainCoherence ∧
  ResearchPoints.gainCoherence * ⟨3/5, 4/5⟩ = ⟨9/25, 12/25⟩ ∧
  UnknownGain.amplitudeRisk ⟨9/25, 12/25⟩ 1 = ResearchPoints.gainRiskOne ∧
  UnknownGain.amplitudeRisk ⟨9/25, 12/25⟩ 2 = ResearchPoints.gainRiskTwo ∧
  ResearchPoints.gainSecond = 59/50 ∧
  ResearchPoints.gainSecond =
    LocalRecovery.normSq ResearchPoints.gainCoherence + ResearchPoints.gainRiskTwo ∧
  ResearchPoints.gainVisibility = 9/25 ∧
  ResearchPoints.gainVisibility = LocalRecovery.normSq ResearchPoints.gainCoherence ∧
  ∀ o ∈ ReaderIndependence.pairs (PhaseEstimator.outcomes 1) (PhaseEstimator.outcomes 1),
    LocalRecovery.normSq (UnknownGain.amplitude 1 o) = 2

contract Universe.ResearchPoints.noise_point :
  ResearchPoints.noisePhase = 9/25 ∧ ResearchPoints.noiseDepolarize = 16/25 ∧
  LocalRecovery.normSq (NoiseChannels.gain NoiseChannels.pauliX
    (NoiseChannels.bitFlip (9/25) NoiseChannels.cross)) = 1 ∧
  NoiseChannels.tr (NoiseChannels.bitFlip (9/25) NoiseChannels.cross) = 0 ∧
  ResearchPoints.noisePurified = 576/625 ∧
  ResearchPoints.noisePurified = 4 * (9/25) * (1 - 9/25) ∧
  (∀ G : Bool → Ring.Gauss,
    (∀ x, LocalRecovery.normSq (G x) ≤
      NoiseChannels.law (NoiseChannels.bitFlip (9/25) (NoiseChannels.copy false)) x *
        NoiseChannels.law (NoiseChannels.bitFlip (9/25) (NoiseChannels.copy true)) x) →
    LocalRecovery.normSq (Recoverability.total [false, true] G) ≤
      ResearchPoints.noisePurified) ∧
  ResearchPoints.noiseMajority = 7/250 ∧
  4 * ResearchPoints.noiseMajority * (1 - ResearchPoints.noiseMajority) = 1701/15625 ∧
  ∀ G : List Bool → Ring.Gauss,
    (∀ w, LocalRecovery.normSq (G w) ≤
      NoiseChannels.flipLaw (1/10) false 3 w * NoiseChannels.flipLaw (1/10) true 3 w) →
    LocalRecovery.normSq
      (Recoverability.total (ReaderIndependence.words [false, true] 3) G) ≤ 729/15625 ∧
      (729/15625 : Rat) < 1701/15625

contract Universe.ResearchPoints.qutrit_point :
  EffectsQutrit.Valid EffectsQutrit.flat ∧ ResearchPoints.qutritResponse = 13/81 ∧
  (∀ f : EffectsQutrit.Herm → Rat, EffectsQutrit.Additive f → f EffectsQutrit.unit = 1 →
    f EffectsQutrit.p0 = 1/9 → f EffectsQutrit.p1 = 4/9 → f EffectsQutrit.x01 = 5/18 →
    f EffectsQutrit.y01 = 1/2 → f EffectsQutrit.x02 = 1/2 → f EffectsQutrit.y02 = 5/18 →
    f EffectsQutrit.x12 = 4/9 → f EffectsQutrit.y12 = 0 →
    f EffectsQutrit.flat = ResearchPoints.qutritResponse ∧
      EffectsQutrit.density f = EffectsQutrit.sample) ∧
  EffectsQutrit.tr EffectsQutrit.mixed EffectsQutrit.unit =
    EffectsQutrit.tr EffectsQutrit.tilted EffectsQutrit.unit ∧
  EffectsQutrit.tr EffectsQutrit.mixed EffectsQutrit.p0 =
    EffectsQutrit.tr EffectsQutrit.tilted EffectsQutrit.p0 ∧
  EffectsQutrit.tr EffectsQutrit.mixed EffectsQutrit.p1 =
    EffectsQutrit.tr EffectsQutrit.tilted EffectsQutrit.p1 ∧
  EffectsQutrit.tr EffectsQutrit.mixed EffectsQutrit.x01 =
    EffectsQutrit.tr EffectsQutrit.tilted EffectsQutrit.x01 ∧
  EffectsQutrit.tr EffectsQutrit.mixed EffectsQutrit.y01 =
    EffectsQutrit.tr EffectsQutrit.tilted EffectsQutrit.y01 ∧
  EffectsQutrit.tr EffectsQutrit.mixed EffectsQutrit.x02 =
    EffectsQutrit.tr EffectsQutrit.tilted EffectsQutrit.x02 ∧
  EffectsQutrit.tr EffectsQutrit.mixed EffectsQutrit.y02 =
    EffectsQutrit.tr EffectsQutrit.tilted EffectsQutrit.y02 ∧
  EffectsQutrit.tr EffectsQutrit.mixed EffectsQutrit.x12 =
    EffectsQutrit.tr EffectsQutrit.tilted EffectsQutrit.x12 ∧
  ResearchPoints.qutritMixed = 1/3 ∧ ResearchPoints.qutritTilted = 0

/- General research result, not a certificate line. -/
example : ∀ {n : Nat} {f : VisibilityBounds.Matrix n → Rat},
    EffectsDimension.Additive f →
    (((∀ E, EffectsDimension.Valid E → 0 ≤ f E) ∧ f EffectsDimension.one = 1) ↔
      (EffectsState.PSD (EffectsDimension.density f) ∧
        EffectsDimension.tr (EffectsDimension.density f) EffectsDimension.one = 1)) :=
  @EffectsState.normalized_state_iff

example : ∀ {n : Nat} {f g : VisibilityBounds.Matrix n → Rat},
    EffectsDimension.Additive f → EffectsDimension.Additive g → ∀ a : Fin n,
    f EffectsDimension.one = g EffectsDimension.one →
    (∀ k l, k ≠ a ∨ l ≠ a →
      f (EffectsDimension.cal k l) = g (EffectsDimension.cal k l)) →
    ∀ E, EffectsDimension.Valid E → f E = g E :=
  @EffectsState.normalized_unique_cal

contract Universe.AdaptiveGain.adaptive_amplitude_samples :
  ∀ (choose : List Bool → FiniteIdentifiability.Quadrature) (a b : Ring.Gauss) (T : Rat),
    a.normSq ≤ T →
      b.normSq ≤ T →
        T < 1 →
          ∀ (guess : List Bool → Bool) (n : Nat),
            have W := UnknownGain.test choose a b guess n [] 1 1;
            2 * (1 - T) * ((1 - W) * (1 - W)) ≤ (↑n : Rat) * (a - b).normSq

contract Universe.AdaptiveGain.scaled_direction_risk :
  ∀ (a z : Ring.Gauss) (r : Rat),
    (JointReaders.sum (ReaderIndependence.pairs (PhaseEstimator.outcomes 1) (PhaseEstimator.outcomes 1))
        fun (o : List Bool × List Bool) ↦
        PhaseEstimator.joint a.re a.im 1 o * (Ring.Gauss.mk r 0 * UnknownGain.amplitude 1 o - z).normSq) =
      2 * (r * r) - 2 * r * (a.re * z.re + a.im * z.im) + z.normSq

contract Universe.BlockEffects.whole_block :
  ∀ (a b : Rat) (ks ws : List Nat) (j : Nat),
    BlockEffects.physical ks ws →
      ks[j]? = some 0 →
        b * b ≤ a * a →
          have cs := BlockEffects.configs ws;
          have T := BlockStates.trace 1 0 ks cs;
          BlockStates.trace a b ks cs = (a * a + b * b) * T ∧
            (∀ (M : BlockEffects.Weight),
                BlockEffects.Effect M cs → 2 * (b * b) * T ≤ BlockEffects.errorSum a b ks M cs) ∧
              BlockEffects.Effect (BlockEffects.parityEffect j) cs ∧
                BlockEffects.errorSum a b ks (BlockEffects.parityEffect j) cs = 2 * (b * b) * T

contract Universe.CollectiveCopies.joint_copies :
  ∀ (a b : Ring.Gauss),
    a.normSq = b.normSq →
      a.normSq ≤ 1 →
        ∀ (n : Nat) (E : CollectiveCopies.Op),
          CollectiveCopies.Effect n E →
            have k := (a - b).normSq / 4;
            have W := CollectiveCopies.errorSum a b n E;
            (1 - W) * (1 - W) ≤ 1 - AdaptivePhase.survival k n

contract Universe.CollectiveCopies.povm_copies :
  ∀ (a b : Ring.Gauss),
    a.normSq = b.normSq →
      a.normSq ≤ 1 →
        ∀ (n : Nat) (L : List (CollectiveCopies.Op × Bool)),
          CollectiveCopies.Povm n L →
            have k := (a - b).normSq / 4;
            have W := CollectiveCopies.povmError a b n L;
            (1 - W) * (1 - W) ≤ 1 - AdaptivePhase.survival k n

contract Universe.CollectiveMeasurements.collective_two :
  ∀ (a b : Ring.Gauss),
    a.normSq = b.normSq →
      ∀ (E : CollectiveMeasurements.Mat),
        CollectiveMeasurements.Effect E →
          have W := CollectiveMeasurements.errorSum2 (CollectiveMeasurements.pair a) (CollectiveMeasurements.pair b) E;
          16 * ((1 - W) * (1 - W)) ≤ (a - b).normSq * (4 + (a + b).normSq)

contract Universe.CollectiveTightness.joint_fidelity :
  ∀ (a b : Ring.Gauss),
    a.normSq ≤ 1 →
      b.normSq ≤ 1 →
        ∀ (l : Rat),
          0 ≤ l →
            l * l * (1 - a.normSq) ≤ 1 - b.normSq →
              ∀ (n : Nat) (E : CollectiveCopies.Op),
                CollectiveCopies.Effect n E →
                  have W := CollectiveCopies.errorSum a b n E;
                  (1 - W) * (1 - W) ≤ 1 - AdaptivePhase.survival (CollectiveTightness.infidelity a b l) n

contract Universe.EffectsDimension.born :
  ∀ {n : Nat} {f : VisibilityBounds.Matrix n → Rat},
    EffectsDimension.Additive f →
      ∀ (E : VisibilityBounds.Matrix n),
        EffectsDimension.Valid E → f E = EffectsDimension.tr (EffectsDimension.density f) E

contract Universe.EffectsDimension.unique_cal :
  ∀ {n : Nat} {f g : VisibilityBounds.Matrix n → Rat},
    EffectsDimension.Additive f →
      EffectsDimension.Additive g →
        (∀ (k l : Fin n), f (EffectsDimension.cal k l) = g (EffectsDimension.cal k l)) →
          ∀ (E : VisibilityBounds.Matrix n), EffectsDimension.Valid E → f E = g E

contract Universe.EffectsState.normalized_unique_cal :
  ∀ {n : Nat} {f g : VisibilityBounds.Matrix n → Rat},
    EffectsDimension.Additive f →
      EffectsDimension.Additive g →
        ∀ (a : Fin n),
          f EffectsDimension.one = g EffectsDimension.one →
            (∀ (k l : Fin n), k ≠ a ∨ l ≠ a → f (EffectsDimension.cal k l) = g (EffectsDimension.cal k l)) →
              ∀ (E : VisibilityBounds.Matrix n), EffectsDimension.Valid E → f E = g E

contract Universe.EffectsState.state_probability_bounds :
  ∀ {n : Nat} {rho E : VisibilityBounds.Matrix n},
    EffectsState.PSD rho →
      EffectsDimension.tr rho EffectsDimension.one = 1 →
        EffectsDimension.Valid E → 0 ≤ EffectsDimension.tr rho E ∧ EffectsDimension.tr rho E ≤ 1

contract Universe.KrausChannels.copy_best_gain :
  ∀ (p q s : Rat) (U : NoiseChannels.Op),
    KrausChannels.Isometry KrausChannels.bits U →
      (NoiseChannels.gain U (NoiseChannels.phaseFlip p NoiseChannels.cross)).normSq ≤ (1 - 2 * p) * (1 - 2 * p) ∧
        (NoiseChannels.gain U (NoiseChannels.depolarize q NoiseChannels.cross)).normSq ≤ (1 - q) * (1 - q) ∧
          (NoiseChannels.gain U (NoiseRecords.damp s NoiseChannels.cross)).normSq ≤ s * s

contract Universe.KrausChannels.correlated_ceiling :
  ∀ (p : Rat) (G : List Bool → Ring.Gauss),
    (∀ (w : List Bool),
        w ∈ KrausChannels.two →
          (G w).normSq ≤
            NoiseRecords.diag (KrausChannels.jointFlip p (NoiseRecords.copies false 2)) w *
              NoiseRecords.diag (KrausChannels.jointFlip p (NoiseRecords.copies true 2)) w) →
      (Recoverability.total KrausChannels.two G).normSq ≤ 4 * p * (1 - p)

contract Universe.NoiseRecords.damp_ceiling :
  ∀ (s : Rat) (G : Bool → Ring.Gauss),
    (∀ (x : Bool),
        (G x).normSq ≤
          NoiseChannels.law (NoiseRecords.damp s (NoiseChannels.copy false)) x *
            NoiseChannels.law (NoiseRecords.damp s (NoiseChannels.copy true)) x) →
      (Recoverability.total [false, true] G).normSq ≤ 1 - s * s

contract Universe.PsdDecision.psd_iff :
  ∀ {n : Nat} (A : VisibilityBounds.Matrix n), PsdDecision.psd A = true ↔ EffectsState.PSD A

contract Universe.RedundancyCount.redundancy_count :
  ∀ (a b ε : Rat) (ns : List Nat),
    ns ≠ [] →
      (∀ (n : Nat), n ∈ ns → 0 < n) →
        b * b ≤ a * a →
          (ε * (a * a + b * b) < b * b → RedundancyCount.Count a b ns ε 0) ∧
            (b * b ≤ ε * (a * a + b * b) → 2 * ε < 1 → 0 < a * a + b * b → RedundancyCount.Count a b ns ε ns.length) ∧
              (1 ≤ 2 * ε → RedundancyCount.Count a b ns ε ns.sum)

contract Universe.ResearchPoints.adaptive_point :
  ResearchPoints.adaptiveRiskOne = 9 / 5 ∧
    ResearchPoints.adaptiveRiskBest = 41 / 50 ∧
      (∀ (r : Rat), ResearchPoints.adaptiveRisk r = 2 * (r * r) - 6 / 5 * r + 1) ∧
        (¬∃ (r : Rat), 2 * (r * r) = 1) ∧
          ∀ (choose : List Bool → FiniteIdentifiability.Quadrature) (guess : List Bool → Bool) (n : Nat),
            2 * (1 - 9 / 25) *
                ((1 - UnknownGain.test choose (Ring.Gauss.mk (3 / 5) 0) (Ring.Gauss.mk (-3 / 5) 0) guess n [] 1 1) *
                  (1 - UnknownGain.test choose (Ring.Gauss.mk (3 / 5) 0) (Ring.Gauss.mk (-3 / 5) 0) guess n [] 1 1)) ≤
              (↑n : Rat) * (Ring.Gauss.mk (3 / 5) 0 - Ring.Gauss.mk (-3 / 5) 0).normSq

contract Universe.ResearchPoints.blocks_point :
  BlockEffects.physical [2, 2, 0] [0, 0, 1] ∧
    ResearchPoints.blocksTrace = 4 ∧
      ResearchPoints.blocksError = 72 / 25 ∧
        (∀ (M : BlockEffects.Weight),
            BlockEffects.Effect M (BlockEffects.configs [0, 0, 1]) →
              ResearchPoints.blocksError ≤
                BlockEffects.errorSum (4 / 5) (3 / 5) [2, 2, 0] M (BlockEffects.configs [0, 0, 1])) ∧
          ResearchPoints.blocksBlind = 4 ∧
            ∀ (M : BlockEffects.Weight),
              BlockEffects.errorSum (4 / 5) (3 / 5) [1, 1, 1] M (BlockEffects.configs [1, 1, 0]) =
                ResearchPoints.blocksBlind

contract Universe.ResearchPoints.collective_point :
  CollectiveMeasurements.Effect CollectiveMeasurements.best ∧
    ResearchPoints.collectiveError = 11 / 16 ∧
      ResearchPoints.collectiveGain = 25 / 256 ∧
        16 * ResearchPoints.collectiveGain =
            (ResearchPoints.collectiveA - ResearchPoints.collectiveB).normSq *
              (4 + (ResearchPoints.collectiveA + ResearchPoints.collectiveB).normSq) ∧
          (∀ (E : CollectiveMeasurements.Mat),
              CollectiveMeasurements.Effect E →
                16 *
                    ((1 -
                        CollectiveMeasurements.errorSum2 (CollectiveMeasurements.pair ResearchPoints.collectiveA)
                          (CollectiveMeasurements.pair ResearchPoints.collectiveB) E) *
                      (1 -
                        CollectiveMeasurements.errorSum2 (CollectiveMeasurements.pair ResearchPoints.collectiveA)
                          (CollectiveMeasurements.pair ResearchPoints.collectiveB) E)) ≤
                  16 * ResearchPoints.collectiveGain) ∧
            ResearchPoints.collectiveAntipodal = 2 / 5 ∧
              (1 - ResearchPoints.collectiveAntipodal) * (1 - ResearchPoints.collectiveAntipodal) =
                (Ring.Gauss.mk (3 / 5) 0).normSq

contract Universe.ResearchPoints.dimension_point :
  EffectsDimension.Valid ResearchPoints.dimensionEffect ∧
    ResearchPoints.dimensionResponse = 1 / 2 ∧
      ResearchPoints.dimensionX = 2 / 5 ∧
        ResearchPoints.dimensionY = 7 / 10 ∧
          (∀ (f : VisibilityBounds.Matrix 4 → Rat),
              EffectsDimension.Additive f →
                (∀ (k l : Fin 4),
                    f (EffectsDimension.cal k l) =
                      EffectsDimension.tr ResearchPoints.dimensionState (EffectsDimension.cal k l)) →
                  f ResearchPoints.dimensionEffect = ResearchPoints.dimensionResponse) ∧
            EffectsDimension.tr (EffectsDimension.density (EffectsDimension.tr ResearchPoints.dimensionState))
                ResearchPoints.dimensionEffect =
              ResearchPoints.dimensionResponse

contract Universe.ResearchPoints.joint_copies_point :
  CollectiveCopies.Povm 3 CollectiveCopies.vote ∧
    ResearchPoints.jointCopiesVote = 26 / 125 ∧
      ResearchPoints.jointCopiesBound = 11529 / 15625 ∧
        (1 - ResearchPoints.jointCopiesVote) * (1 - ResearchPoints.jointCopiesVote) < ResearchPoints.jointCopiesBound ∧
          (∀ (L : List (CollectiveCopies.Op × Bool)),
              CollectiveCopies.Povm 3 L →
                (1 - CollectiveCopies.povmError (Ring.Gauss.mk (3 / 5) 0) (-Ring.Gauss.mk (3 / 5) 0) 3 L) *
                    (1 - CollectiveCopies.povmError (Ring.Gauss.mk (3 / 5) 0) (-Ring.Gauss.mk (3 / 5) 0) 3 L) ≤
                  ResearchPoints.jointCopiesBound) ∧
            CollectiveCopies.PovmH CollectiveCopies.fourOutcomes ∧
              ResearchPoints.jointCopiesFour = 7 / 8 ∧
                4 * ((1 - ResearchPoints.jointCopiesFour) * (1 - ResearchPoints.jointCopiesFour)) <
                  (Ring.Gauss.mk (3 / 4) (1 / 4) - Ring.Gauss.mk (3 / 4) (-1 / 4)).normSq

contract Universe.ResearchPoints.kraus_point :
  (∀ (w : List Bool),
      w ∈ KrausChannels.two →
        (ResearchPoints.krausGain w).normSq ≤
          NoiseRecords.diag (KrausChannels.jointFlip (1 / 5) (NoiseRecords.copies false 2)) w *
            NoiseRecords.diag (KrausChannels.jointFlip (1 / 5) (NoiseRecords.copies true 2)) w) ∧
    ResearchPoints.krausCorrelated = 16 / 25 ∧
      (4 * (1 / 5 * (1 - 1 / 5))) ^ 2 < ResearchPoints.krausCorrelated ∧
        (∀ (G : List Bool → Ring.Gauss),
            (∀ (w : List Bool),
                w ∈ KrausChannels.two →
                  (G w).normSq ≤
                    NoiseRecords.diag (KrausChannels.jointFlip (1 / 5) (NoiseRecords.copies false 2)) w *
                      NoiseRecords.diag (KrausChannels.jointFlip (1 / 5) (NoiseRecords.copies true 2)) w) →
              (Recoverability.total KrausChannels.two G).normSq ≤ ResearchPoints.krausCorrelated) ∧
          KrausChannels.Complete KrausChannels.bits [(1, KrausChannels.rotation)] ∧
            (∀ (b : Bool), NoiseChannels.law KrausChannels.plus b = NoiseChannels.law KrausChannels.mixed b) ∧
              ResearchPoints.krausPlus = 49 / 50 ∧
                ResearchPoints.krausMixed = 1 / 2 ∧
                  ResearchPoints.krausDamp = 9 / 25 ∧
                    ∀ (U : NoiseChannels.Op),
                      KrausChannels.Isometry KrausChannels.bits U →
                        (NoiseChannels.gain U (NoiseRecords.damp (3 / 5) NoiseChannels.cross)).normSq ≤
                          ResearchPoints.krausDamp

contract Universe.ResearchPoints.maximum_point :
  ResearchPoints.maximumGain = Ring.Gauss.mk (24 / 25) 0 ∧
    ResearchPoints.maximumValue = 576 / 625 ∧
      VisibilityMaximum.Maximum ResearchPoints.optimumGate VisibilityOptimum.exampleMatrix ∧
        VisibilityMaximum.Aligned (VisibilityBounds.act ResearchPoints.optimumGate ∘ VisibilityOptimum.exampleMatrix) ∧
          VisibilityMaximum.Positive ResearchPoints.maximumRoot ∧
            VisibilityMaximum.trace ResearchPoints.maximumRoot = 1 ∧
              (∀ (i j : Fin 2),
                  RationalRecovery.reduced VisibilityOptimum.exampleMatrix i j =
                    Ring.Gauss.mk (576 / 625) 0 * RationalRecovery.reduced ResearchPoints.maximumRoot i j) ∧
                ((∃ (W : VisibilityBounds.Matrix 2),
                    VisibilityMaximum.Maximum W VisibilityOptimum.exampleMatrix ∧
                      (VisibilityBounds.pair W VisibilityOptimum.exampleMatrix).normSq = 576 / 625) ↔
                  ∃ (x : Rat), ∃ (y : Rat), x * x + y * y = 576 / 625)

contract Universe.ResearchPoints.minimal_point :
  EffectsState.PSD ResearchPoints.minimalDisplaced ∧
    EffectsDimension.tr ResearchPoints.minimalDisplaced EffectsDimension.one = 1 ∧
      EffectsState.PSD ResearchPoints.minimalCentre ∧
        EffectsDimension.tr ResearchPoints.minimalCentre EffectsDimension.one = 1 ∧
          (∀ (i j : Fin 2),
              i ≠ 1 ∨ j ≠ 1 →
                i ≠ 0 ∨ j ≠ 1 →
                  EffectsDimension.tr ResearchPoints.minimalDisplaced (EffectsDimension.cal i j) =
                    EffectsDimension.tr ResearchPoints.minimalCentre (EffectsDimension.cal i j)) ∧
            ResearchPoints.minimalBumped = 11 / 20 ∧
              ResearchPoints.minimalFlat = 1 / 2 ∧
                ResearchPoints.minimalCount = 3 ∧
                  (∃ (Es : List (VisibilityBounds.Matrix 2)),
                      Es.length = ResearchPoints.minimalCount ∧
                        (∀ (E : VisibilityBounds.Matrix 2), E ∈ Es → EffectsDimension.Valid E) ∧
                          ∀ (rho sigma : VisibilityBounds.Matrix 2),
                            EffectsDimension.tr rho EffectsDimension.one = 1 →
                              EffectsDimension.tr sigma EffectsDimension.one = 1 →
                                (∀ (E : VisibilityBounds.Matrix 2),
                                    E ∈ Es → EffectsDimension.tr rho E = EffectsDimension.tr sigma E) →
                                  ∀ (F : VisibilityBounds.Matrix 2),
                                    EffectsDimension.Valid F →
                                      EffectsDimension.tr rho F = EffectsDimension.tr sigma F) ∧
                    ∀ (Es : List (VisibilityBounds.Matrix 2)),
                      Es.length < ResearchPoints.minimalCount →
                        ∃ (rho : VisibilityBounds.Matrix 2),
                          ∃ (sigma : VisibilityBounds.Matrix 2),
                            EffectsState.PSD rho ∧
                              EffectsDimension.tr rho EffectsDimension.one = 1 ∧
                                EffectsState.PSD sigma ∧
                                  EffectsDimension.tr sigma EffectsDimension.one = 1 ∧
                                    (∀ (E : VisibilityBounds.Matrix 2),
                                        E ∈ Es → EffectsDimension.tr rho E = EffectsDimension.tr sigma E) ∧
                                      ∃ (F : VisibilityBounds.Matrix 2),
                                        EffectsDimension.Valid F ∧
                                          EffectsDimension.tr rho F ≠ EffectsDimension.tr sigma F

contract Universe.ResearchPoints.polar_point :
  RationalRecovery.reduced VisibilityOptimum.exampleMatrix = RationalRecovery.reduced ResearchPoints.polarTarget ∧
    VisibilityMaximum.trace ResearchPoints.polarTarget = Ring.Gauss.mk (24 / 25) 0 ∧
      VisibilityBounds.cross ResearchPoints.polarTerms = VisibilityOptimum.exampleMatrix ∧
        ResearchPoints.polarUpper = 576 / 625 ∧
          (∃ (W : VisibilityBounds.Matrix 2),
              RationalRecovery.Unitary (VisibilityBounds.act W) ∧
                VisibilityBounds.pair W VisibilityOptimum.exampleMatrix = Ring.Gauss.mk (24 / 25) 0) ∧
            (∀ (W : VisibilityBounds.Matrix 2),
                RationalRecovery.Unitary (VisibilityBounds.act W) →
                  (VisibilityBounds.pair W VisibilityOptimum.exampleMatrix).normSq ≤ ResearchPoints.polarUpper) ∧
              ResearchPoints.polarObstructed = 3 / 4 ∧
                ¬∃ (W : VisibilityBounds.Matrix 2),
                    RationalRecovery.Unitary (VisibilityBounds.act W) ∧
                      (VisibilityBounds.pair W VisibilityOptimum.obstructed).normSq = ResearchPoints.polarObstructed

contract Universe.ResearchPoints.psd_point :
  PsdDecision.psd ResearchPoints.psdIndefinite = false ∧
    ¬EffectsState.PSD ResearchPoints.psdIndefinite ∧
      ResearchPoints.psdPivot = -3 ∧
        PsdDecision.psd ResearchPoints.psdSingular = true ∧
          EffectsState.PSD ResearchPoints.psdSingular ∧
            ResearchPoints.psdSingularPivot = 0 ∧
              PsdDecision.psd ResearchPoints.psdSkew = false ∧
                ¬EffectsState.PSD ResearchPoints.psdSkew ∧
                  PsdDecision.state ResearchPoints.dimensionState = true ∧
                    PsdDecision.effect ResearchPoints.dimensionEffect = true

contract Universe.ResearchPoints.realization_point :
  ResearchPoints.realizationZero = 1 / 4 ∧
    ResearchPoints.realizationOne = 3 / 4 ∧
      (∀ (w : Bool), StateRealization.mass StateRealization.quarterState w = StateRealization.quarter w) ∧
        JointReaders.sum [false, true] (StateRealization.mass StateRealization.quarterState) = 1 ∧
          (¬∃ (φ : Bool → Ring.Gauss), ∀ (w : Bool), (φ w).normSq = StateRealization.quarter w) ∧
            (∀ (w : Bool), StateRealization.FourSquares (StateRealization.quarter w)) ∧
              ((∃ (ψ : Bool → Bool → Ring.Gauss),
                  ∀ (w : Bool), StateRealization.mass ψ w = StateRealization.quarter w) ↔
                ∀ (w : Bool), StateRealization.FourSquares (StateRealization.quarter w))

contract Universe.ResearchPoints.records_point :
  ResearchPoints.recordsFlip = 9 / 100 ∧
    ResearchPoints.recordsDamp = 144 / 625 ∧
      ResearchPoints.recordsPurified = 16 / 25 ∧
        ResearchPoints.recordsPurified = 1 - 3 / 5 * (3 / 5) ∧
          (∀ (G : Bool → Ring.Gauss),
              (∀ (x : Bool),
                  (G x).normSq ≤
                    NoiseChannels.law (NoiseRecords.damp (3 / 5) (NoiseChannels.copy false)) x *
                      NoiseChannels.law (NoiseRecords.damp (3 / 5) (NoiseChannels.copy true)) x) →
                (Recoverability.total [false, true] G).normSq ≤ ResearchPoints.recordsPurified) ∧
            (NoiseChannels.gain NoiseChannels.pauliX (NoiseRecords.damp (3 / 5) NoiseChannels.cross)).normSq = 9 / 25 ∧
              ResearchPoints.recordsDuring = Ring.Gauss.mk (1 / 10) 0 ∧
                NoiseRecords.late (1 / 5) (fun (_ _ : Bool) ↦ Ring.Gauss.mk (1 / 2) 0) [true, false, false]
                    [true, false, false] =
                  Ring.Gauss.mk (1 / 10) 0

contract Universe.ResearchPoints.redundancy_point :
  ResearchPoints.redundancyThreshold = 9 / 25 ∧
    ResearchPoints.redundancyBlocks = 3 ∧
      ResearchPoints.redundancyBits = 5 ∧
        RedundancyCount.Count (4 / 5) (3 / 5) [2, 2, 1] (8 / 25) 0 ∧
          RedundancyCount.Count (4 / 5) (3 / 5) [2, 2, 1] ResearchPoints.redundancyThreshold
              ResearchPoints.redundancyBlocks ∧
            RedundancyCount.Count (4 / 5) (3 / 5) [2, 2, 1] (1 / 2) ResearchPoints.redundancyBits

contract Universe.ResearchPoints.state_point :
  EffectsState.PSD ResearchPoints.dimensionState ∧
    ResearchPoints.stateTrace = 1 ∧
      ResearchPoints.stateDiagonal = 2 / 5 ∧
        ResearchPoints.stateDiagonal =
            ResearchPoints.stateTrace -
              (EffectsDimension.tr ResearchPoints.dimensionState (EffectsDimension.cal 0 0) +
                  EffectsDimension.tr ResearchPoints.dimensionState (EffectsDimension.cal 1 1) +
                EffectsDimension.tr ResearchPoints.dimensionState (EffectsDimension.cal 2 2)) ∧
          (∀ (E : VisibilityBounds.Matrix 4),
              EffectsDimension.Valid E →
                0 ≤ EffectsDimension.tr ResearchPoints.dimensionState E ∧
                  EffectsDimension.tr ResearchPoints.dimensionState E ≤ 1) ∧
            ∀ (f : VisibilityBounds.Matrix 4 → Rat),
              EffectsDimension.Additive f →
                f EffectsDimension.one = 1 →
                  (∀ (k l : Fin 4),
                      k ≠ 3 ∨ l ≠ 3 →
                        f (EffectsDimension.cal k l) =
                          EffectsDimension.tr ResearchPoints.dimensionState (EffectsDimension.cal k l)) →
                    f (EffectsDimension.cal 3 3) = ResearchPoints.stateDiagonal ∧
                      f ResearchPoints.dimensionEffect = ResearchPoints.dimensionResponse

contract Universe.ResearchPoints.tightness_point :
  ResearchPoints.tightInfidelity = 1 / 10 ∧
    CollectiveTightness.slack (Ring.Gauss.mk (3 / 5) 0) 0 (5 / 4) = 0 ∧
      ResearchPoints.tightLoose = 9 / 50 ∧
        ResearchPoints.tightGain = 9 / 16 ∧
          ResearchPoints.tightBound = 3 / 4 ∧
            (∀ (n : Nat) (E : CollectiveCopies.Op),
                CollectiveCopies.Effect n E →
                  (1 - CollectiveCopies.errorSum (Ring.Gauss.mk (3 / 5) 0) 0 n E) *
                      (1 - CollectiveCopies.errorSum (Ring.Gauss.mk (3 / 5) 0) 0 n E) ≤
                    1 - AdaptivePhase.survival ResearchPoints.tightInfidelity n) ∧
              ∀ (E : CollectiveCopies.Op),
                CollectiveCopies.Effect 3 E →
                  26 / 125 ≤ CollectiveCopies.errorSum (Ring.Gauss.mk (3 / 5) 0) (Ring.Gauss.mk (-3 / 5) 0) 3 E

contract Universe.StateMinimality.minimal_count :
  ∀ {n : Nat} (_ : Fin n),
    (∃ (Es : List (VisibilityBounds.Matrix n)),
        Es.length + 1 = n * n ∧
          (∀ (E : VisibilityBounds.Matrix n), E ∈ Es → EffectsDimension.Valid E) ∧
            ∀ (rho sigma : VisibilityBounds.Matrix n),
              EffectsDimension.tr rho EffectsDimension.one = 1 →
                EffectsDimension.tr sigma EffectsDimension.one = 1 →
                  (∀ (E : VisibilityBounds.Matrix n),
                      E ∈ Es → EffectsDimension.tr rho E = EffectsDimension.tr sigma E) →
                    ∀ (F : VisibilityBounds.Matrix n),
                      EffectsDimension.Valid F → EffectsDimension.tr rho F = EffectsDimension.tr sigma F) ∧
      ∀ (Es : List (VisibilityBounds.Matrix n)),
        Es.length + 1 < n * n →
          ∃ (rho : VisibilityBounds.Matrix n),
            ∃ (sigma : VisibilityBounds.Matrix n),
              EffectsState.PSD rho ∧
                EffectsDimension.tr rho EffectsDimension.one = 1 ∧
                  EffectsState.PSD sigma ∧
                    EffectsDimension.tr sigma EffectsDimension.one = 1 ∧
                      (∀ (E : VisibilityBounds.Matrix n),
                          E ∈ Es → EffectsDimension.tr rho E = EffectsDimension.tr sigma E) ∧
                        ∃ (F : VisibilityBounds.Matrix n),
                          EffectsDimension.Valid F ∧ EffectsDimension.tr rho F ≠ EffectsDimension.tr sigma F

contract Universe.StateRealization.realizable_iff :
  ∀ {ι : Type} (P : ι → Rat),
    (∃ (ψ : ι → Bool → Ring.Gauss), ∀ (w : ι), StateRealization.mass ψ w = P w) ↔
      ∀ (w : ι), StateRealization.FourSquares (P w)

contract Universe.VisibilityMaximum.criterion :
  ∀ {n : Nat} (G : VisibilityBounds.Matrix n) (r : VisibilityMaximum.Columns n) (t : Rat),
    t ≠ 0 →
      VisibilityMaximum.Positive r →
        VisibilityMaximum.trace r = 1 →
          (∀ (i j : Fin n), RationalRecovery.reduced G i j = Ring.Gauss.mk t 0 * RationalRecovery.reduced r i j) →
            ((∃ (W : VisibilityBounds.Matrix n),
                VisibilityMaximum.Maximum W G ∧ (VisibilityBounds.pair W G).normSq = t) ↔
              ∃ (x : Rat), ∃ (y : Rat), x * x + y * y = t)

contract Universe.VisibilityPolar.certified_optimum :
  ∀ {n : Nat} (G : VisibilityBounds.Matrix n) (target : Fin n → RationalRecovery.Col n)
    (ts : List (VisibilityBounds.Term n)) (c : Ring.Gauss),
    RationalRecovery.reduced G = RationalRecovery.reduced target →
      VisibilityMaximum.trace target = c →
        VisibilityBounds.cross ts = G →
          VisibilityBounds.cost VisibilityBounds.Term.x ts * VisibilityBounds.cost VisibilityBounds.Term.y ts =
              c.normSq →
            (∃ (W : VisibilityBounds.Matrix n),
                RationalRecovery.Unitary (VisibilityBounds.act W) ∧ VisibilityBounds.pair W G = c) ∧
              ∀ (W : VisibilityBounds.Matrix n),
                RationalRecovery.Unitary (VisibilityBounds.act W) → (VisibilityBounds.pair W G).normSq ≤ c.normSq

contract Universe.PrincipalMinors.leading_not_enough :
  EffectsDimension.Herm PrincipalMinors.lead ∧
    PrincipalMinors.minor PrincipalMinors.lead [] = 1 ∧
      PrincipalMinors.minor PrincipalMinors.lead [0] = 0 ∧
        PrincipalMinors.minor PrincipalMinors.lead [0, 1] = 0 ∧
          PrincipalMinors.minor PrincipalMinors.lead [1] = -1 ∧ ¬EffectsState.PSD PrincipalMinors.lead

contract Universe.PsdShrink.shrink_iff :
  ∀ {n : Nat} (A : VisibilityBounds.Matrix n), PsdShrink.shrink n A = true ↔ EffectsState.PSD A

contract Universe.ParityReaders.five_readers_point :
  ∃ a : Rat,
    (1 - 2 * (1 / 100)) * a = 9 / 25 - 1 / 100 ∧
      have P := fun w => DecoderRobustness.mix (1 / 100) (ParityReaders.base 5 a false w) (ParityReaders.base 5 a true w);
      have Q := fun w => DecoderRobustness.mix (1 / 100) (ParityReaders.base 5 a true w) (ParityReaders.base 5 a false w);
      (∀ (i : Nat), i < 5 → DecoderRobustness.wrongMass (BlockEffects.words 5) P Q (ParityReaders.bit i) = 2 * (9 / 25)) ∧
        DecoderRobustness.wrongMass (BlockEffects.words 5) P Q BlockStates.parity = 2 * (1 / 100) ∧
          ObserverInformation.information (BlockEffects.words 5) P Q = 49 / 50 * (49 / 50)

contract Universe.RedundancySquares.irrational_count_point :
  (∀ (a : Rat), a * a ≠ 2) ∧
    RedundancySquares.CountSq 2 1 [2, 2, 1] (33 / 100) 0 ∧
      RedundancySquares.CountSq 2 1 [2, 2, 1] (1 / 3) 3 ∧ RedundancySquares.CountSq 2 1 [2, 2, 1] (1 / 2) 5

contract Universe.MixedCut.mixed_point :
  have p := EffectsDimension.vec3 1 1 0;
  have q := EffectsDimension.vec3 0 1 1;
  have hs : MixedCut.Slices 3 := [(Recoverability.basis 0, Recoverability.basis 2), (Recoverability.basis 1, Recoverability.basis 1)];
  (∀ (E : VisibilityBounds.Matrix 3),
      MixedCut.respU E hs = EffectsDimension.tr (MixedCut.diag p) E ∧
        MixedCut.respV E hs = EffectsDimension.tr (MixedCut.diag q) E) ∧
    3 / 4 * (3 / 4) * (MixedCut.normU hs * MixedCut.normV hs) ≤ MixedCut.gapF hs ∧
      (¬∃ E, EffectsDimension.Valid E ∧ 3 / 4 * (MixedCut.normU hs * MixedCut.normV hs) ≤ MixedCut.gainF E hs) ∧
        ∃ E,
          EffectsDimension.Valid E ∧
            MixedCut.gainF E hs = 1 / 2 * (MixedCut.normU hs * MixedCut.normV hs) ∧
              ∀ (E' : VisibilityBounds.Matrix 3), EffectsDimension.Valid E' → MixedCut.gainF E' hs ≤ MixedCut.gainF E hs

contract Universe.FourSquares.rational_iff :
  ∀ (p : Rat), StateRealization.FourSquares p ↔ 0 ≤ p

contract Universe.CertificateCut.irrational_bracket :
  (∃ W,
      RationalRecovery.Unitary (VisibilityBounds.act W) ∧
        81 / 100 < VisibilityOptimum.visibilitySq W VisibilityOptimum.cutMatrix) ∧
    ∃ ts,
      VisibilityBounds.cross ts = VisibilityOptimum.cutMatrix ∧
        VisibilityBounds.cost VisibilityBounds.Term.x ts * VisibilityBounds.cost VisibilityBounds.Term.y ts ≤ 102 / 125 ∧
          ∀ (W : VisibilityBounds.Matrix 2),
            RationalRecovery.Unitary (VisibilityBounds.act W) →
              VisibilityOptimum.visibilitySq W VisibilityOptimum.cutMatrix ≤
                VisibilityBounds.cost VisibilityBounds.Term.x ts * VisibilityBounds.cost VisibilityBounds.Term.y ts

contract Universe.CollectiveFidelity.fidelity_points :
  CollectiveTightness.slack { re := 3 / 5, im := 0 } 0 (5 / 4) = 0 ∧
    1 - CollectiveTightness.infidelity { re := 3 / 5, im := 0 } 0 (5 / 4) = 9 / 10 ∧
      CollectiveFidelity.certDet { re := 3 / 5, im := 0 } 0 (5 / 4) = 9 / 8 ∧
        (CollectiveFidelity.pair2 (CollectiveCopies.copy { re := 3 / 5, im := 0 })
                (CollectiveFidelity.herm (CollectiveFidelity.certDiag (5 / 4)) (CollectiveFidelity.certDiag (5 / 4))
                  (CollectiveFidelity.certOff { re := 3 / 5, im := 0 } 0 (5 / 4)))).re =
            9 / 10 ∧
          (CollectiveFidelity.pair2 (CollectiveCopies.copy 0)
                  (CollectiveFidelity.herm (CollectiveFidelity.certDiag (5 / 4)) (CollectiveFidelity.certDiag (5 / 4))
                    (-CollectiveFidelity.certOff { re := 3 / 5, im := 0 } 0 (5 / 4)))).re =
              9 / 8 ∧
            1 - CollectiveTightness.infidelity { re := 1 / 2, im := 0 } { re := 1 / 3, im := 0 } 1 = 23 / 24

contract Universe.CollectiveCommuting.majority_points :
  CollectiveCommuting.gain (3 / 5) (-3 / 5) CollectiveCommuting.majority 1 = 3 / 5 ∧
    CollectiveCommuting.gain (3 / 5) (-3 / 5) CollectiveCommuting.majority 2 = 3 / 5 ∧
      CollectiveCommuting.gain (3 / 5) (-3 / 5) CollectiveCommuting.majority 3 = 99 / 125 ∧
        CollectiveCommuting.gain (3 / 5) (-3 / 5) CollectiveCommuting.majority 4 = 99 / 125 ∧
          CollectiveCommuting.gain (3 / 5) (-3 / 5) CollectiveCommuting.majority 5 = 2763 / 3125 ∧
            2763 / 3125 * (2763 / 3125) < 1 - AdaptivePhase.survival (9 / 25) 5

contract Universe.CollectiveCorrelated.entangled_overlap :
  (∀ (E : CollectiveCopies.Op),
      CollectiveCopies.Effect 2 E →
        have P := (CollectiveCopies.form 2 E CollectiveCorrelated.twin CollectiveCorrelated.twin).re / 20;
        have Q := (CollectiveCopies.form 2 E CollectiveCorrelated.flip CollectiveCorrelated.flip).re / 20;
        (P - Q) * (P - Q) ≤ 9 / 25) ∧
    have E := CollectiveTightness.flat (AdaptivePhase.survival (1 / 2) 2);
    CollectiveCopies.Effect 2 E ∧
      (CollectiveCopies.form 2 E CollectiveCorrelated.twin CollectiveCorrelated.twin).re / 20 = 4 / 5 ∧
        (CollectiveCopies.form 2 E CollectiveCorrelated.flip CollectiveCorrelated.flip).re / 20 = 1 / 5

contract Universe.CompletePositivity.transpose_bell :
  (KrausChannels.form CompletePositivity.both CompletePositivity.singlet
        (CompletePositivity.ampliate CompletePositivity.transpose CompletePositivity.bell)).re =
    -1

contract Universe.CorrelatedRecords.flip_sharp_point :
  ∀ (n : Nat),
    (∀ (w : List Bool),
        w ∈ CorrelatedRecords.reg (n + 2) →
          (CorrelatedRecords.ends (n + 2) (2 / 5) w).normSq ≤
            NoiseRecords.diag (KrausChannels.jointFlip (1 / 5) (NoiseRecords.copies false (n + 2))) w *
              NoiseRecords.diag (KrausChannels.jointFlip (1 / 5) (NoiseRecords.copies true (n + 2))) w) ∧
      (Recoverability.total (CorrelatedRecords.reg (n + 2)) (CorrelatedRecords.ends (n + 2) (2 / 5))).normSq = 16 / 25 ∧
        ((4 : Rat) * (1 / 5 * (1 - 1 / 5))) ^ (n + 2) < 16 / 25

contract Universe.ChannelOptimum.halved_invariants :
  ChannelOptimum.frob ChannelOptimum.halvedBlock = 1 / 2 ∧
    ChannelOptimum.detSq ChannelOptimum.halvedBlock = 1 / 8 * (1 / 8)

contract Universe.DirectionRisk.direction_two_point :
  ∀ (r : Rat),
    (JointReaders.sum (ReaderIndependence.pairs (PhaseEstimator.outcomes 2) (PhaseEstimator.outcomes 2)) fun o =>
        PhaseEstimator.joint (3 / 5) 0 2 o * (DirectionRisk.direction r 1 o - 1).normSq) =
      27 / 25 + (2 * (r * r) - 1) * (17 / 50) - 3 / 5 * r

contract Universe.BatchPoints.minor_point :
  BatchPoints.minorValue = -1

contract Universe.BatchPoints.shrink_point :
  BatchPoints.shrinkValue = 0

contract Universe.BatchPoints.parity_point :
  BatchPoints.parityValue = 2401 / 2500

contract Universe.BatchPoints.redundancy_point :
  BatchPoints.redundancyValue = 3 ∧ RedundancySquares.CountSq 2 1 [2, 2, 1] (1 / 3) 3

contract Universe.BatchPoints.mixed_point :
  BatchPoints.mixedValue = 1 / 2

contract Universe.BatchPoints.four_point :
  BatchPoints.fourValue = 3 / 4 ∧ StateRealization.FourSquares (3 / 4)

contract Universe.BatchPoints.scale_point :
  BatchPoints.scaleValue = 2605271 / 20250000

contract Universe.BatchPoints.fidelity_point :
  BatchPoints.fidelityValue = 9 / 10

contract Universe.BatchPoints.majority_point :
  BatchPoints.majorityValue = 2763 / 3125

contract Universe.BatchPoints.overlap_point :
  BatchPoints.overlapValue = 4 / 5

contract Universe.BatchPoints.bell_point :
  BatchPoints.bellValue = -1

contract Universe.BatchPoints.flip_point :
  BatchPoints.flipValue = 16 / 25

contract Universe.BatchPoints.channel_point :
  BatchPoints.channelValue = 1 / 2

contract Universe.BatchPoints.risk_point :
  BatchPoints.riskValue = 61 / 100

contract Universe.EvenReaders.even_parity_errors_iff :
  ∀ (k : Nat) (W m : Rat),
    0 ≤ W →
      W ≤ 1 →
        ((∃ (P Q : List Bool → Rat) (s : List Bool),
            s.length = 2 * k + 2 ∧
              (∀ (w : List Bool), 0 ≤ P w ∧ 0 ≤ Q w) ∧
                JointReaders.sum (BlockEffects.words (2 * k + 2)) P = 1 ∧
                  JointReaders.sum (BlockEffects.words (2 * k + 2)) Q = 1 ∧
                    DecoderRobustness.wrongMass (BlockEffects.words (2 * k + 2)) P Q BlockStates.parity = W ∧
                      (∀ (d : List Bool → Bool),
                          W ≤ DecoderRobustness.wrongMass (BlockEffects.words (2 * k + 2)) P Q d) ∧
                        ∀ (i : Nat),
                          i < 2 * k + 2 →
                            (DecoderRobustness.wrongMass (BlockEffects.words (2 * k + 2)) P Q fun w =>
                                ParityReaders.bit i w ^^ ParityReaders.bit i s) =
                              m) ↔
          1 + ((2 * k + 1 : Nat) : Rat) * W ≤ ((2 * k + 2 : Nat) : Rat) * m ∧ 1 + ((2 * k + 1 : Nat) : Rat) * W ≤ ((2 * k + 2 : Nat) : Rat) * (2 - m))

contract Universe.SpectralCut.spectral_maximum :
  ∀ {n : Nat} (g : VisibilityBounds.Matrix n → Rat) (l : SpectralCut.Ens n),
    SpectralCut.Splits g l →
      SpectralCut.Orth l →
        ∃ E,
          EffectsDimension.Valid E ∧
            g E = SpectralCut.bound l ∧
              ∀ (E' : VisibilityBounds.Matrix n), EffectsDimension.Valid E' → g E' ≤ g E

contract Universe.WitnessBound.small_certificate :
  ∀ (G : VisibilityBounds.Matrix 2) (g H N : Int),
    0 < g →
      0 < H →
        0 < N →
          (∀ (i j : Fin 2), WitnessBound.Lattice g H (G i j)) →
            ∃ σ ts,
              0 ≤ σ ∧
                σ * σ ≤ VisibilityOptimum.detNorm G ∧
                  VisibilityBounds.cross ts = G ∧
                    VisibilityBounds.cost VisibilityBounds.Term.x ts *
                          VisibilityBounds.cost VisibilityBounds.Term.y ts ≤
                        VisibilityOptimum.frobenius G + 2 * σ + 2 / (N : Rat) ∧
                      ∀ (t : VisibilityBounds.Term 2),
                        t ∈ ts →
                          WitnessBound.Height (WitnessBound.certificateBound g H N) t.d ∧
                            ∀ (i : Fin 2),
                              (WitnessBound.Height (WitnessBound.certificateBound g H N) (t.x i).re ∧
                                  WitnessBound.Height (WitnessBound.certificateBound g H N) (t.x i).im) ∧
                                WitnessBound.Height (WitnessBound.certificateBound g H N) (t.y i).re ∧
                                  WitnessBound.Height (WitnessBound.certificateBound g H N) (t.y i).im

contract Universe.DiagonalWords.sufficient :
  ∀ {n : Nat} (g : Fin n → Ring.Gauss) (t : Rat),
    t ≠ 0 →
      ∀ (ρ : Fin n → Rat),
        (∀ (i : Fin n), 0 ≤ ρ i ∧ (g i).normSq = t * (ρ i * ρ i)) →
          DiagonalWords.sum (List.finRange n) ρ = 1 →
            ∃ W,
              VisibilityMaximum.Maximum W (DiagonalWords.diag g) ∧
                (VisibilityBounds.pair W (DiagonalWords.diag g)).normSq = t

contract Universe.RankOne.maximum_iff :
  ∀ {n : Nat} (x y : RationalRecovery.Col n),
    (∃ W, VisibilityMaximum.Maximum W (RankOne.outer x y)) ↔ ∃ a b : Rat, a * a + b * b = RankOne.value x y

contract Universe.CollectiveSeparation.separation :
  (∀ (E : CollectiveCopies.Op),
      CollectiveSeparation.PPT 3 E →
        5 / 16 ≤ CollectiveCopies.errorSum { re := 1 / 2, im := 1 / 2 } { re := 1 / 2, im := -1 / 2 } 3 E) ∧
    (∀ (t : CollectiveSeparation.Tree),
        t.Valid 3 →
          5 / 16 ≤
            CollectiveCopies.errorSum { re := 1 / 2, im := 1 / 2 } { re := 1 / 2, im := -1 / 2 } 3 t.op) ∧
      (CollectiveSeparation.majority.Valid 3 ∧
          CollectiveCopies.errorSum { re := 1 / 2, im := 1 / 2 } { re := 1 / 2, im := -1 / 2 } 3
              CollectiveSeparation.majority.op =
            5 / 16) ∧
        CollectiveCopies.Effect 3 CollectiveSeparation.jointE ∧
          CollectiveCopies.errorSum { re := 1 / 2, im := 1 / 2 } { re := 1 / 2, im := -1 / 2 } 3
                CollectiveSeparation.jointE =
              527 / 1744 ∧
            (527 : Rat) / 1744 < 5 / 16

contract Universe.CollectiveHarmonic.joint_harmonic_samples :
  ∀ (a b : Ring.Gauss),
    a.normSq ≤ 1 →
      b.normSq ≤ 1 →
        ∀ (n : Nat) (E : CollectiveCopies.Op),
          CollectiveCopies.Effect n E →
            have W := CollectiveCopies.errorSum a b n E;
            4 * ((1 - W) * (1 - W)) ≤ (n : Rat) * ((a - b).normSq + CollectiveHarmonic.modulusTerm a b)

contract Universe.ChoiKraus.choi_iff :
  ∀ {ι : Type} [DecidableEq ι] (xs : List ι),
    xs.Nodup →
      ∀ (E : KrausChannels.Mat ι → KrausChannels.Mat ι),
        ChoiKraus.Linear xs E →
          ((∃ ks,
              KrausChannels.Weights ks ∧
                ∀ (M : KrausChannels.Mat ι) (r : ι),
                  r ∈ xs → ∀ (c : ι), c ∈ xs → E M r c = KrausChannels.apply xs ks M r c) ↔
            ChoiKraus.HermitianOn (ReaderIndependence.pairs xs xs) (ChoiKraus.choi E) ∧
              KrausChannels.Positive (ReaderIndependence.pairs xs xs) (ChoiKraus.choi E))

contract Universe.ProductOptimum.product_upper :
  ∀ (C1 C2 : NoiseChannels.Op) (t1 t2 : Rat),
    ProductOptimum.Above C1 t1 →
      ProductOptimum.Above C2 t2 →
        ∀ (W : KrausChannels.Mat (Bool × Bool)),
          KrausChannels.Isometry CompletePositivity.both W →
            ProductOptimum.value2 W (ProductOptimum.kron C1 C2) ≤ t1 * t2

contract Universe.ProductOptimum.halved_pair :
  (∀ (W : KrausChannels.Mat (Bool × Bool)),
      KrausChannels.Isometry CompletePositivity.both W →
        ProductOptimum.value2 W (ProductOptimum.kron ChannelOptimum.halvedBlock ChannelOptimum.halvedBlock) ≤ 9 / 16) ∧
    KrausChannels.Isometry CompletePositivity.both ProductOptimum.halvedGate ∧
      ProductOptimum.value2 ProductOptimum.halvedGate (ProductOptimum.kron ChannelOptimum.halvedBlock ChannelOptimum.halvedBlock) = 9 / 16 ∧
        ∀ (U1 U2 : NoiseChannels.Op),
          KrausChannels.Isometry KrausChannels.bits U1 →
            KrausChannels.Isometry KrausChannels.bits U2 →
              ProductOptimum.value2 (ProductOptimum.kron U1 U2) (ProductOptimum.kron ChannelOptimum.halvedBlock ChannelOptimum.halvedBlock) < 9 / 16

contract Universe.TwoStageGain.two_stage_risk :
  ∀ (V : Rat) (z : Ring.Gauss),
    z.normSq = 1 →
      ∀ (rule : List Bool × List Bool → Rat) (n m : Nat),
        (m : Rat) ≠ 0 →
          (∀ (o : List Bool × List Bool), o ∈ TwoStageGain.words n → rule o ≠ 0) →
            (m : Rat) * TwoStageGain.risk V z rule n m =
              JointReaders.sum (TwoStageGain.words n) fun o =>
                PhaseEstimator.joint (TwoStageGain.coherence V z).re (TwoStageGain.coherence V z).im n o *
                  ((rule o)⁻¹ * (rule o)⁻¹ * (2 - V * V + (m : Rat) * ((V - rule o) * (V - rule o))))

contract Universe.BatchPoints.even_point :
  BatchPoints.evenValue = 53 / 400 ∧
    ∃ (P Q : List Bool → Rat) (s : List Bool),
      s.length = 4 ∧
        (∀ (w : List Bool), 0 ≤ P w ∧ 0 ≤ Q w) ∧
          JointReaders.sum (BlockEffects.words 4) P = 1 ∧
            JointReaders.sum (BlockEffects.words 4) Q = 1 ∧
              DecoderRobustness.wrongMass (BlockEffects.words 4) P Q BlockStates.parity = 2 * (1 / 100) ∧
                (∀ (d : List Bool → Bool),
                    2 * (1 / 100) ≤ DecoderRobustness.wrongMass (BlockEffects.words 4) P Q d) ∧
                  ∀ (i : Nat),
                    i < 4 →
                      (DecoderRobustness.wrongMass (BlockEffects.words 4) P Q fun w =>
                          ParityReaders.bit i w ^^ ParityReaders.bit i s) =
                        2 * (53 / 400)

contract Universe.BatchPoints.spectral_point :
  BatchPoints.spectralValue = 2 ∧
    ∃ E,
      EffectsDimension.Valid E ∧
        SpectralCut.resp SpectralCut.rho E - SpectralCut.resp SpectralCut.tau E = 2 ∧
          ∀ (E' : VisibilityBounds.Matrix 3),
            EffectsDimension.Valid E' →
              SpectralCut.resp SpectralCut.rho E' - SpectralCut.resp SpectralCut.tau E' ≤ 2

contract Universe.BatchPoints.witness_point :
  BatchPoints.witnessValue = 45453312 ∧
    ∃ σ ts,
      0 ≤ σ ∧
        σ * σ ≤ VisibilityOptimum.detNorm VisibilityOptimum.cutMatrix ∧
          VisibilityBounds.cross ts = VisibilityOptimum.cutMatrix ∧
            VisibilityBounds.cost VisibilityBounds.Term.x ts *
                  VisibilityBounds.cost VisibilityBounds.Term.y ts ≤
                VisibilityOptimum.frobenius VisibilityOptimum.cutMatrix + 2 * σ + 2 / ((1 : Int) : Rat) ∧
              ∀ (t : VisibilityBounds.Term 2),
                t ∈ ts →
                  WitnessBound.Height (WitnessBound.certificateBound 6 4 1) t.d ∧
                    ∀ (i : Fin 2),
                      (WitnessBound.Height (WitnessBound.certificateBound 6 4 1) (t.x i).re ∧
                          WitnessBound.Height (WitnessBound.certificateBound 6 4 1) (t.x i).im) ∧
                        WitnessBound.Height (WitnessBound.certificateBound 6 4 1) (t.y i).re ∧
                          WitnessBound.Height (WitnessBound.certificateBound 6 4 1) (t.y i).im

contract Universe.BatchPoints.diagonal_point :
  BatchPoints.diagonalValue = 16 ∧
    ∃ W,
      VisibilityMaximum.Maximum W (DiagonalWords.diag DiagonalWords.Example.units) ∧
        (VisibilityBounds.pair W (DiagonalWords.diag DiagonalWords.Example.units)).normSq = 16

contract Universe.BatchPoints.rank_point :
  BatchPoints.rankValue = 3 / 4 ∧ ¬∃ W, VisibilityMaximum.Maximum W (RankOne.outer RankOne.first RankOne.halves)

contract Universe.BatchPoints.separation_point :
  BatchPoints.separationValue = 9 / 872

contract Universe.BatchPoints.harmonic_point :
  BatchPoints.harmonicValue = 9 / 82 ∧
    ∀ (n : Nat) (E : CollectiveCopies.Op),
      CollectiveCopies.Effect n E →
        4 *
            ((1 - CollectiveCopies.errorSum { re := 3 / 5, im := 0 } 0 n E) *
              (1 - CollectiveCopies.errorSum { re := 3 / 5, im := 0 } 0 n E)) ≤
          (n : Rat) * (4 * (9 / 82))

contract Universe.BatchPoints.choi_point :
  BatchPoints.choiValue = 1 / 3 ∧
    ChoiKraus.HermitianOn (ReaderIndependence.pairs KrausChannels.bits KrausChannels.bits)
        (ChoiKraus.choi (KrausChannels.apply KrausChannels.bits ChoiKraus.third)) ∧
      KrausChannels.Positive (ReaderIndependence.pairs KrausChannels.bits KrausChannels.bits)
        (ChoiKraus.choi (KrausChannels.apply KrausChannels.bits ChoiKraus.third))

contract Universe.BatchPoints.product_point :
  BatchPoints.productValue = 9 / 16 ∧
    ∀ (W : KrausChannels.Mat (Bool × Bool)),
      KrausChannels.Isometry CompletePositivity.both W →
        ProductOptimum.value2 W (ProductOptimum.kron ChannelOptimum.halvedBlock ChannelOptimum.halvedBlock) ≤
          9 / 16

contract Universe.BatchPoints.gain_point :
  BatchPoints.gainValue = 321 / 125
