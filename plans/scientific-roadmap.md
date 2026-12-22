# Scientific roadmap after the first 2.0 results

This plan orders the open research. The milestones and release criteria stay in [`universe-2.md`](universe-2.md); the results and their examples are mapped in [`recupero-sintesi.md`](../researches/recupero-sintesi.md).

## Where the research stands

The 2.0 results form one chain, proved in Lean over exact Gaussian rationals.

| Link                                 | Statement                                                                                                       | Lean                                                                                        |
| ------------------------------------ | --------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------- |
| Records limit recovery               | a signal comes back exactly when the unreached records are not a perfect record; all of it when they look alike | `Universe.Recoverability.levels`                                                            |
| Readers bound the visibility         | `V² ≤ (Σ√(P₀P₁))²` and `V² + I ≤ 1`, with any correlations                                                      | `Universe.JointReaders.visibility_bound`, `Universe.ObserverInformation.readers_visibility` |
| Visibility sets the cost of reading  | `4(1 − 2ε)² ≤ n V² \|z − w\|²` for adaptive quadratures, and the constant is reached                            | `Universe.AdaptivePhase.adaptive_samples`, `Universe.AdaptivePhase.sharp_example`           |
| Global information is not redundancy | copies and parity share gain and information; only copies can be read from a proper fragment                    | `Universe.RecordSeparation.separation`                                                      |

Three weaknesses set the order of the work.

- Most of the physics is known, and the notes say so. What is specific to this project is the exact, machine-checked form, the chain from records to trial counts, and the arithmetic of ℚ(i).
- The latest results were wider than they were deep. Phase 1 has closed the main gap: the blind reduced state is now derived from the partial trace.
- The certificate holds sixteen point claims, all regressions at one rational point: the general theorems are not in it.

## Phases

### 1. Close the formal gaps

No new results. Every claim in the notes becomes a Lean theorem or is marked as prose.

State: substantial progress for rational amplitudes; the remaining steps are listed below.

- Done: `Universe.BlockStates.reduced_blind` derives the blind reduced state from the partial trace, `Universe.BlockStates.blind_error` gives error `1/2` for every weight on the fragment, and `Universe.BlockStates.full_block_reads` is the readable side. `Universe.MixedStrategies.mixed_samples` covers randomized strategies.
- Done: against every effect on the fragment, for any block layout, the parity reading of a whole block is optimal and a fragment with a bit missing in every block is blind (`Universe.BlockEffects.every_effect`, `Universe.BlockEffects.optimal_reading`). The threshold is stated as a cut with no roots: `Universe.BlockEffects.block_cut` for blocks, `Universe.BlockEffects.qubit_cut` and `Universe.BlockEffects.threshold_cut` for any two qubit states, where it can be irrational (`Universe.BlockEffects.irrational_point`). See [`spettro-ridondanza.md`](../researches/spettro-ridondanza.md).
- Done: the redundancy count as one statement on actual disjoint fragments, `0` below the threshold, the number of blocks from the threshold up to `1/2`, and every index at `1/2` (`Universe.RedundancyCount.redundancy_count`, `Universe.RedundancyCount.reads_iff`); the cut for two pure states in any dimension, with no extra hypothesis (`Universe.RedundancyCount.two_state_cut`, `Universe.RedundancyCount.two_state_maximum`); and the fixed-marginal noisy parity for three readers (`Universe.RedundancyCount.fixed_marginal_parity`).
- Left: the block construction at irrational amplitudes, the cut for two mixed states above dimension two, and effects restricted to a proper fragment of two arbitrary states.

The original list:

- State the [redundancy spectrum](../researches/spettro-ridondanza.md) and the [access families](../researches/accesso-registri.md) on states, for rational amplitude pairs such as `(4/5, 3/5)`. Derive the pairing identities of `Universe.BlockRecords.blind` and `Universe.AccessRecords.hidden_entry` from the partial trace of those states.
- Prove that equal reduced states give error `1/2` for every effect on the fragment, and the two-state error bound for pure states that `Universe.BlockRecords.optimal` assumes in diagonal form.
- Extend the sample bound to randomized strategies. The convexity step is in prose in [`campioni-finiti.md`](../researches/campioni-finiti.md).

Done only when the redundancy count is tied to actual disjoint readable fragments, the relevant thresholds are proved, and the domain (rational or real amplitudes) is explicit.

### 2. The arithmetic of recoverability

The candidate headline: these effects come from working over ℚ(i) and have no obvious precedent.

- Classify when the best visibility is attained over ℚ(i). The known cases are `Universe.AccessCeiling.no_three_quarters`, `Universe.VisibilityCut.no_maximum` and `Universe.LeastJointBound.not_norm`.
- Prove that the upper certificates of `Universe.VisibilityBounds.upper` are complete, at least for two hidden dimensions: the supremum equals the least certificate cost. This is an exact form of Uhlmann's theorem.
- Give the exact optimum for entangled branches whose cross matrix is not diagonal.

Done when a theorem decides, from the cross matrix, whether the supremum is rational and whether it is attained.

State: done in any dimension, with the general criterion in the separate Mathlib package `descent/` and the two-word case and the root characterization in the dependency-free core.

- Done: for a 2×2 cross matrix `G`, with `F` the sum of the squared moduli and `D = |det G|²`, every gate has `V² ≤ F + 2√D` (`Universe.VisibilityOptimum.upper`). A gate over ℚ(i) reaches the bound exactly when `D = δ²` and `F + 2δ` is a sum of two rational squares (`Universe.VisibilityOptimum.criterion`), with an explicit gate; then it is the maximum (`Universe.VisibilityOptimum.maximum`). It applies to actual branches with any hidden dimension (`Universe.VisibilityOptimum.branches_criterion`), so non-diagonal cross matrices are covered. `Universe.VisibilityOptimum.obstructed_strict` shows the two conditions are independent. See [`ottimo-due-dimensioni.md`](../researches/ottimo-due-dimensioni.md).
- Done: [the rational cut](../researches/taglio-razionale.md) proves by explicit rational witnesses that every value below `F + 2√D` is beaten by a gate over ℚ(i) (`Universe.RationalCut.cut`). So the bound is the supremum, a maximum exists exactly when the criterion holds (`Universe.RationalCut.maximum_iff`), and otherwise every gate can be improved (`Universe.RationalCut.no_maximum`).
- Done, any dimension: [rational maxima](../researches/massimo-razionale.md). A nonzero maximum over ℚ(i) exists exactly when `C†C = |c|² R²` with `R` rational, positive and of trace one (`Universe.VisibilityMaximum.polar_iff`); given such an `R` and a value `t`, `t` is attained exactly when it is a sum of two rational squares (`Universe.VisibilityMaximum.criterion`). The separate Mathlib package [`descent/`](../descent/README.md) removes the hypothesis on `R`: in any dimension `(tr √(C†C))²` is the supremum over ℚ(i), and it is attained exactly when it is a sum of two rational squares (`Descent.criterion`). For invertible matrices of odd dimension a rational value is always attained (`Descent.odd_maximum_iff`). Open: the same criterion over other subfields of ℂ, and an independent prior-art review.
- Done: a rational record law is realized by an exact rational pure state exactly when each probability is a sum of four rational squares, which needs one unread ancilla bit (`Universe.StateRealization.realizable_iff`, `Universe.StateRealization.ancilla_needed`); this is separate from the existence of a rational maximizing gate, which needs two squares. The Mathlib package was rebuilt and audited independently; see [`realizzabilita-audit.md`](../researches/realizzabilita-audit.md).
- Left: Lagrange's four-square theorem in the core (it is a hypothesis of `Universe.StateRealization.lagrange_iff`), the general criterion without Mathlib, complexity of the explicit high-precision gates, and completeness of the certificates of `Universe.VisibilityBounds.upper`.

### 3. Measurement assumptions

Milestone 3 of [`universe-2.md`](universe-2.md).

- For non-diagonal rational effects, decide whether additivity and one calibration fix the response. On ℚ an additive map is ℚ-linear, so a uniqueness theorem may need no continuity hypothesis.

Done when there is either the uniqueness proof with its hypotheses or two assignments that satisfy them and disagree on a concrete effect.

State: uniqueness of unrestricted additive responses is done in any dimension. `Universe.EffectsGeneral.unique` fixes an additive response from four calibrations with no continuity, positivity or normalization; `Universe.EffectsGeneral.born` gives the trace form, `Universe.EffectsGeneral.state_iff` the Bloch ball, and `Universe.EffectsGeneral.three_not_enough` the counterexample with three. See [`effetti-generali.md`](../researches/effetti-generali.md). For the qutrit the same holds with nine calibrations and eight are not enough (`Universe.EffectsQutrit.unique`, `Universe.EffectsQutrit.born`, `Universe.EffectsQutrit.eight_not_enough`), and the calibrations come from a state exactly when the principal minors are nonnegative (`Universe.EffectsQutrit.state_iff`); see [`effetti-qutrit.md`](../researches/effetti-qutrit.md). In any dimension `n` the same holds with `n²` calibrations, each of which is needed (`Universe.EffectsDimension.unique`, `Universe.EffectsDimension.born`, `Universe.EffectsDimension.fewer_not_enough`); see [`effetti-dimensione.md`](../researches/effetti-dimensione.md). The general rational state criterion and the sufficiency of the grid with one diagonal omitted when normalization is known are now formalized in `Universe.EffectsState.normalized_state_iff` and `Universe.EffectsState.normalized_unique_cal`. Left: universal normalized-state minimality and formal verification of the executable PSD decision procedure. Trace one fixes one linear combination of diagonal values; the n² lower bound is not a lower bound of n² independent parameters for normalized states.

### 4. Who knows what

- Define a contribution of each observer that does not depend on the order. `Universe.ObserverInformation.contribution` depends on it. Copies should come out as redundancy and parity as synergy. Done, see [`contributo-shapley.md`](../researches/contributo-shapley.md): the Shapley value of the branch information is efficient, symmetric and nonnegative for any number of binary readers (`Universe.ShapleyReaders.readers_share`, `Universe.ShapleyReaders.reader_nonneg`), but it gives copies and parity the same shares. What separates them is the pair dividend, `−49/625` for copies and `+49/625` for parity (`Universe.ShapleyReaders.copies_parity`). Left: dividends of order three and above have no redundancy or synergy sign, and readers with more than two outcomes.
- Find the least joint bound at fixed individual errors. Done, and refuted: `324/625` is the least only when both branches have the same correlation. Overall the least is `min(4e², e(1 − 2e))`, which is `63/625` at `e = 9/25` (`Universe.LeastJointBound.least_bound`). No state over ℚ(i) reaches it and states approach it (`Universe.LeastJointBound.never_reached`, `Universe.LeastJointBound.approached`). With three readers the least bound is `0` for every `e` (`Universe.TripleReaders.exact_zero`, [`tre-lettori.md`](../researches/tre-lettori.md)), and also when the three errors differ (`Universe.UnequalReaders.realizes_zero`, [`lettori-eterogenei.md`](../researches/lettori-eterogenei.md)). The two-reader unequal-error minimum is also characterized by the exact rational cut `Universe.TwoUnequalReaders.least_cut`; the real radical formula is derived in the note, not evaluated in Lean. Physical attainment remains a separate question.

### 5. Realism

- Noise and imperfect gates. The [decoder robustness theorem and the exact noisy parity family](../researches/robustezza-decodificatori.md) bound the visibility and the phase sample count by the error of any decoder of the branch (`Universe.DecoderRobustness.error_ceiling`, `Universe.DecoderRobustness.decoder_samples`). The noise there is a symmetric mixing of the record laws. For one record this is exactly a bit flip with probability `p` (`Universe.NoiseChannels.bit_flip_mixing`), see [`canali-rumore.md`](../researches/canali-rumore.md); independent flips on several records give a product law instead, with the tighter ceiling `(4p(1 − p))ⁿ` (`Universe.NoiseChannels.independent_ceiling`). A phase flip leaves the reading unchanged and multiplies every gate's gain by `1 − 2p` (`Universe.NoiseChannels.phase_flip_gain`). The ceiling `4p(1 − p)` is reached by a unitary gate when the noise environment is accessible (`Universe.NoiseChannels.purified_sharp`). Dephasing of the system rescales the sample bound and the estimator risk (`Universe.NoiseChannels.dephased_samples`). On several records, see [`rumore-registri.md`](../researches/rumore-registri.md): independent flips on the `n`-qubit state give the product law (`Universe.NoiseRecords.independent_flips`); the gate `X⊗…⊗X` still recovers everything, but one record left untouched loses it all (`Universe.NoiseRecords.flipped_recovery`, `Universe.NoiseRecords.one_lost_record`). Amplitude damping, a non-unital channel, gives `V² ≤ 1 − s²`, tighter than the decoder ceiling and reached with the noise environment accessible (`Universe.NoiseRecords.damp_ceiling`, `Universe.NoiseRecords.damp_sharp`). A flip between two writes makes the records disagree with probability `p` (`Universe.NoiseRecords.records_disagree`). Left: the best gain over all gates after a channel, correlated noise, and general Kraus channels.
- An unknown gain: estimate the gain and the phase together. Done in part, see [`guadagno-ignoto.md`](../researches/guadagno-ignoto.md): one quadrature direction fixes neither the phase nor the visibility (`Universe.UnknownGain.one_direction_witness`), two directions fix the coherence `a = g z` (`Universe.UnknownGain.two_directions`), and its estimator has exact risk `(2 − V²)/n` without knowing the gain (`Universe.UnknownGain.amplitude_risk`), the same data as `Universe.PhaseEstimator.phase_risk`. The sample bound with the constant 4 fails when the two moduli differ (`Universe.UnknownGain.modulus_counterexample`). Left: the exact risk of the phase `â/|â|`, which needs square roots, and an adaptive gain-free bound.
- Collective measurements on several copies, general POVMs and correlated copies. Done for one and two copies, see [`misure-collettive.md`](../researches/misure-collettive.md): a general effect on one copy does not beat the best quadrature (`Universe.CollectiveMeasurements.single_copy`); on two copies of equal modulus no joint effect beats the bound already proved for adaptive quadratures, and the exact two-copy bound is tighter (`Universe.CollectiveMeasurements.collective_two`, `Universe.CollectiveMeasurements.collective_samples`); on a rational point adaptive quadratures reach it (`Universe.CollectiveMeasurements.adaptive_attains`). With correlated copies the bound fails (`Universe.CollectiveMeasurements.entangled_copies`, `Universe.CollectiveMeasurements.classical_copies`). For any number of copies of equal modulus, every joint effect obeys the bound already proved for adaptive quadratures (`Universe.CollectiveCopies.joint_sharp`, `Universe.CollectiveCopies.joint_samples`); measurements with any number of outcomes reduce to an effect (`Universe.CollectiveCopies.povm_copies`); and on two copies adaptive quadratures reach the joint optimum whenever the needed directions are rational (`Universe.CollectiveCopies.adaptive_joint_two`). Left: tightness for more than two copies, a `√n`-rate bound for unequal moduli (only `Universe.CollectiveCopies.joint_linear` holds there), and adaptive against joint beyond two copies.

### 6. Publication

Milestone 4 of [`universe-2.md`](universe-2.md).

- Promote general theorems to the certificate and the contracts. `Universe.ResearchPoints` holds sample points: the certificate now also holds point claims for the least joint bound of two readers, general effects, the two-word optimum and the obstructed matrix, three readers, and the decoder ceiling, and then for two and three unequal readers, the Shapley contribution, the unknown gain, noise channels and qutrit effects.
- Done for the candidate: [the formal research note](../papers/universe-2.md) summarizes the chain, examples, limitations and initial prior-art comparison.
- Review each claim of novelty against the literature, then release 2.0.0. The initial literature review is recorded, see [`prior-art-review.md`](../papers/prior-art-review.md): most results are known or corollaries, and the paper now cites them. Left: the 2.0.0 release, once the criteria of the 2.0 plan are met.

## Order

Phases 1 and 3 have partial formal coverage within the limits stated above, and so is the second item of phase 4. Phase 2 has the criterion in any dimension, proved in the separate Mathlib package; in the core it is proved for two accessible words. The first item of phase 4 and the items of phase 5 are done within the limits stated above. Phase 6 closes the final release. The v2.0.0-rc.1 and v2.0.0-rc.2 candidates are scoped research snapshots, not completion of the roadmap.

## Next verification cycle

| Priority | Task                                                                  | Acceptance                                                                                                                                                                                                                        |
| -------- | --------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Done     | Review the three-reader and decoder robustness changes                | Statements read, combined Python and Lean checks run on both Pythons, all on `main`. The notes distinguish the joint affinity ceiling from achievable visibility and global decoding from local objectivity.                      |
| Done     | Generalize the fixed-marginal classification to unequal reader errors | Derive feasible extrema or exhibit a counterexample; enumerate small rational laws independently and formalize the resulting theorem or obstruction.                                                                              |
| Done     | Order-independent observer contribution                               | Implement an exact Shapley average over marginal information increments; prove efficiency, symmetry and nonnegativity; check copies, parity and mixed structures. Compare with attribution literature.                            |
| P1       | Complete rational state realizability and gain attainment             | Separate four-square probability realization from the existence of rational maximizing gates; specify the arithmetic prerequisites; the rational-unitary approximation for the two-word cut is done (`Universe.RationalCut.cut`). |
| Done     | Physical noise and phase identification                               | Derive perturbation bounds for explicit channels, distinguish decoder estimates from known gain and test unknown-phase/gain identifiability.                                                                                      |
| P2       | Publication and certificate                                           | Sixteen point claims are in the certificate and the candidate note is written. The initial literature review is recorded. Left: promote scoped claims to contracts and points, and obtain an independent external review.         |

Internal clocks and emergent geometry stay exploratory, as in [`universe-2.md`](universe-2.md).
