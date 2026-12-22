# Towards Universe 2.0

## Research question

Which observations can an internal observer recover from a specified subset of the records? A statement of recoverability must specify the initial apparatus state, the allowed operations, who controls the records, and the observable being restored. Distinguish a recovered diagonal, a recovered density matrix, and a restored global state.

## First review batch

These are independently reviewable proposals against the 1.0 baseline. They can be merged in any order. Review the corrections before interpreting the new results. The release version stays at 1.0.0 until the release criteria below are met.

| Change                                                   | Result to review                                                                                                                    | Boundary to check                                                                                               |
| -------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------- |
| [#15](https://github.com/gianlucamazza/universe/pull/15) | Exact tail counterexample, control phase compensation, complete three-qubit reversal                                                | A bound on consecutive terms inside a sum does not imply the same bound on successive sums.                     |
| [#16](https://github.com/gianlucamazza/universe/pull/16) | All four reduced entries are invariant under a remote local isometry                                                                | Distinct sites and U†U = I modulo the model constraints are required. A projection provides a negative control. |
| [#17](https://github.com/gianlucamazza/universe/pull/17) | Coherence for a finite sequence of independent partial probes                                                                       | The upper entry uses conjugated overlaps. Diagonal conservation needs normalized responses.                     |
| [#18](https://github.com/gianlucamazza/universe/pull/18) | Full access restores the state. Any residual perfect record leaves a diagonal system with linear entropy 2pq for normalized inputs. | Applies to undoing the accessible CNOTs of a perfect fan-out. Other recovery channels require their own proofs. |
| [#19](https://github.com/gianlucamazza/universe/pull/19) | Reviewed Lean propositions and axiom checks for the 1.0 certificate                                                                 | A fixed theorem type cannot certify the Python implementation or the physical interpretation.                   |
| [#20](https://github.com/gianlucamazza/universe/pull/20) | Additivity on rational diagonal effects fixes the response given a projector calibration                                            | Normalization alone leaves one parameter free. The calibration is a hypothesis.                                 |

## Status

| Milestone                                   | State                                                                                                                      | Evidence                                                                                                                       |
| ------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------ |
| 1. Connect partial probes to partial access | done                                                                                                                       | `Universe.PartialRecovery`, [`researches/recuperabilita.md`](../researches/recuperabilita.md)                                  |
| 2. Quantify accessible information          | in part: two-fragment decoding and the purity formula are done; an information measure and a redundancy threshold are open | `Universe.Objectivity`, `Universe.PartialRecovery.purity_formula`, [`researches/oggettivita.md`](../researches/oggettivita.md) |
| 3. Strengthen the measurement assumptions   | open: the diagonal case is done, non-diagonal effects are not                                                              | `Universe.Effects`                                                                                                             |
| 4. Publish the evidence                     | open: no 2.0 result is yet in the certificate, the contracts or the points table                                           | —                                                                                                                              |

Every theorem of the 2.0 modules depends only on `propext`, `Classical.choice` and `Quot.sound`, the axioms the contracts allow. The identifiability experiment, outside the milestones, is in `Universe.Identifiability` and [`researches/identificabilita.md`](../researches/identificabilita.md). Recoverability with internal observers, also outside the milestones, has an exact criterion: for complex amplitudes and any operation on the accessible sites, a signal exists exactly when the inaccessible rest is not a perfect record (`Universe.LocalRecovery`, [`researches/recupero-locale.md`](../researches/recupero-locale.md)). Its special case with non-negative amplitudes and flips is `Universe.FragmentCriterion`; the bound by surviving readers is `Universe.FragmentBudget`. Exact gain one is settled over ℚ(i) by [constructive unitary equivalence](../researches/recupero-integrale.md). Below one, [the restricted case with a fixed hidden word](../researches/limite-accesso.md) has an exact test for attaining its ceiling. A two-qubit example has no maximizing unitary over ℚ(i). For arbitrary entangled branches, [factorization certificates](../researches/limiti-visibilita.md) bound the optimum. For one entangled pair [an exact rational cut](../researches/ottimizzazione-locale.md) characterizes all thresholds that can be beaten. Formalizing the general supremum remains open.

## In progress

Consolidation of the recoverability modules, no new results: a shared squared modulus in `Universe.Ring` and `universe/ring.py`, one statement of the recovery levels over the `Fin` representation, a synthesis note and a shorter README section. Until it lands, please avoid editing `LocalRecovery`, `Interference`, `Identifiability`, `VisibilityBounds`, `RationalRecovery` and the README section "Towards 2.0".

## Next milestones

1. **Connect partial probes to partial access.** Define a circuit with fresh probes and controlled local isometries. Prove that reversing any accessible subset leaves the product of overlaps of the inaccessible probes. Deduce both existing limiting cases. Include empty, heterogeneous, complex, zero-overlap and fully accessible lists. Check every mask through five probes against explicit gates in Python.
2. **Quantify accessible information.** For two disjoint fragments define a decoding task in the pointer basis. Prove perfect agreement for perfect copies and exhibit a partial probe for which the same decoder fails. Derive a purity formula for arbitrary complex overlaps. Keep linear entropy distinct from von Neumann entropy and specify the input normalization. Treat quantum Darwinism as a research direction until an information measure and a redundancy threshold are defined and tested.
3. **Strengthen the measurement assumptions.** For rational non-diagonal effects, identify which calibration data remain free. Supply either a uniqueness proof under explicit additional hypotheses or two assignments satisfying all stated assumptions and disagreeing on a concrete effect. Preserve the diagonal counterexample as a regression.
4. **Publish the evidence.** Promote accepted results into the executable certificate, the reviewed type contracts and the rational-points table together. Derive the point values independently in both implementations. Keep the 1.0 keys stable and verify that changing a theorem type, a mapping or a printed value fails a check.

## Release criteria

- Each milestone has a reviewed Lean proof or an explicitly scoped negative result, a Python reproduction and a note listing hypotheses.
- Both Python versions in the workflow pass from fresh environments. The pinned Lean toolchain builds with warnings treated as errors. Check the transitive axiom dependencies of every new public result.
- The combined branch passes the entire workflow and all exact point comparisons. Individual pull requests passing separately are insufficient evidence of integration.
- Review external claims, update the formal note, then synchronize version metadata and the citation file in a dedicated release change.

Internal clocks, emergent geometry, general POVMs and selection of a single outcome remain exploratory. They are outside the release criteria above.
