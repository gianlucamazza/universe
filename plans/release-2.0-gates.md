# Universe 2.0 stable: release gates

This file tracks the checklist of [issue #94](https://github.com/gianlucamazza/universe/issues/94). It records evidence. It does not recommend a release: the items in the last section still block one.

The tagged prerelease `v2.0.0-rc.2` has a certificate of 98 lines (82 from 1.0 and sixteen research claims) and 135 exact shared points (95 stable and 40 `research.*`). The prerelease `v2.0.0-rc.3` has 113 lines and 177 points: the 98 lines and the 135 points of the tag, unchanged in name and value, and the fifteen claims and 42 keys listed below. The prerelease `v2.0.0-rc.4` has the same certificate and the same points as `v2.0.0-rc.3`. The prerelease `v2.0.0-rc.5` has 137 lines and 201 points: those of `v2.0.0-rc.3`, unchanged in name and value, and the twenty-four instances of the two sections titled "Unreleased coverage" below, which keep their titles from before the tag.

The [candidate scope register](release-2.0-scope.md) assesses each open research item. The [review register](release-2.0-review.md) tracks external evidence and defines the fresh-clone procedure. It names the commit that reviewers should use. There is no RC6 tag.

## Internal promotion review, 30 December 2026

AI-assisted review of the certificate at [aa82936](https://github.com/gianlucamazza/universe/tree/aa82936e8164660984d9eeaee8a430a34292b0b6). The [scope notes](release-2.0-scope.md#internal-reading-of-the-promoted-instances) give the interpretation limits. A second reading with OpenAI Codex compared every row with its point theorem, contracts and label. The maintainer delegated the approval to these two AI-assisted readings. No person outside the project has reviewed the rows.

The [table check](../tests/test_promotion_review.py) compares the three tables below with the RC2 to RC5 change in order, labels, contract references, keys and batch values. The [evidence check](../tests/test_certificate_evidence.py) checks associations even when numbers coincide. The [contract check](../tests/test_lean_map.py) compares named statements with the map. Lean checks types and transitive axioms. The 39 additions account for 66 distinct new keys and 84 distinct contracts, comprising 39 point theorems and 45 related statements. Some related statements are examples themselves.

| Certificate rows | Keys | Internal disposition                                                                                                                                                                     |
| ---------------- | ---- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 99–113           | 42   | Matched the named perturbations to the 15 point computations. A changed input can invalidate several related rows. Check normalization before quoting errors.                            |
| 114–127          | 14   | Each changed scalar fails its own row. The second reference can be an example or a characterization. A single computed scale, minor or overlap cannot establish the surrounding theorem. |
| 128–137          | 10   | Each changed scalar fails its own row. The stronger conclusions in the point types do not follow from the scalar alone. Restrict the product claim to rational local gates.              |

No value, key or existing reference was wrong. Four labels said more or something other than their contracts, so they were reworded after RC5. The [correction table](../tests/data/label-corrections-rc5.tsv) lists the published and current text, and the RC fixtures keep the published one.

- Row 102 compared an error with a bound on the squared gain. The comparison is `(1 − 26/125)² = 9801/15625 < 11529/15625`, which bounds the error from below.
- Row 103 joined two pairs of states. The infidelity `1/10` belongs to `(3/5, 0)`. For `(1, 0)` on two copies the squared bias `(1 − W)²` is `9/16`, below the bound `3/4`.
- Row 124 named the singlet as the state being transposed. The state is Bell's and the unnormalized singlet is the test vector.
- Row 136 called the gate “non prodotto”. Only products of rational local isometries are excluded. `ProductOptimum.halved_pair` proves this and now has a contract on the row.

With these changes the 39 rows are approved for the candidate. The review identified two further wording risks. The ten later point proofs do not all invoke their companion contract directly, and the halved gate factors over the complex numbers. Both descriptions are qualified below. This approval is a maintainer decision about the certificate. It does not replace the independent scientific review.

## 1. Post-candidate claims

Each row is one module merged after the candidate. The certificate line checks one closed rational instance. It is evidence for that instance, not a new general proof and not a proof that the Python source is correct. The general theorem is proved in the module and its statement is fixed by a contract in `Contracts.lean`; the point theorem restates the instance, uses the general theorem where the instance needs it, and has its own contract. Every theorem named here is also checked for its transitive axioms by the contract (`propext`, `Classical.choice` and `Quot.sound` only).

The certificate lines are printed in Italian by `python -m universe`, each with the prefix `2.0:`. The keys are prefixed by `research.` in `points.txt`. The tests are in `tests/test_research_certificate.py`: `test_fourth_batch_lines_and_points` checks every line and every value, and the test named in the row changes an input or a function and checks that the line fails.

| Module                   | Certificate line                                                          | General theorem with a contract                                                                   | Point theorem with a contract                | Point keys                                                                      | Perturbation test                                      |
| ------------------------ | ------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------- | -------------------------------------------- | ------------------------------------------------------------------------------- | ------------------------------------------------------ |
| `VisibilityMaximum`      | porta massima allineata sull'esempio, traccia 24/25 e valore 576/625      | `Universe.VisibilityMaximum.criterion`                                                            | `Universe.ResearchPoints.maximum_point`      | `maximum.gain`, `maximum.value`                                                 | `test_another_gate_fails_the_maximum_line`             |
| `VisibilityPolar`        | certificato polare, tetto 576/625 raggiunto e 3/4 non è una norma         | `Universe.VisibilityPolar.certified_optimum`                                                      | `Universe.ResearchPoints.polar_point`        | `polar.upper`, `polar.obstructed`                                               | `test_another_value_fails_the_polar_line`              |
| `CollectiveMeasurements` | due copie, effetto collettivo a errore 11/16 e limite 25/256 raggiunto    | `Universe.CollectiveMeasurements.collective_two`                                                  | `Universe.ResearchPoints.collective_point`   | `collective.error`, `collective.gain`, `collective.antipodal`                   | `test_other_coherences_fail_the_collective_line`       |
| `CollectiveCopies`       | tre copie a maggioranza, somma errori 26/125, guadagno² sotto 11529/15625 | `Universe.CollectiveCopies.joint_copies`, `Universe.CollectiveCopies.povm_copies`                 | `Universe.ResearchPoints.joint_copies_point` | `ncopies.vote`, `ncopies.bound`, `ncopies.four`                                 | `test_two_copies_fail_the_joint_copies_line`           |
| `CollectiveTightness`    | moduli diversi, infedeltà 1/10; su altra coppia guadagno² 9/16 sotto 3/4  | `Universe.CollectiveTightness.joint_fidelity`                                                     | `Universe.ResearchPoints.tightness_point`    | `tightness.infidelity`, `tightness.loose`, `tightness.gain`, `tightness.bound`  | `test_another_multiplier_fails_the_tightness_line`     |
| `NoiseRecords`           | rumore su due registri, masse 9/100 e 144/625, smorzamento a 16/25        | `Universe.NoiseRecords.damp_ceiling`                                                              | `Universe.ResearchPoints.records_point`      | `records.flip`, `records.damp`, `records.purified`, `records.during`            | `test_other_noise_fails_the_records_line`              |
| `KrausChannels`          | canali di Kraus, flip correlato a 16/25 e rotazione 49/50 contro 1/2      | `Universe.KrausChannels.correlated_ceiling`, `Universe.KrausChannels.copy_best_gain`              | `Universe.ResearchPoints.kraus_point`        | `kraus.correlated`, `kraus.rotation.plus`, `kraus.rotation.mixed`, `kraus.damp` | `test_other_channels_fail_the_kraus_line`              |
| `AdaptiveGain`           | guadagno ignoto, il rischio della direzione scalata va da 9/5 a 41/50     | `Universe.AdaptiveGain.adaptive_amplitude_samples`, `Universe.AdaptiveGain.scaled_direction_risk` | `Universe.ResearchPoints.adaptive_point`     | `adaptive.risk.one`, `adaptive.risk.best`                                       | `test_another_scale_fails_the_adaptive_line`           |
| `BlockEffects`           | blocchi contro ogni effetto, errore minimo 72/25 e frammento cieco a 4    | `Universe.BlockEffects.whole_block`                                                               | `Universe.ResearchPoints.blocks_point`       | `blocks.trace`, `blocks.error`, `blocks.blind`                                  | `test_other_fragments_fail_the_blocks_line`            |
| `RedundancyCount`        | ridondanza dei blocchi (2, 2, 1), zero sotto 9/25, tre da lì e 5 da 1/2   | `Universe.RedundancyCount.redundancy_count`                                                       | `Universe.ResearchPoints.redundancy_point`   | `redundancy.threshold`, `redundancy.blocks`, `redundancy.bits`                  | `test_other_blocks_fail_the_redundancy_line`           |
| `EffectsDimension`       | sedici calibrazioni fissano la risposta 1/2 su un effetto di due qubit    | `Universe.EffectsDimension.unique_cal`, `Universe.EffectsDimension.born`                          | `Universe.ResearchPoints.dimension_point`    | `dimension.response`, `dimension.x`, `dimension.y`                              | `test_another_effect_fails_the_dimension_line`         |
| `EffectsState`           | stato normalizzato, la traccia rende la calibrazione diagonale 2/5        | `Universe.EffectsState.normalized_unique_cal`, `Universe.EffectsState.state_probability_bounds`   | `Universe.ResearchPoints.state_point`        | `state.trace`, `state.diagonal`                                                 | `test_another_missing_diagonal_fails_the_state_line`   |
| `StateMinimality`        | due stati di un qubit diversi su una sola calibrazione, 11/20 contro 1/2  | `Universe.StateMinimality.minimal_count`                                                          | `Universe.ResearchPoints.minimal_point`      | `minimal.bumped`, `minimal.flat`, `minimal.count`                               | `test_another_dimension_fails_the_minimal_line`        |
| `PsdDecision`            | decisione di positività, pivot −3 rifiutato e pivot singolare 0 ammesso   | `Universe.PsdDecision.psd_iff`                                                                    | `Universe.ResearchPoints.psd_point`          | `psd.pivot.indefinite`, `psd.pivot.singular`                                    | `test_other_matrices_fail_the_psd_line`                |
| `StateRealization`       | la legge (1/4, 3/4) è realizzata con un bit ancillare e non senza         | `Universe.StateRealization.realizable_iff`                                                        | `Universe.ResearchPoints.realization_point`  | `realization.mass.zero`, `realization.mass.one`                                 | `test_another_state_or_law_fails_the_realization_line` |

How the pieces are tied:

- `universe/lean_map.py` maps each line to its theorems; `tests/test_lean_map.py` checks that the map has exactly the certificate lines, that every name is declared, and that the `claim` and `refs` comments and the `contract` commands of `Contracts.lean` are the map.
- `Universe/Points.lean` prints each key from a `def` tied to the point theorem by `example : entry = value`; `universe/research_points.py` computes the same value from the Python module of the row, not from the Lean number; `tests/test_points.py` compares the two tables as exact fractions.
- `tests/data/certificate-rc2.txt` and `tests/data/points-rc2.txt` are the 98 lines and the 135 points of the tag. `test_fourth_batch_keeps_the_earlier_lines` and `test_fourth_batch_keeps_the_earlier_points` check that they are still the first 98 lines and a subset of the points.
- `tests/test_doc_counts.py` checks the line counts quoted in the notes.

What the instances do not cover:

- `VisibilityMaximum` and `VisibilityPolar`: the instance is the two-word example matrix, whose positive root is `I/2`. The criterion in any dimension (`Descent.criterion`) is in the separate Mathlib package `descent/` and has no line here.
- `StateRealization`: there is no Python module; the Python side recomputes the two masses and the two-square test on the law `(1/4, 3/4)`. `Universe.StateRealization.lagrange_iff` assumes the statement of Lagrange as a hypothesis and is not in the certificate; after `v2.0.0-rc.3` that statement is proved in the core (`Universe.FourSquares.statement`), also outside the certificate.
- `PsdDecision`: the Python elimination is not extracted from Lean; the line compares the two on three matrices and on the state and the effect of the rows above.
- `RedundancyCount`, `BlockEffects`: one layout, `(2, 2, 1)` with amplitudes `(4/5, 3/5)`.
- `JointScope`: added after this promotion; it holds exact counterexamples and has no certificate line or shared points. Python checks them independently in `tests/test_joint_scope.py`.
- Fourteen modules added after `v2.0.0-rc.3` for issues #88–#92 had no certificate line, contract or shared point at the RC4 tag: `PrincipalMinors`, `PsdShrink`, `ParityReaders`, `RedundancySquares`, `MixedCut`, `FourSquares`, `CertificateCut`, `CollectiveFidelity`, `CollectiveCommuting`, `CollectiveCorrelated`, `CompletePositivity`, `CorrelatedRecords`, `ChannelOptimum`, `DirectionRisk`. They are built and audited with the rest of `Universe`, and each has its own Python tests. They are in the tagged `v2.0.0-rc.4`, whose certificate is that of `v2.0.0-rc.3`.
- Ten modules added after `v2.0.0-rc.4` for issues #89–#92 (`EvenReaders`, `SpectralCut`, `WitnessBound`, `DiagonalWords`, `RankOne`, `CollectiveSeparation`, `CollectiveHarmonic`, `ChoiKraus`, `ProductOptimum`, `TwoStageGain`) are in the tagged `v2.0.0-rc.5` and in no earlier candidate. Each has one certificate line, two contracts and one shared point: see [Unreleased coverage of the ten modules added after RC4](#unreleased-coverage-of-the-ten-modules-added-after-rc4).
- Added after `v2.0.0-rc.5` and in no tag (PRs #115–#119): an AI-written adversarial audit with its oracle under `audits/2026-12-28-independent/`, which is not a human review; a replayable irrationality witness in `universe/attainment.py`; the Mathlib modules `Descent.AttainmentContracts` (soundness of that witness, `Descent.nonattainment_of_checked_enclosure`) and `Descent.CertificateCompleteness` (rational factorizations below every strict threshold in any rank, `Descent.rational_factor_above`); `universe/general_certificate.py`; a revised `papers/arithmetic-attainment` with a draft request for a specialist reviewer (a preliminary inquiry was sent on 30 December 2026, no reply recorded). The Lean statements do not verify the Python code, give no size bound, and are not connected in Lean to lists of `Universe.VisibilityBounds.Term`. None has a certificate line or a shared point.
- `AdaptiveGain`: the instance of `Universe.AdaptiveGain.adaptive_amplitude_samples` is stated in Lean for the pair `±3/5`; Python checks the closed risk of the scaled estimator and the value of the bound, not every strategy.

## Unreleased coverage of the fourteen RC4 modules

The `v2.0.0-rc.4` tag does not contain this coverage; `v2.0.0-rc.5` does. With this coverage the working certificate had 127 lines (82 stable, 45 research) and 191 shared points (95 stable, 96 research); the section below adds ten more of each. The fixtures in `tests/data/*-rc4.txt` preserve every prior line and point. Each suffix below denotes a key under `research.batch.` and a proof `<suffix>_point` in `Universe/BatchPoints.lean`. The two explicit contracts per line are in `Contracts.lean`. The second contract records the surrounding module result. The Python check covers only the listed scalar. The Lean points `redundancy` and `four` also state a count and a representation. For example, the scale is an input to a bound and does not by itself prove the bracket. The PSD verdict uses zero for false.

| Suffix       | Module result                              | Exact value        |
| ------------ | ------------------------------------------ | ------------------ |
| `minor`      | `PrincipalMinors.leading_not_enough`       | `-1`               |
| `shrink`     | `PsdShrink.shrink_iff`                     | `0`                |
| `parity`     | `ParityReaders.five_readers_point`         | `2401/2500`        |
| `redundancy` | `RedundancySquares.irrational_count_point` | `3`                |
| `mixed`      | `MixedCut.mixed_point`                     | `1/2`              |
| `four`       | `FourSquares.rational_iff`                 | `3/4`              |
| `scale`      | `CertificateCut.irrational_bracket`        | `2605271/20250000` |
| `fidelity`   | `CollectiveFidelity.fidelity_points`       | `9/10`             |
| `majority`   | `CollectiveCommuting.majority_points`      | `2763/3125`        |
| `overlap`    | `CollectiveCorrelated.entangled_overlap`   | `4/5`              |
| `bell`       | `CompletePositivity.transpose_bell`        | `-1`               |
| `flip`       | `CorrelatedRecords.flip_sharp_point`       | `16/25`            |
| `channel`    | `ChannelOptimum.halved_invariants`         | `1/2`              |
| `risk`       | `DirectionRisk.direction_two_point`        | `61/100`           |

`universe/batch_points.py` recomputes the outputs. `tests/test_batch_points.py` perturbs each output separately, and `tests/test_points.py` compares the entire table with Lean. These finite checks do not establish priority or replace independent review.

## Unreleased coverage of the ten modules added after RC4

These lines were added after `v2.0.0-rc.4` and are in the tagged `v2.0.0-rc.5`. The certificate has 137 lines (82 stable, 55 research) and 201 shared points (95 stable, 106 research). The fixtures `tests/data/certificate-rc4b.txt` and `tests/data/points-rc4b.txt` freeze the 127 lines and the 191 points of the tree before this coverage; `rc4b` names that untagged state, not a release. `test_rc4b_preserved` checks that they are still the first 127 lines, after the documented label corrections, and that all earlier points keep their values. The conventions are those of the section above: a key under `research.batch.`, a proof `<suffix>_point` in `Universe/BatchPoints.lean`, and at least two explicit contracts per line in `Contracts.lean`, the point and a related module statement. For example, the gain point uses `TwoStageGain.largest_point` while the companion contract names `TwoStageGain.two_stage_risk`.

| Suffix       | Module result                                                | Exact value |
| ------------ | ------------------------------------------------------------ | ----------- |
| `even`       | `EvenReaders.even_parity_errors_iff`                         | `53/400`    |
| `spectral`   | `SpectralCut.spectral_maximum`                               | `2`         |
| `witness`    | `WitnessBound.small_certificate`                             | `45453312`  |
| `diagonal`   | `DiagonalWords.sufficient`                                   | `16`        |
| `rank`       | `RankOne.maximum_iff`                                        | `3/4`       |
| `separation` | `CollectiveSeparation.separation`                            | `9/872`     |
| `harmonic`   | `CollectiveHarmonic.joint_harmonic_samples`                  | `9/82`      |
| `choi`       | `ChoiKraus.choi_iff`                                         | `1/3`       |
| `product`    | `ProductOptimum.product_upper`, `ProductOptimum.halved_pair` | `9/16`      |
| `gain`       | `TwoStageGain.two_stage_risk`                                | `321/125`   |

Each line checks one closed rational instance and is not a new general proof. What each scalar is, and what the line leaves out:

- `even`: the least equal individual error of four readers when the parity of all the bits is optimal with error `1/100`, `δ + (1 − 2δ)/(2n)`. The point theorem adds, from the general theorem, that two laws with this error exist. Python reads the error of a reader from the sixteen-word table it builds at that floor; it does not check that no smaller error is possible.
- `spectral`: the gain of the rational projector `accept axes` on the pair `rho`, `tau` in dimension three. That `2` is the maximum over all effects is the second conjunct of the point theorem, from `spectral_maximum`; Python recomputes the gain from the matrices, not the maximality.
- `witness`: the monomial `137 g⁴ H⁴ N²` at `g = 6`, `H = 4`, `N = 1`, the integer form of the two-word example matrix. This compares a single constant. The point theorem states that a certificate within this bound exists; neither side exhibits it or measures its size here.
- `diagonal`: the squared gain of the gate `diag(1, −i, 1)` on `diag(1, i, 2)`. That `16` is the maximum is the second conjunct, from `sufficient`. Python gets the value from its own decision of `maximum_iff`.
- `rank`: `|x|² |y|² = 3/4` for the rank-one matrix with one row `(1/2, 1/2, 1/2)`. That no gate over ℚ(i) is maximal is the second conjunct, from `maximum_iff`. Python recomputes the value from a factorization of the matrix.
- `separation`: the difference `5/16 − 527/1744` between the wrong masses of the majority vote and of the rational joint effect on three copies. Python computes the difference of the two gains, the joint one from the projector and the majority one from the closed formula `y (3 − y²)/2`. The bound `5/16` on the error sum, for PPT effects and the trees and product measurements the theorem names, is in Lean only.
- `harmonic`: the infidelity `1 − f` of the harmonic multiplier at `a = 3/5`, `b = 0`. The point theorem adds the linear sample bound at this pair for every joint effect; Python recomputes the scalar only.
- `choi`: the entry `(00, 00)` of the Choi matrix of the channel `third`. The point theorem adds, from `choi_iff`, that this matrix is Hermitian and positive. That `1/3` is not a sum of two rational squares, so that one unweighted Kraus operator is not enough, is `Universe.ChoiKraus.third_no_single` and is not in the contracts.
- `product`: `V²` of the rational joint gate `halvedGate` on two independent `halved` blocks. It factors over ℂ, but no product of rational local isometries attains this value. That exclusion is the last clause of the contract `Universe.ProductOptimum.halved_pair` and Python does not check it. The bound `V² ≤ 9/16` for every isometric gate is the first clause of that contract and the second of `Universe.BatchPoints.product_point`. It comes from `product_upper`, not from `product_maximum`, whose hypotheses fail here: `3/4` is not a sum of two rational squares. Python builds the gate itself and computes the trace on the full matrix.
- `gain`: the risk of the two-stage scheme with the rule `largest`, threshold `1/2`, two trials per axis in the first stage and one in the second, at gain `3/5`. Lean derives it from `two_stage_risk`; Python enumerates both stages without the formula. One value of `m`, not the affine law in `m`.

`universe/batch_points.py` recomputes the ten outputs with the Python modules of the rows. `tests/test_batch_points.py` perturbs each output separately, and `tests/test_points.py` compares the entire table with Lean. The internal comparison above leaves priority open.

## 2. Reproducibility record

This is a local run on one machine, made by the project itself. It is not hosted CI and not an independent reproduction. It was made on the commit that introduces this file; the commit that adds this record changes this section only.

| Item                   | Value                                                                                                                                                                 |
| ---------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Commit                 | `55030963afabf00cb40d19197e21f20b5a3aced5` on branch `worktree-agent-a76c0cc178a134360`, parent `7aa50a1`; `git describe`: `v2.0.0-rc.2-37-g5503096`                  |
| Tree                   | `8df77baa623e65addeb70b855af3b275cf28428a`, clean working tree                                                                                                        |
| Date                   | 22 December 2026                                                                                                                                                      |
| System                 | Linux 7.3.6 x86_64                                                                                                                                                    |
| Lean                   | 4.34.1 (commit `5045d0056413266e57c625dcd7c365b10e377c52`), Lake 5.0.0, as pinned by `lean-toolchain`; no Mathlib in the core                                         |
| Python                 | 3.11.17 and 3.14.10, each in a fresh environment made by `./check-pythons.sh` with `uv` 0.13.12                                                                       |
| Python tools           | `ruff` 0.17.7 and `mypy` 2.4.1, pinned in `pyproject.toml`; `pytest` 9.2.0 in the development environment (`uv pip list`), the fresh environments resolve `pytest>=8` |
| Formatter for Markdown | `prettier` 3.8.1 through `npx`, Node 26.14.0                                                                                                                          |

| Gate                | Command                                                                    | Result                                                                                           |
| ------------------- | -------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------ |
| Lint, format, types | `ruff check .`, `ruff format --check .`, `mypy`                            | passed on 3.11 and 3.14; 188 files formatted, 57 source files typed                              |
| Markdown format     | `prettier --check "**/*.md"`                                               | passed                                                                                           |
| Python suite        | `pytest -q tests`                                                          | 1088 passed on 3.11.17, 1088 passed on 3.14.10                                                   |
| Certificate         | `python -m universe`                                                       | exit 0, 113/113 lines                                                                            |
| Lean core           | `lake build --wfail`                                                       | 79 jobs, no warning; repeated from an empty `.lake/build`                                        |
| Axiom audit         | `lake env lean Audit.lean`                                                 | 7509 theorems rooted at `Universe`, no axiom besides `propext`, `Classical.choice`, `Quot.sound` |
| Contracts           | built by `lake build`                                                      | 184 contracts, type and axioms of every theorem the certificate cites                            |
| Python–Lean parity  | `lake exe points` against `points.txt` with `diff`, `tests/test_points.py` | no difference; 177 keys compared as exact fractions                                              |
| Both versions       | `./check-pythons.sh`                                                       | last line `ok: 3.11 3.14`                                                                        |

Not part of this run, and recorded elsewhere:

- **Hosted CI.** GitHub Actions did not run on this commit. Its result has to be reported separately when it is available.
- **The Mathlib package `descent/`.** It was not built and not audited here, and this change does not touch it. Its compilation, the Mathlib revision and its axiom audit are recorded in [the realizability audit](../researches/realizzabilita-audit.md). A record for a release has to repeat that build on the release commit.
- **`verify.sh`.** Not run here.

Before a release this record has to be repeated on the release commit, with the `descent/` build and the hosted result next to it.

## 3. What still blocks a stable 2.0

Nothing in this file changes version metadata, creates a tag or proposes a release. These items of issue #94 are open:

- **Review of this promotion.** Approved by delegation on 30 December 2026, see the [record above](#internal-promotion-review-30-december-2026). The post-RC5 arithmetic work is reviewed separately. A reviewer should compare each certificate line with its point theorem and each contract with the general theorem it names.
- **External scientific review.** No independent reviewer has examined the results or the [prior-art review](../papers/prior-art-review.md). Originality of any mathematical statement is not established; the formal engineering (exact kernels, contracts, shared points) and the mathematical content have to be assessed separately. Three working manuscripts are the material for such a review: [`arithmetic-attainment`](../papers/arithmetic-attainment/README.md), [`minimum-joint-affinity`](../papers/minimum-joint-affinity/README.md) and [`recovery-objectivity`](../papers/recovery-objectivity/README.md). They compile with Tectonic, and on 28 December 2026 they were read twice against the Lean statements by the project itself, as were the ten modules added after `v2.0.0-rc.4`; that is an internal review.
- **Independent reproduction.** Every record so far, including the one above, was produced by the project on its own machines. A reproduction by someone else, from a fresh clone, is missing.
- **Open research issues.** [#88](https://github.com/gianlucamazza/universe/issues/88) is closed: its checklist is covered by `Universe.StateMinimality`, `Universe.PsdDecision`, `Universe.PrincipalMinors` and `Universe.PsdShrink`, without an external review. [#89](https://github.com/gianlucamazza/universe/issues/89), [#90](https://github.com/gianlucamazza/universe/issues/90), [#91](https://github.com/gianlucamazza/universe/issues/91), [#92](https://github.com/gianlucamazza/universe/issues/92) and [#93](https://github.com/gianlucamazza/universe/issues/93) are open. The [adopted scope](release-2.0-scope.md#adopted-scope) says which parts of each are in the candidate.
- **Hosted CI.** Not available for the record above. It has run since 25 December 2026: the `check` workflow passed on the tagged `v2.0.0-rc.4` commit `204b413` (run 51845292291, after one rerun of the `descent` job, whose first attempt failed on a 503 while downloading elan). It also passed on the tagged `v2.0.0-rc.5` commit `d1c03a9` (run 52363653488), where `verify.sh` passed in clean clones: 1683 tests on Python 3.11.17 and 3.14.10, 10343 `Universe` and 83 `Descent` theorems audited. A stable release still needs the hosted result on its own release commit.
- **Release change.** Version metadata, the citation file, the research note and the changelog are synchronized only in a dedicated, approved release pull request. No automatic stable release or merge.
