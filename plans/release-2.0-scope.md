# Universe 2.0 candidate scope and evidence

**Scope adopted for the next candidate on 30 December 2026. Stable release blocked.** The maintainer delegated the decision to two AI-assisted readings, by Claude and OpenAI Codex, made separately and then compared. It is not an external review. Baseline [RC5](https://github.com/gianlucamazza/universe/tree/d1c03a9663ec03227c816eaf20cb3a189d9987fe). The [review register](release-2.0-review.md) says how the candidate commit is fixed. No RC6 tag exists. See also the [release gates](release-2.0-gates.md).

## How to read the evidence

Run `python -m universe.certificate.evidence > evidence.tsv` from the checkout. The index joins the section and exact line name to the Python verdict, reviewed-map contract names, point lemmas and rational keys. It exits unsuccessfully on a failed line. An empty key list is normal for symbolic checks. The CLI's historical `[dimostrato]` records the line's own success condition.

- The 82 stable rows include algebraic certificates with cofactor reconstruction and finite checks. The 55 research rows test closed instances. The 95 stable and 106 research keys are scalar comparisons, sometimes several per row. A scalar may only be an input to a bound.
- The [map](../universe/lean_map.py) and [contracts](../Contracts.lean) check types and references. Five auxiliary point lemmas contribute values without their own entry in that row's contract. The [index](../universe/certificate/evidence.py) records those dependencies separately. The [Lean table](../Universe/Points.lean) and [Python table](../universe/points.py) compute values independently.
- Core claims use exact arithmetic, mainly ℚ(i). The time results concern finite partial sums and explicit tail estimates. See [the counterexample in Recovery](../Universe/Recovery.lean) for why bounds at consecutive truncation orders need not halve.
- [Descent](../descent/Descent.lean) uses Mathlib for the general arithmetic arguments. Neither its theorems nor the core contracts certify the Python implementation, the interpretation of a measurement, or an experiment in nature.

## In the tree, outside the candidate

One commit contains more than the candidate claims. Building and auditing a module does not promote its results.

- **Candidate claims.** The 137 certificate rows, the items marked Include below and the post-RC5 [completeness](../descent/Descent/CertificateCompleteness.lean) and [enclosure](../descent/Descent/AttainmentContracts.lean) theorems. The last two have no certificate row.
- **Descent extensions.** [Spectral](../descent/Descent/Spectral.lean), [Fields](../descent/Descent/Fields.lean), [RootFromCut](../descent/Descent/RootFromCut.lean) and [Line](../descent/Descent/Line.lean) are imported by `Descent.lean`, so the build and the axiom audit cover them. The first three have a [separate review packet](../audits/spectral-review/README.md). Line is an alternative proof that the criterion does not need.
- **Exploratory code.** For #89 and #91, [rational joint-effect bounds](../researches/effect-bracket.md) give finite witnesses and a convergence argument on paper. Formal convergence and general endpoint attainment remain open. For #92, [joint channel recovery](../researches/canali-kraus.md#recupero-con-accesso-congiunto-alle-uscite) reduces the output-only problem to the matrix classifier. Its precision budget can leave the result undecided.
- **Reading material.** The pages and the explorer under `docs/` are teaching material with their own tests.

## Adopted scope

Numbers follow the GitHub checklist order on 29 December 2026. **Include** puts a bounded claim in the candidate. **Hold** needs evidence from outside the project. **Defer** moves work to separate research. **Withdraw** drops a claim that a counterexample refutes. Including a claim does not settle its originality, and each issue stays open until its checklist is satisfied.

### [#89](https://github.com/gianlucamazza/universe/issues/89) · Fragments and redundancy

1. **Include** the disjoint block-parity count in [RedundancyCount](../Universe/RedundancyCount.lean) and the missing-bit obstruction in [BlockEffects](../Universe/BlockEffects.lean). Check both count inequalities and thresholds, including equality at one half.
2. **Include** pure-state cuts and the mixed-state cut under a rational spectral decomposition of the difference, including noncommuting examples. [SpectralCut](../Universe/SpectralCut.lean) also gives bounds and a specific irrational supremum. **Defer** general closure of the bounds without this decomposition. One example cannot establish it.
3. **Hold** until the reviewer checks [mask and block tests](../tests/test_redundancy_count.py) and [spectral examples](../tests/test_spectral_cut.py) against an independent trace or projector calculation. Include unequal lengths and boundary errors. Rational squared amplitudes are covered separately. Defer arbitrary irrational squares.
4. **Include** binary Shapley values and pair dividends as attribution. The higher-order dividend identities in [ShapleyReaders](../Universe/ShapleyReaders.lean) are included as algebra. Local readability and decoding the whole record are separate properties. **Defer** other outcome alphabets and any operational reading of higher orders.
5. **Hold** the originality assessment against [Darwinism and SBS](../papers/prior-art-redundancy.md). Review formal changes and reproductions separately.

### [#90](https://github.com/gianlucamazza/universe/issues/90) · Arithmetic attainment

1. **Include** rational record-law realization via [FourSquares](../Universe/FourSquares.lean). A rational unitary attaining a supremum is a different existence question. The [arithmetic manuscript](../papers/arithmetic-attainment/README.md) lists the hypotheses.
2. **Include** the Gaussian rational attainment criterion `Descent.criterion` as the main review target. **Hold** its endorsement for an independent Mathlib build, axiom audit and checks of zero, singular, invertible odd-dimensional and two-square obstruction cases. Compare the exact field and normalization in `Descent.criterion` with the stated optimum.
3. **Include** [strict-threshold completeness](../descent/Descent/CertificateCompleteness.lean) in Mathlib and the restricted [witness size bound](../Universe/WitnessBound.lean). **Defer** arbitrary-rank complexity, a Mathlib-free general proof and other coefficient fields. Existence gives no algorithmic size bound.
4. **Hold** for replay of [oracle cases](../tests/test_attainment_oracle.py) and [general certificates](../tests/test_general_certificate.py), including non-diagonal inputs and altered witnesses. [Checked enclosures](../descent/Descent/AttainmentContracts.lean) require their premises. Exhausting a search budget must return unknown. These post-RC5 results have no new CLI row.

### [#91](https://github.com/gianlucamazza/universe/issues/91) · Collective measurements

1. **Include** [independent-copy bounds](../Universe/CollectiveHarmonic.lean) under the stated admissibility and fidelity hypotheses. Check unequal moduli directly.
2. **Include** [three-copy separation and cut](../Universe/CollectiveSeparation.lean) for the stated pair and strategy classes. The joint side is a strict irrational upper bound and one rational witness close to it. No sequence approaching the bound is proved. Distinguish rational attainment, approximation and complex optima. **Defer** universal sharpness for arbitrary copy counts.
3. **Hold** for independent checks of [boundary cases](../tests/test_collective_copies_boundaries.py), [joint examples](../tests/test_collective_joint.py) and [separation](../tests/test_collective_separation.py). Include zero and identical states, correlated or entangled inputs, and multi-outcome measurements. Record coverage gaps individually.
4. **Hold** for statement-level comparison with fidelity, Helstrom and discrimination-of-copies literature. The [scope note](../papers/joint-theorem-scope.md) gives the starting hypotheses. Treat the bounds as formalizations pending review.

### [#92](https://github.com/gianlucamazza/universe/issues/92) · Noise and gain

1. **Include** specific correlated flip and damping results in [CorrelatedRecords](../Universe/CorrelatedRecords.lean) and the hypotheses of [ProductOptimum](../Universe/ProductOptimum.lean). Require trace preservation, and state for each result which outputs and environments are accessible. **Defer** a universal optimum over arbitrary correlated Kraus channels.
2. **Include** coherence estimation in [UnknownGain](../Universe/UnknownGain.lean), and the calibrated two-stage risk and zero-gain obstruction in [TwoStageGain](../Universe/TwoStageGain.lean). Distinguish identifying the product of gain and phase from identifying phase. **Withdraw** phase recovery with an unrestricted unknown gain. Equal products of gain and phase hide different phases, as in `Universe.JointScope.unknown_gain_blind`.
3. **Hold** for independent replay of [Kraus](../tests/test_kraus_channels.py), [correlated](../tests/test_correlated_records.py) and [estimator](../tests/test_two_stage_gain.py) examples. Include wrong gain, vanishing gain, unequal moduli and inaccessible environments. Retain the negative results.
4. **Defer** extensions that are not proved. **Withdraw** interpretations that the counterexamples above refute. Additions need their own proof, tests and review.

### [#93](https://github.com/gianlucamazza/universe/issues/93) · Scope and originality

1. **Include** the [hypothesis and implication table](../papers/joint-theorem-scope.md). Specify access, fresh copies, priors, decoder, gain and measurement class. The results are conditional one-way bounds. The manuscript's Proposition 1 has a prose proof.
2. **Include** the [exact counterexamples](../Universe/JointScope.lean) with [Python regressions](../tests/test_joint_scope.py). Check each converse separately, including copies versus parity, perfect inaccessible records, correlated copies, unequal errors and zero or unknown gain.
3. **Hold** for a human comparison of [the prior-art register](../papers/prior-art-review.md), [reader extrema](../papers/prior-art-readers.md), [block redundancy](../papers/prior-art-redundancy.md) and [arithmetic descent](../papers/arithmetic-attainment/prior-art.md). Require precise theorem or equation references.
4. **Hold** all priority claims. Use known, corollary, new formalization, candidate novel result, or unresolved per statement. The real trace-norm bound is known. The exact arithmetic criterion and heterogeneous minimum are candidates. Unverified comparisons remain unresolved.
5. **Hold** publication until the reviewed [synthesis](../papers/universe-2.md) and any corrections agree with the accepted scope. Track extensions independently.

## Promotion review

The internal part of this procedure is [recorded](release-2.0-gates.md#internal-promotion-review-30-december-2026). An outside reviewer can repeat it. Use the TSV in certificate order. Check the first 16 research rows against the RC2 baseline, then each of the 15 RC3 additions and the 14 plus 10 later rows in the [promotion tables](release-2.0-gates.md). Check the type, domain, assumptions, instance, keys and perturbation test separately. The later arithmetic changes require the separate #90 review above. Record each exception and resolution against the exact row or theorem in the review report. Mechanical agreement alone does not approve a row.

## Internal reading of the promoted instances

This source comparison accompanies the [internal promotion review](release-2.0-gates.md#internal-promotion-review-30-december-2026). It records interpretation risks for the reviewer. The tests of [RC3](../tests/test_research_certificate.py) perturb inputs and functions. The [later tests](../tests/test_batch_points.py) perturb individual outputs. Neither establishes that the statement of a contract is the intended scientific claim.

### Units and normalization

The archived Italian labels abbreviate several different quantities. Use the actual definition of each key before quoting a number.

| Key                                              | Printed quantity | Interpretation                                                                                                                                                                                                                               |
| ------------------------------------------------ | ---------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `research.samples.error`                         | `2/5`            | Sum of the two conditional errors. Equal-prior risk is `1/5`.                                                                                                                                                                                |
| `research.collective.error`                      | `11/16`          | [Two-copy error sum](../Universe/CollectiveMeasurements.lean). Equal-prior risk is `11/32`. The gain key holds `(1 − 11/16)²`.                                                                                                               |
| `research.ncopies.vote`                          | `26/125`         | [Three-copy vote error sum](../Universe/CollectiveCopies.lean). Equal-prior risk is `13/125`.                                                                                                                                                |
| `research.blocks.error`, `research.blocks.blind` | `72/25`, `4`     | [Block error sums](../Universe/BlockEffects.lean) with trace 4. Divide by twice the trace to get `9/25` and `1/2`.                                                                                                                           |
| `research.batch.spectral`                        | `2`              | Difference of responses of two [trace-four ensembles](../Universe/SpectralCut.lean). Normalizing both gives `1/2`.                                                                                                                           |
| `research.batch.separation`                      | `9/872`          | Difference of error sums `5/16 − 527/1744`. This compares a local optimum with a particular joint effect.                                                                                                                                    |
| `research.batch.product`                         | `9/16`           | The [halved pair](../Universe/ProductOptimum.lean) admits a rational joint gate. Its local factors after normalization are not rational. The label excludes products of **rational local isometries**. It does not imply an entangling gate. |

### What the comparisons establish

For the 15 [RC3 point statements](../Universe/ResearchPoints.lean), read the following alongside the [Python checks](../universe/certificate/research.py). The names below omit the suffix `_point`.

- `maximum` and `polar` distinguish the gain from its square, and an attained upper bound from the separate obstruction at `3/4`. They use a particular positive root.
- `collective`, `joint_copies` and `tightness` check a two-copy equality, a strict majority-vote inequality and a strict unequal-modulus bound respectively. The universal effect quantifiers belong to Lean.
- `records` and `kraus` distinguish the purified ceiling `16/25` from the damped gate value `9/25`. Equal classical laws can give different rotated responses. `adaptive` checks two risks and a bound for one pair, without enumerating strategies.
- `blocks` and `redundancy` use the layout `[2,2,1]`. The count witnesses at `8/25`, `9/25` and `1/2` are 0, 3 and 5. The general threshold statement needs the full theorem.
- `dimension` and `state` use additivity and calibration, with normalization supplying a missing diagonal in the second case. `minimal` compares two qubit states. The quantifier over every shorter calibration list is in Lean.
- `psd` tests negative and singular pivots and rejects a skew matrix. `realization` exhibits the ancilla construction for a specific law. The general four-square proof is separate.

For the 24 [batch statements](../Universe/BatchPoints.lean), the [Python side](../universe/batch_points.py) checks one scalar per row. The additional contracted proposition may have a different scope.

- Of the first 14, `minor`, `shrink`, `parity`, `mixed`, `scale`, `fidelity`, `majority`, `overlap`, `bell`, `flip`, `channel` and `risk` have scalar point conclusions. In particular, a negative Bell form witnesses a failure of positivity after extension, and the channel key is a squared Frobenius norm. The `redundancy` and `four` point theorems also assert a count and a four-square representation.
- Of the last 10, `even`, `spectral`, `witness`, `diagonal` and `rank` have further existence, optimality, size or obstruction clauses. The witness key is a bound at a fixed input, not a measured witness length.
- `separation` and `gain` return scalar differences or risks. `harmonic`, `choi` and `product` also state a sample inequality, matrix properties and a universal upper bound, respectively. The strict comparison with rational local products is in `ProductOptimum.halved_pair`, beyond the two contracts on the product row.
