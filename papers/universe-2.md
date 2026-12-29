# Universe 2.0: recovery, records and phase identification

[Guida in italiano con esempi e prove brevi](guida.md)

Research release candidate 2.0.0-rc.5, 28 December 2026.

For a standalone working manuscript with the scoped implication chain,
counterexamples and an evidence map pinned to main on 28 December 2026,
see [Recovery, Objectivity and Phase Identifiability: scoped inequalities
and counterexamples, with pointers to machine-checked rational statements](recovery-objectivity/main.pdf)
([LaTeX source](recovery-objectivity/main.tex), [reproduction](recovery-objectivity/README.md)).
The historical RC4 certificate counts below are unchanged.

This note describes the
mathematical model implemented in the repository, not a cosmology or a
claim of new physical laws. Arithmetic in the kernel is exact over
Gaussian rationals. A general Lean theorem is not a proof of Python
source correctness; the independently computed certificate points are
finite regressions.

## 1. Model and allowed operations

Consider two normalized pure branches u and v, controlled by a system
qubit. The apparatus is split into accessible words A and inaccessible
words B. A recovery operation applies a controlled unitary W to A,
leaving B unchanged. The complex gain is g = ⟨u, Wv⟩ and the squared
visibility is V² = |g|². Equal-prior decoding of the branch is a different
task from identifying an unknown phase. In particular a diagonal
pointer record is not a full reduced density matrix.

See [the recovery map](../researches/recupero-sintesi.md) for precise
statements and hypotheses, and [the 1.0 note](qubit.md) for the
underlying kernel.

## 2. Recoverability and arithmetic

`Universe.Recoverability.levels` characterizes the existence of a
nonzero recovered signal and the existence of perfect recovery in the
same representation. A nonzero cross matrix is the first condition;
equality of the hidden reduced states gives the second. These are
distinct levels.

**All finite dimensions.** An accessible word is a basis configuration.
For k unrestricted accessible qubits there are 2ᵏ such words. Put C = Gᵀ
to write the gain as tr(UC). The complex optimum t = (tr √(C†C))²
is also the supremum for gates over ℚ(i). A maximum exists over ℚ(i)
exactly when t = x² + y² for rational x and y, even at deficient rank.
See [Descent.maximum_iff](../descent/Descent/Criterion.lean).
A nonzero signal, perfect recovery and attainment of the best available
gain answer three separate questions.

For two accessible words, let G be the 2×2 cross matrix, F the sum of
the squared moduli of its entries, and D = |det G|². The real supremum
of V² is F + 2√D. This is the squared trace norm of the cross matrix,
and for a two-dimensional accessible space it is the erasure bound of
Miatto et al. (2014), cited in section 6. The rational threshold theorem
`Universe.RationalCut.cut` constructs a rational unitary beating
every rational threshold strictly below that bound, including when
no maximizing rational unitary exists. The attainment criterion
`Universe.VisibilityOptimum.criterion` requires a rational δ ≥ 0
with δ² = D, and F + 2δ to be a sum of two rational squares.
The criterion is exact, not a floating-point tolerance.

Examples: the maximum 576/625 is attained by an explicit rational
gate; another matrix has supremum 3/4, no maximizing rational gate,
and a concrete gate reaching 121/162. See
[the optimum](../researches/ottimo-due-dimensioni.md) and
[the rational cut](../researches/taglio-razionale.md).

## 3. Records, information and phase

Assume equal branch priors, normalized nonnegative finite laws P and Q
for the inaccessible records, and compatible contributions G(x) with
|G(x)|² ≤ P(x)Q(x). Let

- B = Σₓ√(P(x)Q(x)) be the classical affinity;
- I = (1/2)Σₓ (P(x)−Q(x))²/(P(x)+Q(x)), with zero contribution
  when the denominator vanishes;
- e be the equal-prior decision error of a specified branch decoder.

`Universe.JointReaders.visibility_bound` bounds V by the affinity
(using rational upper witnesses).
`Universe.ObserverInformation.readers_visibility` establishes V² + I ≤ 1.
`Universe.DecoderRobustness.decoder_information` and
`Universe.DecoderRobustness.decoder_visibility` give

```text
(1−2e)² ≤ I
V² ≤ 1−I ≤ 4e(1−e).
```

Both steps can be strict at once: with uneven conditional errors the
affinity ceiling lies strictly below `4e(1−e)`
(`Universe.JointScope.uneven_errors`). These statements do not require independent records. When only a
certified upper error δ ≤ 1/2 is known, substitute δ in the final bound.
The affinity is a ceiling, not a guarantee of an achievable gain.

For n fresh copies, fixed gain and two unit phases z,w, the average
phase decision error ε of a common adaptive quadrature strategy
(including finite hypothesis-independent rational mixtures) satisfies

```text
4(1−2ε)² ≤ n V² |z−w|² ≤ n · 4δ(1−δ) |z−w|².
```

The formal statements are `Universe.DecoderRobustness.decoder_samples`
and `Universe.DecoderRobustness.decoder_mixed_samples`. This is a
necessary sample bound, not a sufficient protocol. If V = 0, the
phase cannot be distinguished by this model of quadrature sampling.
Unknown gain, correlated copies, and general collective measurements
are outside this theorem. For independent copies the standard
Helstrom bound already covers collective measurements. Since the
second candidate, the library proves it for any number of copies of equal modulus
(`Universe.CollectiveCopies.joint_sharp`).

## 4. Why joint information does not imply objectivity

Copies and parity records can have equal joint information while
having different accessibility to a proper fragment. See
`Universe.RecordSeparation.separation`. At fixed symmetric individual
error e the minimum squared joint affinity for two arbitrary correlated
binary records is min(4e², e(1−2e)); the minimum for three or more
is zero. The first is an elementary extremal computation over laws
with fixed marginals, whose closed form we did not find elsewhere; the
second is the parity construction. These results concern probability-law bounds and arbitrary
correlations, not locality of preparation.

At e = 9/25, the least two-reader squared affinity bound is 63/625,
whereas an explicit state has actual squared visibility
63/625 − 18/600625. This does not violate the affinity result: actual
visibility can be lower than its own upper bound. Three equally
accurate readers admit disjoint branch laws, exact joint decoding
and zero compatible gain. The noisy parity family interpolates between
joint decoder errors while holding individual error fixed. Its
symmetric law mixing is not a demonstration of a physical noise channel.

See [three readers](../researches/tre-lettori.md),
[independence](../researches/indipendenza-lettori.md) and
[decoder robustness](../researches/robustezza-decodificatori.md).
Order-independent allocation and unequal errors are covered by
`Universe.ShapleyReaders.readers_share` and `Universe.TwoUnequalReaders.least_cut`.
See the [candidate audit](candidate-audit.md) for the scope of the minimum.

## 5. Measurement

For rational qubit effects, additivity plus four specified calibrations
fixes the response; three are insufficient. This is known: it is the
rational step of the Gleason-type theorems of Busch (2003) and of
Caves, Fuchs, Manne and Renes (2004), and the count four is the
dimension of the 2×2 Hermitian matrices. The relevant theorems are
`Universe.EffectsGeneral.unique` and
`Universe.EffectsGeneral.three_not_enough`. This does not derive the
calibrations from dynamics or select a unique experimental outcome.
The third candidate has the theorem in any dimension, with n²
calibrations (`Universe.EffectsDimension.unique`). The necessity of all n² values concerns arbitrary additive responses, not normalized positive states: the latter have trace one and therefore one fewer independent linear parameter. The general rational positivity converse, the normalized state criterion, and sufficiency of n² − 1 grid calibrations given normalization are formalized in `Universe.EffectsState`. It also proves that n² − 1 is exact for normalized states (`Universe.StateMinimality.minimal_count`) and that the elimination decides positivity (`Universe.PsdDecision.psd_iff`); the Python function is tested against it, not formally linked.

**Mixed states.** For a difference of states with a rational spectral
decomposition into nonzero pairwise orthogonal vectors, the projector
onto the nonnegative part attains the sum of positive eigenvalues.
This also covers noncommuting states satisfying that hypothesis.
Without such a decomposition the module supplies bounds from witnesses.
See [Universe.SpectralCut.spectral_maximum](../Universe/SpectralCut.lean).

## 6. Prior art and scope of contribution

- Englert (1996), [Fringe Visibility and Which-Way Information](https://doi.org/10.1103/PhysRevLett.77.2154): visibility versus path distinguishability precedes this project.
- Fuchs and van de Graaf (1999), [Cryptographic Distinguishability Measures](https://arxiv.org/abs/quant-ph/9712042): classical and quantum distance/fidelity comparisons provide the background to the decoder inequality.
- Watrous, [The Theory of Quantum Information](https://johnwatrous.com/wp-content/uploads/TQI.pdf): Uhlmann's theorem and trace norms provide the complex-amplitude optimization background.
- Schmutz (2008), [Rational Points on the Unit Sphere](https://doi.org/10.2478/s11533-008-0038-4): density of Gaussian-rational unitary matrices predates the rational threshold construction.
- Le and Olaya-Castro (2019), [Strong Quantum Darwinism and Strong Independence](https://arxiv.org/abs/1803.08936), with their [2021 reply to a comment](https://arxiv.org/abs/2101.10756), which concedes that one expression for strong independence was only necessary: objectivity of quantum records is not merely collective distinguishability.
- Miatto, Piché, Brougham and Boyd (2014), [The optimal bound of quantum erasure with limited means](https://arxiv.org/abs/1410.2313): the bound F + 2√D for a two-dimensional accessible space.
- Busch (2003), [Quantum states and generalized observables: a simple proof of Gleason's theorem](https://arxiv.org/abs/quant-ph/9909073), and Caves, Fuchs, Manne and Renes (2004), [Gleason-Type Derivations of the Quantum Probability Rule for Generalized Measurements](https://arxiv.org/abs/quant-ph/0306179): additivity on effects gives the trace rule, also for qubits and over rational fields.
- de Oliveira, Ishii and Lin (2021), [Robust Aggregation of Correlated Information](https://arxiv.org/abs/2106.00088): with known marginal experiments and an unknown joint law, the least informative joint experiment for a binary state is the Blackwell supremum of the marginals. This gives the largest joint affinity of readers with fixed individual errors; the smallest one for two readers was [not found](prior-art-readers.md).
- Börgers, Hernando-Veciana and Krähmer (2013), [When are Signals Complements or Substitutes?](https://mpra.ub.uni-muenchen.de/29124/): the same joint laws of two binary signals, classified by the value of information.
- Ay, Polani and Virgo (2019), [Information Decomposition based on Cooperative Game Theory](https://arxiv.org/abs/1910.05979): cooperative-game allocations of information precede the reader contribution on `main`.

A [claim-by-claim review](prior-art-review.md) classifies each result as
known, a corollary, or not found elsewhere. Not found elsewhere, and
elementary: the attainment criterion over ℚ(i) and the closed form of the
two-reader minimum. The block-parity states are, up to Hadamard gates, the
Shor-code example of [Riedel (2017)](https://arxiv.org/abs/1608.05377),
which counts one record per block; the count under an error threshold was
[not found](prior-art-redundancy.md).

The project contribution is a small explicit rational model, precise
computable witnesses, negative examples and a machine-checked chain
of statements with independent exact numerical regressions. Originality
of any particular mathematical formulation is not established by this
note. No experimental validation or new law of physics is claimed.

## 7. Executable evidence and release boundary

| Snapshot    | Certificate lines | Shared points | Change in coverage                                        |
| ----------- | ----------------: | ------------: | --------------------------------------------------------- |
| v2.0.0-rc.2 |                98 |           135 | 16 research instances, 40 research keys                   |
| v2.0.0-rc.3 |               113 |           177 | 15 more instances, 42 more keys                           |
| v2.0.0-rc.4 |               113 |           177 | 14 new modules outside the certificate                    |
| v2.0.0-rc.5 |               137 |           201 | One instance per RC4 module and per 10 additional modules |

A line records a checked instance. A key identifies a value compared
across implementations. Neither counts general proofs. For the mapping
to type contracts and tests see [release gates](../plans/release-2.0-gates.md)
and [PR #58](https://github.com/gianlucamazza/universe/pull/58).
Keep historical rows fixed. At each candidate add a row and compare the
certificate and point counts with that tag before updating the release note.

Run `./check-pythons.sh` (Python 3.11 and 3.14), the pinned Lean
toolchain, `lake env lean Audit.lean`, and `lake exe points | diff - points.txt`. The audit checks the transitive axioms of every theorem declaration rooted at the Universe namespace. Lean's standard
axioms are permitted; `sorryAx` and additional postulates are not.

The second candidate adds results that the first one listed as
open: the least bound for readers with unequal errors
(`Universe.TwoUnequalReaders.least_cut`), an order-independent
contribution of each reader (`Universe.ShapleyReaders.readers_share`),
and the estimate of the coherence with an unknown gain
(`Universe.UnknownGain.amplitude_risk`), explicit noise channels
(`Universe.NoiseChannels.bit_flip_mixing`), and the qutrit form of the
calibration theorem (`Universe.EffectsQutrit.unique`). It also adds the arithmetic criterion
for rational maxima in any dimension, in the separate Mathlib package
`descent/` (`Descent.criterion`, `Descent.maximum_iff`), with a
[draft preprint](arithmetic-attainment/main.tex).

The candidate is not the final 2.0 release. The remaining criteria are
tracked in [the 2.0 plan](../plans/universe-2.md) and
[the scientific roadmap](../plans/scientific-roadmap.md). In particular,
the third candidate contains [multi-record noise](../researches/rumore-registri.md),
[block effects and threshold cuts](../researches/spettro-ridondanza.md)
and [general-dimensional calibration uniqueness](../researches/effetti-dimensione.md).
The fourth candidate adds the principal-minor criterion in any dimension
(`Universe.PrincipalMinors.psd_iff_minors`), the threshold cut for commuting
mixed states (`Universe.MixedCut.diagonal_cut`) and the modules listed in
[the release gates](../plans/release-2.0-gates.md). The threshold cut for
general noncommuting mixed states above dimension two without the rational spectral hypothesis, the review of the
latest certificate promotion and an independent external review of novelty
remain open.
