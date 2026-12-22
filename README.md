# universe

[![check](https://github.com/gianlucamazza/universe/actions/workflows/check.yml/badge.svg)](https://github.com/gianlucamazza/universe/actions/workflows/check.yml)

A tiny quantum universe in which every law is a proved theorem.

## In plain words

Quantum mechanics describes a world with three ingredients: the states it can be in, the rule by which those states change in time, and what can be observed. This repository starts with one qubit and builds up to systems of qubits. The kernel uses **exact arithmetic**. For continuous time it computes finite series and proves bounds on the circle and composition errors.

Every result is checked twice, by two independent implementations:

- a Python program, the certificate, recomputes it with exact fractions and fails if anything is off;
- a Lean 4 proof is checked by a machine.

They check at different levels: Python checks finite samples of some statements that Lean proves for arbitrary inputs.

![Map of the project: states, law and observation, each law checked by Python and by Lean](papers/figures/mappa.svg)

**Nothing here is new physics.** Every statement is textbook quantum mechanics. What is new is the object: a small model with explicit assumptions. Squared amplitudes define the weights. The model derives the apparatus readings and does not select a single outcome.

### Where it is going

Version 1.0 is complete; what "complete" means here is in [`plans/roadmap.md`](plans/roadmap.md). Each step has its own section below.

1. **One qubit in time.** It evolves without losing probability, and the measurement probabilities add up to 1.
2. **Several qubits together.** Two systems combine into one, and the order in which three are grouped does not matter.
3. **The observer inside.** Measurement is no longer an axiom: an apparatus qubit interacts with the system, and its reading, decoherence and agreement between observers are proved.
4. **Dynamics of measurement.** The interaction comes from a Hamiltonian, measurement comes in degrees, the update rule is a theorem, and energy, time composition and change of basis behave as they should.
5. **An observer on an observer.** Wigner reads a friend who has read the system; undoing the friend helps only before the record is copied.
6. **Any number of qubits.** The structural theorems hold for every `n`.
7. **Continuous time.** The angle enters through the cosine and sine series, with an explicit, proved bound on the error.
8. **Two kernels, one set of numbers.** Every rational point the Python certificate prints is also printed by Lean, and a test compares them.
9. **Towards 2.0.** What an observer inside the model can recover from the records: the first batch is proved, not yet in the certificate. See [Towards 2.0](#towards-20) and [`plans/universe-2.md`](plans/universe-2.md).

The model does not simulate our universe, and it does not try to. It is a laboratory where the parts of a physical theory can be made exact one at a time.

### Glossary

The words of quantum mechanics, as this model uses them:

| Term             | In plain words                                                                                                         |
| ---------------- | ---------------------------------------------------------------------------------------------------------------------- |
| qubit            | the simplest quantum system, with two possible outcomes, `0` and `1`                                                   |
| amplitude        | one of the two numbers `α`, `β` that describe a qubit; complex numbers, not probabilities                              |
| Born weight      | the probability of an outcome: the squared size of its amplitude, `\|α\|²` or `\|β\|²`                                 |
| superposition    | a state with both amplitudes nonzero: neither outcome is settled yet                                                   |
| `X`, `Φ`, `Obs`  | the three ingredients of the model: the states, the law of motion, the observation                                     |
| `U`              | one step of the law of motion, a 2×2 matrix that turns the amplitudes                                                  |
| unitary          | a step that never changes the total probability, `U†U = I`; every law of motion here is one                            |
| Hamiltonian      | the energy of the system, which generates the law of motion                                                            |
| `c`, `s`         | the cosine and sine of the angle the state is turned by, kept as letters with `c² + s² = 1`                            |
| `n`              | the axis the state is turned about, a vector of length one                                                             |
| entanglement     | two systems linked so that neither has a state of its own                                                              |
| `CNOT`           | the gate that copies a qubit's `0` or `1` into a second qubit that starts at `0`; on a superposition it entangles them |
| apparatus, probe | a qubit that interacts with the system and keeps a record of it                                                        |
| fan-out          | several apparatuses copying the same system                                                                            |
| reduced state    | what one part of a larger system looks like on its own; the partial trace computes it                                  |
| coherence        | the off-diagonal entries of the reduced state: the "both at once" part                                                 |
| decoherence      | the loss of coherence once the system has been recorded somewhere else                                                 |
| purity           | `1` for a state known exactly, less than `1` for a mixture of possibilities                                            |
| linear entropy   | `1 − purity`: how mixed a state is                                                                                     |
| no-signalling    | acting on one part cannot change the odds seen on another part                                                         |
| projector, `Π₀`  | the question "is the outcome `0`?" written as a matrix                                                                 |
| effect           | a more general yes/no question, answered with a weight between `0` and `1`                                             |
| overlap          | how much a probe's response resembles doing nothing: `1` leaves no record, `0` is a perfect record                     |
| Pauli string     | one of `I`, `X`, `Z`, `XZ` on each qubit; together they are a basis for every operation on those qubits                |
| interference     | amplitudes that add up; destructive when they cancel and the signal is lost                                            |
| Wigner's friend  | an observer (the friend) who is in turn observed by another (Wigner)                                                   |

The words of the proofs:

| Term         | In plain words                                                                                                      |
| ------------ | ------------------------------------------------------------------------------------------------------------------- |
| certificate  | the Python program `python -m universe`, which recomputes every claim with exact fractions                          |
| Lean         | a proof assistant: a program that checks every step of a mathematical proof                                         |
| free ring    | polynomials with no rule imposed: an identity there holds for every value of the letters                            |
| `gC`, `gN`   | the two rules `c² + s² − 1` and `nx² + ny² + nz² − 1`: the angle is on the circle, the axis has length one          |
| `gA`         | the rule that the amplitudes are normalized, `\|α\|² + \|β\|² − 1`                                                  |
| `δ`          | the single defect `gC + s² gN`: `U†U − I`, `UU† − I` and `det U − 1` are built from it, so all vanish on the circle |
| ideal        | everything that is zero once some rules hold; "in the ideal `(gC, gN)`" means "zero on the circle"                  |
| cofactors    | the receipt of a proof: they show exactly how an identity follows from the rules                                    |
| `3/5`, `4/5` | a point on the circle from the 3-4-5 triangle, where every prediction becomes an exact fraction                     |
| `C_N`, `S_N` | the cosine and sine series cut off at degree `N`: exact fractions when the angle `φ` is a fraction                  |
| `r_N`        | the proved bound on how far `(C_N, S_N)` can be from the circle                                                     |

## Getting started

Requirements: Python 3.11 or later, and Lean 4 through [elan](https://github.com/leanprover/elan) (the version is pinned in `lean-toolchain`). The model uses no Mathlib or numerical libraries. For local checks install the Python development group and Prettier 3.8.1, or use npx for Prettier.

```sh
pip install -e . --group dev   # pytest, pinned ruff and mypy (pip ≥ 25.1)
python -m universe        # the Python certificate
lake build                # the Lean proofs and the reviewed contracts
lake exe points           # the rational points, as Lean computes them
./check.sh                # every gate, as in CI
./check-pythons.sh        # every gate on Python 3.11 and 3.14, fresh environments
```

`python -m universe` exits 0 only when every line holds: an algebraic identity holds when the remainder is zero and the free-ring cofactors rebuild the original polynomial, and the angle lines when their bounds hold on the rationals they check. It prints 82 lines, each marked `[dimostrato]`. `lake build` typechecks the library `Universe` and the library `Contracts`, which checks the type and the axioms of every theorem the certificate cites (see [`plans/contracts.md`](plans/contracts.md)).

**Two kernels, one set of numbers.** The kernels never call each other; their numbers meet in `points.txt`, one line `key re im` per rational point, 95 of them. `lake exe points` prints it from `Universe.Points.table`, where every entry is a `def` whose body is the left-hand side of a point theorem, tied to it by `example : entry = value := theorem`: the printed number is the proved one. `universe/points.py` builds the same table from the values the certificate computes for its own lines, and `tests/test_points.py` compares the two as exact fractions. Every rational result the certificate prints is a key; only the inputs `1/2` and `4/5` are not. The file is generated, never edited.

`./check.sh` runs every gate of CI locally: Ruff from the development group, mypy on `universe/`, prettier on the Markdown, the unit tests in `tests/`, the certificate, `lake build --wfail` (warnings fail the build; `autoImplicit` is off), and `lake exe points | diff - points.txt`. Three tests guard the documentation: `tests/test_lean_citations.py` fails when Python or the docs cite a `Universe.*` name that Lean does not declare, `tests/test_doc_counts.py` fails when a doc quotes the wrong number of certificate lines, and `tests/test_lean_map.py` fails unless every certificate line is mapped, in `universe/lean_map.py`, to Lean theorems that exist. GitHub Actions runs the same gates on every push, with actions pinned by commit SHA and kept current by Dependabot. When Actions cannot run, `./check-pythons.sh` on the merged branch is the reference: it runs `./check.sh` once per Python version of the workflow, each in a fresh environment.

## Repository layout

| Path              | Content                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 |
| ----------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `universe/`       | the Python certificate: `ring.py` (exact scalars, quotient, cofactors), `ontology.py`, `dynamics.py`, `epistemology.py`, `observer.py`, `interaction.py`, `angle.py`, `qubits.py` (states of `n` qubits), `records.py` (partial probes), `recovery.py` (partial undo of records), `effects.py` (calibrated diagonal effects), `partial_recovery.py`, `objectivity.py`, `identifiability.py`, the recoverability experiments (`interference.py`, `record_reversal.py`, `fragment_criterion.py`, `local_recovery.py`, `rational_recovery.py`, `access_ceiling.py`, `visibility_bounds.py`, `visibility_search.py`, `readers.py`, `sampling.py`, `phase_estimator.py`), `proofs.py`, `points.py` (the rational points), `lean_map.py` (certificate line → Lean theorems), `worlds/qubit.py`, `__main__.py` |
| `Universe/`       | the Lean library, one module per layer: `Ring`, `Quotient`, `Series`, `Angle`, `Dynamics`, `Qubit`, `Epistemology`, `Evaluation`, `Ontology`, `Composition`, `Qubits`, `Observer`, `Symmetry`, `Interaction`, `Points`, and for 2.0 `Reduced`, `Records`, `Redundancy`, `Recovery`, `Effects`, `PartialRecovery`, `Objectivity`, `Identifiability`, `Interference`, `FragmentBudget`, `RecordReversal`, `FragmentCriterion`, `LocalRecovery`, `RationalRecovery`, `AccessCeiling`, `VisibilityBounds`, `VisibilityCut`, `Recoverability`, `Coherence`, `JointReaders`, `ReaderIndependence`, `ObserverContribution`, `FiniteIdentifiability`, `AdaptivePhase`, `PhaseEstimator`; `Main.lean` is `lake exe points`                                                                                       |
| `Contracts.lean`  | the reviewed contracts: for every certificate claim, the expected Lean proposition and its allowed axioms                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               |
| `points.txt`      | the rational points both kernels print, generated by `lake exe points`                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  |
| `tests/`          | unit tests of the Python side and the documentation guards                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              |
| `.github/`        | the CI workflow and the Dependabot configuration                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        |
| `papers/qubit.md` | the formal note: which identity lives in which ideal                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    |
| `papers/figures/` | the figures, hand-written SVG                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           |
| `researches/`     | arguments behind single results                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         |
| `plans/`          | work plans: executed, in progress, and the roadmap to 1.0                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               |

The README is in English. The notes in `papers/` and `researches/`, the docstrings and the certificate output are in Italian.

## How the proofs work

**In short.** Every claim is turned into "this expression equals zero". The model has two rules, `c² + s² = 1` (the angle lies on the circle) and `|n| = 1` (the axis has length one). A proof is a receipt that shows how to build the expression out of those rules, so anyone can check it by multiplying it out, with no trust and no approximation.

The universe is the triple `(X, Φ, Obs)`. `X` is a finite-dimensional state space. `Φ` is `exp(−i φ n·σ)`, written in closed form as `U = c I − i s H` with `H = n·σ`; `c` and `s` stay symbols, bound only by `c² + s² = 1` and `|n| = 1`. `expCoeff_hamiltonian` is what licenses that closed form: `H² = I`, so the series of `exp` collapses to cosine and sine. Two representations are the same universe when an isomorphism commutes with `Φ` and `Obs`.

A statement is a polynomial identity. It is proved when its left side minus its right side reduces to zero under the rules, and the proof keeps the **cofactors**: the free-ring expansion `p = Σ fᵢ gᵢ` that rebuilds the polynomial from the rules. Python exhibits those cofactors and checks the expansion. Lean proves the same identities for every polynomial over a monomial of eighteen named exponents (`c s nx ny nz` for the law, eight for the amplitudes of two qubits, `c2 s2` for a second time step, `mx my mz` for a second axis). States of `n` qubits do not widen it: they are trees of polynomials, and their theorems hold for every state. `Universe.Dynamics.reduce_complete` is the converse: membership in `(gC, gN)` means every coefficient of the remainder is zero. Cofactors are a witness, and they are not unique. Neither certificate is extracted from the other.

The statements separate by the rules they need:

- **free ring**, no rule: `H† = H`, `|z|² = re(z)² + im(z)²`, `⟨ψ|Π₀|ψ⟩ = |α|²`, the tensor identities, `CNOT² = I`, decoherence, the apparatus reading the Born weights, two observers agreeing;
- **`(gC, gN)`**, the circle and the axis, one defect `δ = gC + s² gN`: `U†U = I`, `UU† = I`, `det U = 1`, norm preservation, `P(0) + P(1) = 1` on evolved `|0⟩`, no-signalling;
- **`(gC, gN, gA)`**, adding normalized amplitudes: `P(0) + P(1) = 1` on a generic state, and `1 − purity = 2|α|²|β|²` after the apparatus records the system;
- **`(gN)`** alone: two time steps about one axis make one (`evolution_compose`);
- **`(gC, gC2)`** and **`(gC, gN, gC2, gM)`**, with the rules of a second time step and a second axis: the composed angle stays on the circle, and a product of rotations about two axes stays unitary.

The rational point `c = 3/5`, `s = 4/5`, `n = eₓ` turns those polynomials into fractions: `δ` evaluates to zero there, and `9/25`, `16/25` are the squares of `3/5`, `4/5`.

## One qubit

**In short.** A qubit is a pair of numbers, its amplitudes, whose squares give the odds of its two outcomes. The law of motion turns this pair without changing its total length, so the odds always add up to 1. At the angle whose cosine is `3/5` and sine `4/5`, every prediction is an exact fraction: `9/25` for one outcome, `16/25` for the other.

`U†U − I`, `UU† − I` and `det U − 1` lie in `(gC, gN)` with the same cofactors `gC + s² gN`. `literal_sandwich` gives the literal modulus `‖Uψ‖²` and the sandwich `ψ†(U†U)ψ` the same coefficients for every matrix, so `literal_evolution_norm` and `literal_sphere` carry the ideal memberships onto `‖Uψ‖² − ‖ψ‖²` and `‖Uψ‖² − 1`. Python reduces those polynomials, and the sphere line uses `certify_extra` to add `gA` next to the two rules of the ring.

`keepX` and `keepZ` specialize the axis; `specX_pmul` and `specZ_pmul` make that a ring homomorphism. Along x the coefficients of `gN` vanish and the circle remains: `P(0) = 1 − s²`, `P(1) = s²`. Along z, `|0⟩` is an eigenstate: the second amplitude is the zero polynomial and `P(0) = 1`.

![The circle and the point 3/5, 4/5](papers/figures/cerchio.svg)

| reading                  | P(0)   | P(1)  |
| ------------------------ | ------ | ----- |
| along x                  | 1 − s² | s²    |
| along z                  | 1      | 0     |
| c = 3/5, s = 4/5, n = eₓ | 9/25   | 16/25 |

**Energy is conserved.** `U = c I − i s H` commutes with `H` already in the free ring, since `UH` and `HU` are both `c H − i s H²` (`evolution_commutes_hamiltonian`). So `U†HU = U†UH`, and `⟨Uψ|H|Uψ⟩ − ⟨ψ|H|ψ⟩` lies in `(gC, gN)` for every amplitude (`energy_conserved`). At the rational point `⟨0|H|0⟩` is `0` along x and `1` along z, before and after the evolution.

**Time composes.** Two steps of the law are one step: `U(c₁, s₁) U(c₂, s₂) = U(c₁c₂ − s₁s₂, s₁c₂ + c₁s₂)` modulo `gN` alone (`evolution_compose`). The group law does not use the circle; staying on it does, with `c² + s² − 1 = (c₂² + s₂²) gC₁ + gC₂` (`compose_circle`). `(3/5, 4/5)` composed with itself is `(−7/25, 24/25)`, and `U²|0⟩ = −7/25 |0⟩ − 24/25 i |1⟩`, evaluated in Lean by `evalAt2`, which also reads `c2 s2` (`point_compose`).

![Time composes: the point (3/5, 4/5) twice is (−7/25, 24/25)](papers/figures/tempo.svg)

**Continuous time.** Without Mathlib there are no reals to hold `cos φ`, so the angle enters through the series. For rational `φ`, `C_N(φ) = Σ_{k≤N} cosCoeff k · φᵏ/k!` and `S_N(φ)` are rationals (`Universe.Angle`). The terms obey a discrete derivative, `(m+1) c_{m+1} = −x s_m` and `(m+1) s_{m+1} = x c_m`, and from it the addition law holds degree by degree, for every `m`, `x`, `y` (`angle_add_cos`, `angle_add_sin`); `xᵐ/m!` obeys the same law with the same proof (`exp_add`). With `y = −x` every degree from `1` to `N` cancels in `C_N² + S_N²`, so `C_N² + S_N² − 1` is an explicit tail (`circle_tail`) bounded by `r_N(φ) = Σ_{N<m≤2N} (2|φ|)ᵐ/m!` (`circle_bound`). The same band bound gives the group law: `C_N(x + y)` differs from `C_N(x) C_N(y) − S_N(x) S_N(y)` by at most `Σ_{N<m≤2N} (|x| + |y|)ᵐ/m!` (`group_bound_cos`, `group_bound_sin`). Once `2|φ| ≤ (N + 2)/2`, each successive summand within a fixed tail is at most half the preceding one, and `r_N(φ) ≤ 2 (2|φ|)^{N+1}/(N+1)!` (`remainder_small`). Successive bounds need not halve. At `φ = 3/4`, `r₂/r₁ = 11/16` (`Universe.Recovery.remainder_counterexample`). At `(c, s) = (C_N(φ), S_N(φ))` along `eₓ`, `U|0⟩` has amplitudes `C_N` and `−i S_N`, Born weights `C_N²` and `S_N²`, and their sum is `1` within `r_N` (`angle_born`). At `φ = 1`, `N = 8`: `C₈ = 4357/8064`, `S₈ = 4241/5040`, `C₈² + S₈² − 1 = −6991/1625702400`, `r₈ = 373426/212837625` (`circle_eight`).

![Continuous time: the partial sums walk onto the unit circle, and the gap stays inside the bound](papers/figures/angolo.svg)

**Two axes, and order.** Rotations about different axes compose too. The product of two Pauli matrices is `(n·σ)(m·σ) = (n·m) I + i (n×m)·σ` with no rule at all (`pauli_product`), and so `U(c₁, s₁, n) U(c₂, s₂, m) = a I − i (b·σ)` in the free ring, with `a = c₁c₂ − s₁s₂ (n·m)` and `b = s₁c₂ n + c₁s₂ m + s₁s₂ (n×m)` (`evolution_compose_axes`). With `m = n` it gives back the same-axis law, modulo `gN` (`compose_axes_same`). The product is still a rotation: `a² + |b|²` is the product of the two norms in the free ring (`axes_norm_free`, Euler's four-square identity), so `a² + |b|² − 1` lies in `(gC, gN, gC2, gM)`, with `gM` the rule of the second axis (`compose_axes_norm`). The term `n×m` changes sign with the order: at `n = eₓ`, `m = e_z` and `(3/5, 4/5)` twice, `UₙUₘ|0⟩` and `UₘUₙ|0⟩` differ in the amplitude of `|1⟩`, `−16/25 − 12/25 i` against `16/25 − 12/25 i`, with the same Born weights `9/25` and `16/25` (`point_axes`, `rotations_noncommute`).

![Two rotations in two orders: the amplitude of |1⟩ changes sign in its real part, the weights do not](papers/figures/assi.svg)

**A change of basis is the same universe.** For any matrix `V` with `V†V = I`, `V(Uψ)` equals `(VUV†)(Vψ)` (`conj_evolution`), and the Born weights of `Vψ` in the basis `V|k⟩` equal those of `ψ` (`conj_born`): the rotated description evolves and observes exactly like the original, which is the identity principle of the kernel. With `V†V = I` modulo `(gC, gN)` the same holds modulo the ideal (`conj_evolution_rel`, `conj_born_rel`), so it applies to the symbolic law itself, `V = U` (`conj_evolution_law`, `conj_born_law`). At the rational point, `V(U|0⟩) = −7/25 |0⟩ − 24/25 i |1⟩` (`point_conj_evolution`).

## Several qubits

**In short.** Two qubits together are described by four numbers, three by eight, `n` qubits by `2ⁿ`: one for each combination of outcomes. Evolving one qubit does not change the odds of the others, and the order in which you group the qubits does not matter. These facts are proved for every number of qubits at once, not checked one size at a time.

The cell of `|i⟩ ⊗ |k⟩` is `2·i + k`. `kronecker_ui_gen` is `(U ⊗ I)(|ψ⟩ ⊗ |φ⟩) = (U|ψ⟩) ⊗ |φ⟩` for every second factor, and `marginal_left_gen` multiplies the Born weights by `‖φ‖²`; on a generic factor that scale is removed by the cofactor of `gA`. Python compares the case `|φ⟩ = |0⟩`, where the scale is the constant `1`.

Three qubits can be grouped two ways. `tensor_assoc` says the two groupings are the same eight amplitudes, and `tensor_assoc_ui` and `tensor_assoc_ui_right` say that evolving the first factor commutes with the grouping. `tensor_assoc_obs` gives the two groupings the same Born weights.

![The two parenthesizations and U on the first factor](papers/figures/quadrato.svg)

The cell of `|i⟩ ⊗ |j⟩ ⊗ |k⟩` is `4·i + 2·j + k` in both constructions. Three copies of evolved `|0⟩` at the rational point fill the eight cells: each bit `0` contributes `9/25`, each bit `1` contributes `16/25`, and the eight weights sum to 1.

![Eight cells of three copies of evolved ground state](papers/figures/celle.svg)

**Any number of qubits.** A state of `n` qubits is a perfect binary tree (`QState n`): the root splits on the first qubit, and the `2ⁿ` leaves are the amplitudes, in the cell order above. A gate on qubit `k` (`applyAt`) mixes the leaves that differ only in that bit, so each pair is one qubit, and every proof is an induction on the tree. For every `n` and every state:

- the evolution on any qubit keeps the norm, modulo `(gC, gN)` (`norm_applyAt`), and leaves the Born weights of every other qubit unchanged (`no_signalling_at`);
- gates on different qubits commute (`applyAt_comm`);
- the state of one qubit, the partial trace over the others (`reduceAt`), has its Born weights on the diagonal (`reduceAt_diag`), and on a product state it is `‖rest‖² |ψ⟩⟨ψ|` (`reduceAt_product`);
- `n` observers coupled to one system give `α|0…0⟩ + β|1…1⟩` (`fanout_ghz`), every pair of them agrees (`fanout_agree`), and the system decoheres to its Born weights (`fanout_decoherence`).

The two- and three-qubit structures are the cases `n = 2` and `n = 3`: their no-signalling and reduced-product theorems are now corollaries of these. Python checks the same facts on generic states up to four or five qubits.

![Any number of qubits: a state is a tree, and a gate on qubit k mixes pairs of leaves](papers/figures/qubits.svg)

## The observer inside

**In short.** To observe a qubit, let a second qubit copy it. After the copy the two are linked (entangled). Looked at on its own, the first qubit loses its "both at once" part, and the copy shows exactly the odds the textbook rule predicts. Two copies never disagree, and acting on a copy afterwards sends no signal to the system. Nothing about measurement is assumed: it follows from the copy. With a second observer, Wigner, an observation can still be undone, but only until someone copies the record.

**Entanglement.** `CNOT` swaps the cells `|10⟩` and `|11⟩`. On `|ψ⟩ ⊗ |0⟩` it gives `α|00⟩ + β|11⟩`. The determinant `a₀a₃ − a₁a₂` of every product state is the zero polynomial (`product_det`); after `CNOT` it is `α β`, which at the rational point is `−12/25 i`. So `CNOT(Φ|0⟩ ⊗ |0⟩)` is not a product (`point_not_product`).

![CNOT couples the system to an apparatus: before it the amplitude grid is a product, after it the state is entangled](papers/figures/cnot.svg)

**The interaction is a dynamics.** `CNOT` is not posited: it comes from the interaction Hamiltonian `G = |1⟩⟨1| ⊗ (n·σ)`. `G` is not an involution, but `G³ = G` (`generator_cube`), and `expCoeff_idem` collapses `exp(−iφ a)` for any such `a` to `(1 − a²) + cos φ · a² − i sin φ · a`. On `G` that is the controlled evolution `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U` (`controlled_from_hamiltonian`). At the rational point `c = 0`, `s = 1`, `n = eₓ`, `U = −i X`, and the controlled evolution is `CNOT` up to a local phase (`cnot_point`); the computational basis weights agree on the prepared input (`cnot_point_born`). The phase is relative. Applying this phased gate twice changes the sign of the control-1 sector. A compensating +i on that sector recovers the ideal gate used below (`Universe.Recovery.phased_twice`, `Universe.Recovery.compensate_control`).

**Decoherence and the pointer.** `reduceLeft` is the partial trace over the apparatus. Before `CNOT` the system keeps the coherence `α β̄`. After `CNOT` both off-diagonals are the zero polynomial and the diagonal is the Born pair (`decoherence`). `pointer_born` reads the same weights on the apparatus, for evolved `Φ|ψ⟩`: the observation is now that theorem, not an axiom. The system's purity drops from 1 to `337/625` at the rational point.

![Decoherence: the system before and after CNOT, and the apparatus reading the Born weights](papers/figures/decoerenza.svg)

**Measurement comes in degrees.** With the controlled evolution as coupling, the system's coherence is multiplied by `conj(⟨0|U|0⟩)`, with `⟨0|U|0⟩ = c − i s nz`, while its Born weights stay put modulo `(gC, gN)` (`partial_coherence`, `partial_diagonal`). Along x, for `ψ = Φ|0⟩` at the rational point, the coherence is `(12/25 i)·c` and the purity `337/625 + (288/625)·c²` (`partial_reading`): from no coupling to full measurement, `1`, `11017/15625`, `337/625`.

![Partial measurement: the coupling comes from a Hamiltonian, and its angle sets how much the system decoheres](papers/figures/misura-parziale.svg)

**Reading the pointer.** What is the system after the apparatus has been read? Projecting the apparatus on `|k⟩` (`condition`) leaves `(α, 0)` for `k = 0` and `(0, β)` for `k = 1`, with norms equal to the Born pair (`luders`). The update rule, the textbook "collapse", is a theorem here. A second apparatus coupled to the conditioned system reads the same outcome with the same weight and the other with weight zero (`repeatable`).

**Two observers.** With a second apparatus, either order of the two `CNOT` gates gives `α|000⟩ + β|111⟩`. The Born weight of every cell where the two pointers differ is the zero polynomial (`observers_agree`).

![Two apparatuses on the same system: only 000 and 111 occur, so A and B never disagree](papers/figures/osservatori.svg)

**No signalling.** Evolving the apparatus alone leaves every Born weight of the system unchanged, modulo `(gC, gN)`, for every two-qubit state: each of the system's blocks evolves like one qubit, so the difference is `‖Uγ‖² − ‖γ‖²` (`no_signalling_any_0`, `no_signalling_any_1`). The apparatus's own weights do change.

![No signalling: the system's weights stay 9/25 and 16/25 while the apparatus's change](papers/figures/segnale.svg)

**Wigner's friend.** A friend measures the system (`cnot01`); Wigner, outside the lab, reads the friend (`cnot12`). The result is `α|000⟩ + β|111⟩`, the same state as two apparatuses on the system, so reading the friend is reading the system and the two never disagree (`chain_is_fanout`, `chain_agree`). For Wigner the friend is a quantum system: applying the friend's `CNOT` again restores `|ψ⟩ ⊗ |0⟩ ⊗ |0⟩` and the coherence `α β̄` (`friend_undone`). Once Wigner has copied the record, the same operation leaves `α|000⟩ + β|101⟩`: the system stays diagonal and Wigner still reads the Born pair (`copy_irreversible`, `wigner_keeps_record`). With access to both records, undoing the copy and then the friend's gate restores any three-qubit input (`Universe.Recovery.restore_all_records`). At the rational point the purity is `1` in the first case and `337/625` in the second (`point_undone`, `point_copied`). A unitary on the friend's or on Wigner's qubit changes none of the system's weights, for every state of three qubits (`no_signalling_friend`, `no_signalling_wigner`). Whether a measurement has happened is, in the kernel, a relation between the system and the copies of its record; [`researches/misura.md`](researches/misura.md) says what this does and does not settle.

![Wigner's friend: undoing the friend restores coherence before the copy, not after](papers/figures/wigner.svg)

## Towards 2.0

**In short.** Once a system has been recorded, what can an observer inside the model get back? If every record can be undone, everything comes back. If even one perfect record stays out of reach, the system's "both at once" part is gone. Weak records erase it only partly, by one factor per record. And the rule that turns an observation into a probability needs one calibration: additivity alone does not fix it. Decoherence alone does not make a record public: what matters is how the record is written. And a phase that no single output shows can be read from correlations between outputs. Finally, which records must be touched to see interference again has an exact answer: enough that the untouched ones no longer tell the branches apart. With signs, flips alone can cancel each other, and a phase gate is needed.

The first 2.0 batch asks what an observer inside the model can recover from the records. These results are proved in Lean and reproduced by the Python tests; they are not yet lines of the certificate.

**The whole reduced state is local.** A gate with `U†U = I` on another qubit leaves all four entries of a qubit's reduced state unchanged, coherences included, for every `n` (`no_signalling_full`). The negative control selects one probe outcome with `Π₀`. The resulting matrix has trace `369/625`, the probability of that outcome. Its changed diagonal describes an unnormalized branch and does not imply signalling.

![A unitary on the probe preserves the system’s reduced state. Selecting outcome zero gives an unnormalized branch.](papers/figures/ridotto.svg)

**Partial probes.** Fresh probes that each answer `(u, v)` on branch 1 multiply the system's coherence by `conj(u₁ ⋯ uₙ)`, for any list, complex overlaps included (`Records.coherence`); normalized answers keep the diagonal (`Records.diagonal`). One probe is the Hamiltonian interaction already in the model (`one_record`).

![Fresh partial probes: each one multiplies the coherence by its overlap, 12/25 · (3/5)ⁿ](papers/figures/sonde.svg)

**Partial access.** Copy the basis value of a normalized system into perfect records, then undo the `CNOT` of the records you can reach. Undoing all of them restores the state (`full_access`); one record left behind leaves the system diagonal (`one_missing`), with linear entropy `2|α|²|β|²` (`linear_entropy`).

![Partial access to three perfect records: only undoing every record gives the coherence back](papers/figures/accesso.svg)

**Effects need a calibration.** On rational diagonal effects, additivity gives `f(x, y) = x f(1, 0) + y f(0, 1)` (`Effects.diagonal`). With `f(1, 1) = 1`, the two coefficients sum to one. The responses `x` and `y` both qualify and disagree on `Π₀` (`nonunique`). Setting `f(1, 0) = p` then fixes the response `x p + y (1 − p)` (`calibrated`).

![Diagonal effects: additivity fixes the response once one projector is calibrated](papers/figures/effetti.svg)

**Recovery after partial access.** Combine the two: fresh probes, each written by a gate `U` with `U†U = I`, then undone with `U†` wherever the observer has access. The system's coherence is multiplied by the overlaps of the inaccessible probes only (`PartialRecovery.reduced_formula`), and the purity follows for any finite list and any access mask (`purity_formula`). Full access gives the original coherence back (`full_access`); one perfect record out of reach erases it (`perfect_left`).

**Decoherence is not objectivity.** Write the pointer bit into two disjoint registers in two ways: as copies, `|00⟩` or `|11⟩`, or as parity, `h(|00⟩ + |11⟩)` or `h(|01⟩ + |10⟩)` with `h = (1 + i)/2`. The system ends up the same in both cases (`Objectivity.system`). With copies, each register alone gives the bit and the two always agree (`copies_agree`). With parity, each register alone looks the same for both bits (`same_fragment`), so no local decoder exists (`no_local_decoder`); only the XOR of the two readings gives the bit (`joint_parity`).

![Copies and parity leave the same decohered system; only copies can be read from one register](papers/figures/oggettivita.svg)

**A hidden phase.** The isometry `a|0⟩ + b|1⟩ ↦ a|00⟩ + b z|11⟩` hides a phase `z`. Each output alone has the same state for every `z` (`local_equal`), and no adaptive protocol that reads one output per fresh trial can tell two phases apart (`adaptive_equal`). Together, with `a = b = (1 + i)/2`, the correlations `XX` and `XY` are the real and imaginary parts of `z` (`reconstruct`), so `z` is determined (`identifiable`); `+i` and `−i` are the example (`witness`).

![A hidden phase: invisible to each output alone, read off exactly by the joint correlations XX and XY](papers/figures/fase.svg)

**Recovering the interference.** Once the system has been recorded, an observer who can reach some of the records applies one gate, controlled by the system, and asks how much of the coherence comes back. The answer comes in levels, each with an exact condition. The [map of the results](researches/recupero-sintesi.md) collects them with their examples.

| Level                                    | Exact condition                                                                        | Lean                                                      |
| ---------------------------------------- | -------------------------------------------------------------------------------------- | --------------------------------------------------------- |
| Some signal: the phase can be identified | the unreached records do not tell the branches apart: their Gram matrix `G` is nonzero | `Recoverability.signal_iff`, `LocalRecovery.recovery_iff` |
| Full recovery                            | the unreached records look the same on both branches; the gate exists over ℚ(i)        | `RationalRecovery.full_iff`                               |
| The best value in between                | checkable lower and upper bounds; the supremum can be irrational and never reached     | `VisibilityBounds.upper`, `VisibilityCut.cut`             |
| A reader left intact                     | a reader with error `ε` limits the visibility to `V² ≤ 4ε(1 − ε)`                      | `Interference.threshold`, `FragmentBudget.budget_bound`   |

`Recoverability.levels` states the first two levels on the same branches. Signs matter: two writings with the same pointer probabilities can differ in what a flip recovers (`RecordReversal.signed_loss`). In signed parity the flip `X` adds `−1` and `1` and gets nothing, while `XZ` subtracts them (`LocalRecovery.flips_cancel`). The squared signals of the `4ᵏ` Pauli strings always add up to `2ᵏ Σ|G|²` (`LocalRecovery.parseval`), so a signal that cancels on one string survives on another.

![Signed parity: the flips cancel, the string XZ recovers the signal, and the squared signals add up to 2 Σ|G|²](papers/figures/interferenza.svg)

## What is proved

**In short.** How to read the tables: each row is one fact. "Python" says how the certificate checks it, "Lean" names the theorems that prove it. A fact with both has been verified twice, by programs that share no code.

Every row is a line of the certificate, a Lean theorem, or both. "certificate" means `python -m universe`.

### Ring

| Fact                                                | Python                                        | Lean                                                                                                                                  |
| --------------------------------------------------- | --------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------- |
| Gauss arithmetic, `i² = −1`, `(1+i)(1−i) = 2`       | `universe.ring.Gauss`                         | `Universe.Ring`, `Universe.Ring.Gauss.one_add_i_mul_one_sub_i`                                                                        |
| Quotient `c² + s² = 1`, `\|n\| = 1`, with cofactors | `reduce_witness`, driven by `Ring.set_square` | `Universe.Quotient.reduce_sound`, `Universe.Dynamics.reduce_complete`, `Universe.Dynamics.inIdeal_gC`, `Universe.Dynamics.inIdeal_gN` |
| Evaluation respects coefficients and products       | `Poly.evaluate`                               | `Universe.Evaluation.eval_polySame`, `Universe.Evaluation.eval_pmul`                                                                  |

### Law

| Fact                                                                                                         | Python                                   | Lean                                                                                                                                                                                                                                                                   |
| ------------------------------------------------------------------------------------------------------------ | ---------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `exp(−i φ a) = cos φ · 1 + (−i sin φ) · a` when `a² = 1`                                                     | cited                                    | `Universe.Series.expCoeff`                                                                                                                                                                                                                                             |
| `C_N² + S_N² − 1` is the tail `T_N`, and `\|T_N\| ≤ r_N`; at `φ = 1`, `N = 8` the four rationals are exact   | certificate                              | `Universe.Angle.circle_tail`, `Universe.Angle.circle_bound`, `Universe.Angle.exp_add`, `Universe.Angle.circle_eight`                                                                                                                                                   |
| The addition law of the cosine and sine terms, at every degree; the same for `xᵐ/m!`                         | certificate                              | `Universe.Angle.angle_add_cos`, `Universe.Angle.angle_add_sin`, `Universe.Angle.exp_add`                                                                                                                                                                               |
| The group law of the partial sums within an explicit tail; terms halve within a tail if `2\|φ\| ≤ (N + 2)/2` | certificate                              | `Universe.Angle.group_bound_cos`, `Universe.Angle.group_bound_sin`, `Universe.Angle.remainder_small`                                                                                                                                                                   |
| The qubit at `(C_N(φ), S_N(φ))` along `eₓ`: Born weights `C_N²`, `S_N²`, summing to `1` within `r_N`         | certificate                              | `Universe.Angle.angle_born`, `Universe.Angle.angle_half`                                                                                                                                                                                                               |
| `H = n·σ`, with `Y = [[0, −i], [i, 0]]`                                                                      | `universe.dynamics.pauli`                | `Universe.Qubit.hamiltonian_pauli`                                                                                                                                                                                                                                     |
| `H† = H` in the free ring                                                                                    | certificate                              | `Universe.Qubit.hamiltonian_dagger`                                                                                                                                                                                                                                    |
| `H² = I`, `H³ = H`, `H⁴ = I` in the quotient                                                                 | certificate                              | `Universe.Qubit.hamiltonian_sq`, `Universe.Qubit.hamiltonian_cube`, `Universe.Qubit.hamiltonian_fourth`                                                                                                                                                                |
| The collapse of the series on `H`                                                                            | closed form                              | `Universe.Qubit.expCoeff_hamiltonian`                                                                                                                                                                                                                                  |
| `U†U − I`, `UU† − I`, `det U − 1`, cofactors `gC + s² gN`                                                    | certificate                              | `Universe.Qubit.evolution_unitary`, `Universe.Qubit.evolution_unitary_rev`, `Universe.Qubit.evolution_det`                                                                                                                                                             |
| `‖Uψ‖² = ‖ψ‖²` on a generic state                                                                            | certificate, by `reduce`                 | `Universe.Epistemology.literal_evolution_norm`                                                                                                                                                                                                                         |
| `UH = HU` in the free ring; `⟨Uψ\|H\|Uψ⟩ = ⟨ψ\|H\|ψ⟩` in `(gC, gN)`                                          | certificate                              | `Universe.Symmetry.evolution_commutes_hamiltonian`, `Universe.Symmetry.energy_conserved`                                                                                                                                                                               |
| A unitary change of basis commutes with `Φ` and `Obs`                                                        | certificate                              | `Universe.Symmetry.conj_evolution`, `Universe.Symmetry.conj_born`, `Universe.Symmetry.conj_inverse`, `Universe.Symmetry.point_conj_evolution`, `Universe.Symmetry.point_conj_born`, `Universe.Symmetry.conj_evolution_law`, `Universe.Symmetry.conj_born_law`          |
| `U(φ₁) U(φ₂) = U(φ₁ + φ₂)` modulo `gN`; the composed angle stays on the circle                               | certificate                              | `Universe.Symmetry.evolution_compose`, `Universe.Symmetry.compose_circle`, `Universe.Symmetry.point_compose`                                                                                                                                                           |
| Two axes: the Pauli product, `U(n) U(m) = a I − i (b·σ)` free, still unitary, order matters                  | certificate                              | `Universe.Qubit.pauli_product`, `Universe.Symmetry.evolution_compose_axes`, `Universe.Symmetry.compose_axes_same`, `Universe.Symmetry.axes_norm_free`, `Universe.Symmetry.compose_axes_norm`, `Universe.Symmetry.point_axes`, `Universe.Symmetry.rotations_noncommute` |
| `ψ†(U†U)ψ − ‖ψ‖²` in `(gC, gN)`, any amplitudes                                                              | same coefficients, by `literal_sandwich` | `Universe.Qubit.evolution_norm`                                                                                                                                                                                                                                        |

### Observation

| Fact                                                            | Python                                         | Lean                                                                                                            |
| --------------------------------------------------------------- | ---------------------------------------------- | --------------------------------------------------------------------------------------------------------------- |
| `P(0) + P(1) = 1` on evolved `\|0⟩`                             | certificate                                    | `Universe.Epistemology.ground_prob_sum`                                                                         |
| `\|z\|² = re(z)² + im(z)²`, imaginary part zero, any polynomial | certificate                                    | `Universe.Epistemology.modulus_squares`, `Universe.Epistemology.modulus_imag_zero`                              |
| `P(0)` and `P(1)` have rational coefficients                    | certificate                                    | `Universe.Epistemology.columnBorn_real`, `Universe.Epistemology.ground_prob_real`                               |
| `⟨ψ\|Π₀\|ψ⟩ = \|α\|²`, `Π₀ = diag(1, 0)`                        | certificate                                    | `Universe.Epistemology.projector_born`                                                                          |
| `‖Uψ‖² − 1` in `(gC, gN, gA)` on a generic state                | `certify_extra`                                | `Universe.Epistemology.sphere_prob_sum`, `Universe.Epistemology.literal_sphere`                                 |
| Axis x: `P(0) = 1 − s²`, `P(1) = s²`                            | certificate, substituting the Born polynomials | `Universe.Epistemology.axis_x_born0`, `Universe.Epistemology.axis_x_born1`, `Universe.Epistemology.axis_x_gn`   |
| Axis z: the second amplitude is zero, `P(0) = 1`                | certificate                                    | `Universe.Epistemology.axis_z_born0`, `Universe.Epistemology.axis_z_born1`, `Universe.Epistemology.axis_z_gn`   |
| At the rational point: `P(0) = 9/25`, `P(1) = 16/25`, `δ = 0`   | certificate, numeric matrix and triple tensor  | `Universe.Epistemology.point_prob0`, `Universe.Epistemology.point_prob1`, `Universe.Epistemology.point_unitary` |

### Composition

| Fact                                                                                                              | Python                                    | Lean                                                                                                                                                       |
| ----------------------------------------------------------------------------------------------------------------- | ----------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `\|0⟩ ⊗ \|0⟩ = \|00⟩`                                                                                             | certificate                               | `Universe.Composition.ground_tensor`                                                                                                                       |
| `(U ⊗ I)(\|ψ⟩ ⊗ \|φ⟩) = (U\|ψ⟩) ⊗ \|φ⟩`, marginal `‖φ‖² · P(U\|ψ⟩)`                                               | certificate on `\|φ⟩ = \|0⟩`              | `Universe.Composition.kronecker_ui_gen`, `Universe.Composition.marginal_left_gen`                                                                          |
| `(I ⊗ U)(\|ψ⟩ ⊗ \|φ⟩)` has marginal `‖ψ‖² · P(U\|φ⟩)`                                                             | certificate on `\|ψ⟩ = \|0⟩`              | `Universe.Composition.kronecker_iu_gen`, `Universe.Composition.marginal_right_gen`                                                                         |
| The two groupings of three qubits are the same state, before and after `U`                                        | `tensor_index`, amplitudes, `(U ⊗ I ⊗ I)` | `Universe.Ontology.tensorIndexAssoc`, `Universe.Composition.tensor_assoc`, `Universe.Composition.tensor_assoc_ui`, `Universe.Composition.tensor_assoc_obs` |
| `n` qubits, every `n`: unitary action preserves norm and other qubits' weights; gates on different qubits commute | certificate, `n ≤ 4`                      | `Universe.Qubits.norm_applyAt`, `Universe.Qubits.no_signalling_at`, `Universe.Qubits.applyAt_comm`                                                         |
| `n` qubits: the state of one qubit, its diagonal, and a product                                                   | certificate, `n ≤ 4`                      | `Universe.Qubits.reduceAt_diag`, `Universe.Qubits.reduceAt_product`                                                                                        |
| `n` observers: `α\|0…0⟩ + β\|1…1⟩`, every pair agrees, the system decoheres                                       | certificate, `n ≤ 5`                      | `Universe.Qubits.fanout_ghz`, `Universe.Qubits.fanout_agree`, `Universe.Qubits.fanout_decoherence`                                                         |

### Observer

| Fact                                                                                                                 | Python                                 | Lean                                                                                                                                                                                                                                                      |
| -------------------------------------------------------------------------------------------------------------------- | -------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `G³ = G`; `exp(−iφ G)` is the controlled evolution; at `c = 0, s = 1, n = eₓ` it is `CNOT` up to a phase             | certificate                            | `Universe.Series.expCoeff_idem`, `Universe.Interaction.generator_cube`, `Universe.Interaction.controlled_from_hamiltonian`, `Universe.Interaction.cnot_point`, `Universe.Interaction.cnot_point_born`                                                     |
| Partial coupling: coherence times `conj(⟨0\|U\|0⟩)`, Born weights unchanged; purity `337/625 + (288/625) c²` along x | certificate                            | `Universe.Interaction.partial_coherence`, `Universe.Interaction.partial_diagonal`, `Universe.Interaction.partial_reading`, `Universe.Interaction.point_partial_idle`, `Universe.Interaction.point_partial_mid`, `Universe.Interaction.point_partial_flip` |
| `CNOT² = I`, `‖CNOT v‖² = ‖v‖²`                                                                                      | certificate                            | `Universe.Observer.cnot_involutive`, `Universe.Observer.cnot_norm`                                                                                                                                                                                        |
| A product has determinant zero; `CNOT(Φ\|0⟩ ⊗ \|0⟩)` has `−12/25 i`                                                  | certificate                            | `Universe.Observer.product_det`, `Universe.Observer.point_entangled`, `Universe.Observer.point_not_product`                                                                                                                                               |
| After `CNOT` the reduced system is diagonal with the Born pair                                                       | certificate                            | `Universe.Observer.decoherence`, `Universe.Observer.coherence_before`                                                                                                                                                                                     |
| The apparatus reads `P(Φ\|ψ⟩)`                                                                                       | certificate                            | `Universe.Observer.pointer_born`                                                                                                                                                                                                                          |
| Purity `337/625` at the rational point                                                                               | certificate                            | `Universe.Observer.point_purity`, `Universe.Observer.purity_after`                                                                                                                                                                                        |
| Reduced diagonal = marginal; a product reduces to `‖φ‖² \|ψ⟩⟨ψ\|`; `1 − purity − 2\|α\|²\|β\|²` in `(gA)`            | Lean only                              | `Universe.Observer.reduceLeft_diag`, `Universe.Observer.reduce_product`, `Universe.Observer.purity_before`, `Universe.Observer.purity_sphere`                                                                                                             |
| Two apparatuses never disagree, in either order                                                                      | certificate                            | `Universe.Observer.two_pointers`, `Universe.Observer.observers_agree`, `Universe.Observer.order_irrelevant`, `Universe.Observer.two_pointers_right`, `Universe.Observer.observers_agree_right`, `Universe.Observer.order_irrelevant_right`                |
| Reading the pointer leaves `(α, 0)` or `(0, β)`, with the Born weights; a second reading repeats it                  | certificate                            | `Universe.Composition.condition_norm`, `Universe.Interaction.luders`, `Universe.Interaction.repeatable`, `Universe.Interaction.point_luders`, `Universe.Interaction.point_repeatable`                                                                     |
| Evolving the apparatus leaves the system's weights unchanged, any two-qubit state                                    | certificate, generic two-qubit state   | `Universe.Observer.no_signalling_any_0`, `Universe.Observer.no_signalling_any_1`, `Universe.Observer.no_signalling_gen_0`, `Universe.Observer.no_signalling_gen_1`                                                                                        |
| Wigner reading the friend reads the system; the two never disagree                                                   | certificate                            | `Universe.Observer.cnot12_involutive`, `Universe.Observer.chain_pointers`, `Universe.Observer.chain_is_fanout`, `Universe.Observer.chain_agree`                                                                                                           |
| Undoing only the friend after the copy leaves the system diagonal and Wigner keeps the Born pair                     | certificate                            | `Universe.Observer.reduceSystem_product`, `Universe.Observer.friend_undone`, `Universe.Observer.copy_irreversible`, `Universe.Observer.wigner_keeps_record`, `Universe.Observer.point_undone`, `Universe.Observer.point_copied`                           |
| A unitary on the friend or on Wigner leaves the system's weights unchanged, any three-qubit state                    | certificate, generic three-qubit state | `Universe.Observer.no_signalling_wigner`, `Universe.Observer.no_signalling_friend`                                                                                                                                                                        |

### Towards 2.0

Proved in Lean and reproduced by the Python tests; not yet lines of the certificate.

| Fact                                                                                                                                                                                                                                    | Python                                                                                                     | Lean                                                                                                                                                                                                       |
| --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| A gate on another qubit, with `U†U = I`, leaves all four entries of the reduced state unchanged, any `n`                                                                                                                                | `universe.qubits.reduced_gap`, tests                                                                       | `Universe.Reduced.preserve_braket`, `Universe.Reduced.no_signalling_full`, `Universe.Reduced.no_signalling_evolution`                                                                                      |
| Fresh probes: the coherence is multiplied by the product of the overlaps; normalized responses keep the diagonal                                                                                                                        | `universe.records.record_state`, `universe.records.record_coherence`, tests                                | `Universe.Records.one_record`, `Universe.Records.coherence`, `Universe.Records.diagonal`, `Universe.Records.repeated_coherence`                                                                            |
| Undoing every record restores the state; one record left leaves the system diagonal, with linear entropy `2\|α\|²\|β\|²`                                                                                                                | `universe.recovery.undo_records`, tests                                                                    | `Universe.Redundancy.reversible`, `Universe.Redundancy.full_access`, `Universe.Redundancy.one_missing`, `Universe.Redundancy.linear_entropy`                                                               |
| Undoing the friend and the copy in reverse order restores any three-qubit state; the control phase is compensated by `+i`                                                                                                               | tests                                                                                                      | `Universe.Recovery.restore_all_records`, `Universe.Recovery.phased_twice`, `Universe.Recovery.compensate_control`, `Universe.Recovery.restore_phased`                                                      |
| Successive tail bounds need not halve: at `φ = 3/4`, `r₂/r₁ = 11/16`                                                                                                                                                                    | tests                                                                                                      | `Universe.Recovery.remainder_counterexample`                                                                                                                                                               |
| Additivity and normalization give `x p + y (1 − p)` on rational diagonal effects. Calibration of one basis projector fixes `p`                                                                                                          | `universe.effects.diagonal_weight`, tests                                                                  | `Universe.Effects.ray`, `Universe.Effects.diagonal`, `Universe.Effects.calibrated`, `Universe.Effects.nonunique`, `Universe.Effects.reference_point`                                                       |
| Partial access to independent probes: the coherence keeps only the overlaps of the inaccessible ones; the purity follows, any list and mask                                                                                             | `universe.partial_recovery.recovered_system`, tests                                                        | `Universe.PartialRecovery.reduced_formula`, `Universe.PartialRecovery.purity_formula`, `Universe.PartialRecovery.full_access`, `Universe.PartialRecovery.perfect_left`                                     |
| Copies and parity leave the same system; only copies can be read from one register                                                                                                                                                      | `universe.objectivity.encode`, `universe.objectivity.error_weight`, tests                                  | `Universe.Objectivity.system`, `Universe.Objectivity.copies_agree`, `Universe.Objectivity.joint_parity`, `Universe.Objectivity.same_fragment`, `Universe.Objectivity.no_local_decoder`                     |
| A phase invisible to each output, even adaptively, is read exactly from `XX` and `XY`                                                                                                                                                   | `universe.identifiability.phase_encode`, `universe.identifiability.correlations`, tests                    | `Universe.Identifiability.local_equal`, `Universe.Identifiability.adaptive_equal`, `Universe.Identifiability.reconstruct`, `Universe.Identifiability.identifiable`, `Universe.Identifiability.witness`     |
| A surviving reader with error at most `ε` bounds the recovered visibility, `V² ≤ 4ε(1 − ε)`                                                                                                                                             | `universe.interference.error`, `universe.interference.overlap`, tests                                      | `Universe.Interference.duality`, `Universe.Interference.threshold`, `Universe.FragmentBudget.budget_bound`, `Universe.FragmentBudget.saturation`                                                           |
| Parity and signed parity: same pointer probabilities, different recovery after a flip                                                                                                                                                   | `universe.record_reversal.on_record`, tests                                                                | `Universe.RecordReversal.same_weights`, `Universe.RecordReversal.signed_loss`, `Universe.RecordReversal.corrected`                                                                                         |
| Non-negative amplitudes, controlled flips: the phase is identifiable iff the access meets every perfect fragment                                                                                                                        | `universe.fragment_criterion.witness`, tests                                                               | `Universe.FragmentCriterion.recovery_iff`, `Universe.FragmentCriterion.identification_iff`                                                                                                                 |
| Complex amplitudes, any operation on the access: Pauli signals sum to `2ᵏ Tr(ρᵤ ρᵥ)` on the rest; a signal exists iff the rest is not a perfect record                                                                                  | `universe.local_recovery.weight`, `universe.local_recovery.witness`, tests                                 | `Universe.LocalRecovery.parseval`, `Universe.LocalRecovery.recovery_iff`, `Universe.LocalRecovery.identification_iff`, `Universe.LocalRecovery.best_string`, `Universe.LocalRecovery.flips_cancel`         |
| Exact gain one iff the reduced states on the rest agree for normalized branches                                                                                                                                                         | `universe.rational_recovery.synthesize`, tests                                                             | `Universe.RationalRecovery.construct`, `Universe.RationalRecovery.gain_one_iff`, `Universe.RationalRecovery.triangle_exchange`                                                                             |
| Squared visibility can approach 3/4 with no maximizing gate over ℚ(i)                                                                                                                                                                   | `universe.access_ceiling.profile`, `universe.access_ceiling.improve`, tests                                | `Universe.AccessCeiling.attainable_iff`, `Universe.AccessCeiling.normalized_no_maximum`, `Universe.AccessCeiling.approach`                                                                                 |
| On the same branches: some unitary gives a signal iff the cross matrix is nonzero, and a unitary maps one branch onto the other iff the reductions agree                                                                                | `universe.local_recovery.witness`, `universe.rational_recovery.synthesize`, tests                          | `Universe.Recoverability.signal_iff`, `Universe.Recoverability.blind_iff`, `Universe.Recoverability.levels`                                                                                                |
| The gain is the coherence of the system: tracing every record leaves `β ᾱ g`; coherence can return iff the rest is not a perfect record, the pure state iff the reductions agree                                                        | tests                                                                                                      | `Universe.Coherence.bridge`, `Universe.Coherence.purity`, `Universe.Coherence.coherence_iff`, `Universe.Coherence.restore_iff`, `Universe.Coherence.trace_overlap`                                         |
| Correlated readers of the rest: every accessible gate has `V² ≤ (Σ √(P₀ P₁))²` on their joint readings; equality iff each outcome saturates with one common phase                                                                       | `universe.readers.joint_table`, `universe.readers.affinity`, tests                                         | `Universe.JointReaders.visibility_bound`, `Universe.JointReaders.visibility_equality`, `Universe.JointReaders.fragments_bound`                                                                             |
| Conditionally independent readers multiply their bounds; with the same single readings, correlations can put the joint bound above or below the product                                                                                 | `universe.readers.affinity`, tests                                                                         | `Universe.ReaderIndependence.exact_mul`, `Universe.ReaderIndependence.many`, `Universe.ReaderIndependence.marginals_insufficient`, `Universe.ReaderIndependence.below_product`                             |
| One more reader strictly tightens the joint bound iff, with the other readings fixed, two of its outcomes have different likelihood ratios; any correlations                                                                            | `universe.readers.informative`, tests                                                                      | `Universe.ObserverContribution.contribution_iff`, `Universe.ObserverContribution.monotone`, `Universe.ObserverContribution.copy_silent`, `Universe.ObserverContribution.independent_iff`                   |
| Finite samples: with `n` quadratures, even chosen adaptively, every test between two phases has `4(1 − 2ε)² ≤ n V² \|z − w\|²`, and the constant 4 is reached; with a known gain the two-quadrature estimate has risk `(2 − V²)/(n V²)` | `universe.sampling.law`, `universe.sampling.adaptive_phase_budget`, `universe.phase_estimator.risk`, tests | `Universe.AdaptivePhase.adaptive_sharp`, `Universe.AdaptivePhase.adaptive_samples`, `Universe.AdaptivePhase.sharp_example`, `Universe.PhaseEstimator.phase_risk`, `Universe.FiniteIdentifiability.moments` |

## Further reading

- [`papers/qubit.md`](papers/qubit.md): the formal note, section by section, with the ideal of each identity.
- [`researches/divisione-monica.md`](researches/divisione-monica.md): the monic division behind `reduce_complete`.
- [`researches/associazione.md`](researches/associazione.md): the three-qubit associativity.
- [`researches/osservatore.md`](researches/osservatore.md): what the observer construction settles, and what it does not.
- [`researches/monomio.md`](researches/monomio.md): why the Lean monomial keeps named exponents instead of a parameter.
- [`researches/misura.md`](researches/misura.md): the kernel gives the Born pair, never one outcome.
- [`researches/born.md`](researches/born.md): where the Born rule comes from, and what deriving it would cost here.
- [`researches/distanza.md`](researches/distanza.md): how far the kernel is from our universe.
- [`researches/recuperabilita.md`](researches/recuperabilita.md): which coherence survives partial reversal of independent probes.
- [`researches/oggettivita.md`](researches/oggettivita.md): an operational criterion for records that each observer can read alone.
- [`researches/identificabilita.md`](researches/identificabilita.md): which dynamics an observer with restricted access can tell apart.
- [`researches/recupero-sintesi.md`](researches/recupero-sintesi.md): how much interference an internal observer can recover, level by level, with links to the notes behind it.
- [`researches/coerenza-osservabile.md`](researches/coerenza-osservabile.md): the recovered gain is the coherence of the system, entry by entry.
- [`researches/lettori-correlati.md`](researches/lettori-correlati.md): the visibility bound from the joint readings of correlated observers.
- [`researches/indipendenza-lettori.md`](researches/indipendenza-lettori.md): independent readers multiply their bounds; correlated ones can do better or worse.
- [`researches/contributo-osservatore.md`](researches/contributo-osservatore.md): the exact criterion for one more observer to tighten the bound.
- [`researches/campioni-finiti.md`](researches/campioni-finiti.md): how many trials it takes to tell two phases apart, as a function of the visibility, and the exact risk of the [phase estimate](researches/stima-fase.md).
- [`plans/internal-observers.md`](plans/internal-observers.md): the three experiments with internal observers, and their limits.
- [`plans/roadmap.md`](plans/roadmap.md): the road to 1.0, and what "complete" means here.
- [`plans/contracts.md`](plans/contracts.md): how to review a certificate line against its Lean contract.
- [`plans/universe-2.md`](plans/universe-2.md): the 2.0 research question, the first review batch and the release criteria.
- [`plans/`](plans/): the finished work plans, one per step of the roadmap.

## License

[MIT](LICENSE). To cite the project, use [`CITATION.cff`](CITATION.cff) (GitHub shows it as "Cite this repository").
