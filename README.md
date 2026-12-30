# universe

[![check](https://github.com/gianlucamazza/universe/actions/workflows/check.yml/badge.svg)](https://github.com/gianlucamazza/universe/actions/workflows/check.yml)

Can you undo a measurement after someone copies its result?

## In plain words

A friend records a qubit. Repeat the same controlled flip and the original state returns. Now let a second observer copy the friend's record before you try again.

![The system, friend and second observer](papers/figures/wigner.svg)

Start with amplitudes 3/5 and 4/5. Purity measures how mixed the system looks when we ignore the records. Here 1 means the original pure state has been restored.

| Records made    | Operations undone, in order | System purity |
| --------------- | --------------------------- | ------------- |
| Friend only     | Friend                      | 1             |
| Friend and copy | Friend                      | 337/625       |
| Friend and copy | Copy, then friend           | 1             |

In the middle row the copy still distinguishes the alternatives. Their weights are 9/25 and 16/25, so purity is (9/25)² + (16/25)². All three rows give the same weights in the original basis. The difference is in the interference.

Universe is a finite quantum model. We assume squared amplitudes as weights and derive the apparatus readings. The model does not select a single outcome or propose new physics.

## Towards 2.0

- **Can any signal return?** Compare the hidden parts of the two branches. [Recovery levels](researches/recupero-sintesi.md)
- **Who can read the record?** Two bits together can reveal their parity even when either bit alone reveals nothing. [Records and phase](papers/recovery-objectivity/main.tex)
- **How much do correlations matter?** Hold each reader's error fixed and vary their joint errors. [Two readers](papers/minimum-joint-affinity/main.tex)
- **Does a best gate exist?** In two examples the best squared gains over complex gates are 1/2 and 3/4. Only the first is attained with Gaussian rational gates. [Arithmetic criterion](papers/arithmetic-attainment/main.tex)

### Universe 2.0 release candidate

[Research scope](papers/universe-2.md) · [Release history](REFERENCE.md#universe-20-release-candidate) · [Outstanding checks](plans/release-2.0-gates.md) · [Prior work](papers/prior-art-review.md)

## Getting started

Requirements: Python 3.11 or later, and Lean 4 through [elan](https://github.com/leanprover/elan) (the version is pinned in `lean-toolchain`). The model uses no Mathlib or numerical libraries. Only the separate package `descent/` uses Mathlib, and nothing in the model imports it. For local checks install the Python development group and Prettier 3.8.1, or use npx for Prettier.

```sh
pip install -e . --group dev   # pytest, pinned ruff and mypy (pip ≥ 25.1)
python -m universe        # the Python certificate
lake build                # the Lean proofs and the reviewed contracts
lake exe points           # the rational points, as Lean computes them
./check.sh                # core checks
./check-pythons.sh        # every gate on Python 3.11 and 3.14, fresh environments
./verify.sh               # the reference: both Pythons and descent/, on a clean copy of HEAD
./verify.sh --install-hook  # the same before every push
```

Python recomputes exact examples. Lean proves the stated propositions under their hypotheses. Comparing shared values checks those examples. It does not verify the entire Python implementation.

## What is proved

[Full theorem index](REFERENCE.md#what-is-proved) · [How to check a certificate](plans/contracts.md)

- <a id="where-it-is-going"></a>[Where it is going](REFERENCE.md#where-it-is-going)
- <a id="glossary"></a>[Glossary](REFERENCE.md#glossary)
- <a id="repository-layout"></a>[Repository layout](REFERENCE.md#repository-layout)
- <a id="how-the-proofs-work"></a>[How the proofs work](REFERENCE.md#how-the-proofs-work)
- <a id="one-qubit"></a>[One qubit](REFERENCE.md#one-qubit)
- <a id="several-qubits"></a>[Several qubits](REFERENCE.md#several-qubits)
- <a id="the-observer-inside"></a>[The observer inside](REFERENCE.md#the-observer-inside)
- <a id="ring"></a>[Ring](REFERENCE.md#ring)
- <a id="law"></a>[Law](REFERENCE.md#law)
- <a id="observation"></a>[Observation](REFERENCE.md#observation)
- <a id="composition"></a>[Composition](REFERENCE.md#composition)
- <a id="observer"></a>[Observer](REFERENCE.md#observer)
- <a id="towards-20-1"></a>[Towards 2.0](REFERENCE.md#towards-20-1)
- <a id="further-reading"></a>[Further reading](REFERENCE.md#further-reading)

## License

[MIT](LICENSE). To cite the project, use [`CITATION.cff`](CITATION.cff) (GitHub shows it as "Cite this repository").
