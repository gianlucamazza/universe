# Request for review of the minimum joint affinity

**Draft, not sent.** No acceptance or human report recorded. Candidate commit [`aa271e7cb2db`](https://github.com/gianlucamazza/universe/tree/aa271e7cb2dbeef5bbba3749be70fab65a4b4ae5). Tree, toolchain and file hashes are on the [review cover sheet](../../plans/release-2.0-review.md#candidate-for-review).

We seek a specialist in probability, coupling and optimization. Please assess the proposed closed-form minimum for two binary readers with mirrored conditional errors. Evaluate the mathematical result and its formalization separately.

- Read the [manuscript](main.pdf), [source](main.tex), [formalization limits](README.md) and [comparison with prior work](../prior-art-readers.md). Run `python3 check_examples.py` from this directory.
- Check the allowed coupling region, independence assumptions, priors and reduction to corners. Are mixed and specular minima both necessary? Check ties, equal errors, a perfect reader, and errors at one half.
- Compare [TwoUnequalReaders.least_cut](../../Universe/TwoUnequalReaders.lean) with the manuscript. Separate unsquared affinity from squared visibility, strict rational lower witnesses from real endpoints, and attainment by distributions from realization by rational states. Inspect the [corner audit](../../tests/test_reader_corner_audit.py).
- Evaluate the prose proofs of the upper endpoint and full interval separately. Identify the closest established result on extremal couplings or data processing, with a precise theorem or equation and matching assumptions. Which part, if any, is distinct?

Please return the reviewed SHA, conflicts, verdict per claim, references, counterexamples and required changes. Mark unexamined claims explicitly. A complete report includes a separate judgment on the proposed minimum and the scope of the Lean proof.
