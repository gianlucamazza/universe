# Request for review of recovery, objectivity and identifiability

**Draft, not sent.** No acceptance or human report recorded. Candidate commit [`aa271e7cb2db`](https://github.com/gianlucamazza/universe/tree/aa271e7cb2dbeef5bbba3749be70fab65a4b4ae5). Tree, toolchain and file hashes are on the [review cover sheet](../../plans/release-2.0-review.md#candidate-for-review).

We seek a specialist in quantum information, measurements and decoherence. Please assess which conclusions about an observer follow from the mathematical model.

- Read the [manuscript](main.pdf), [source](main.tex), [formalization limits](README.md) and [implication table](../joint-theorem-scope.md). Run `python3 check_examples.py` from this directory. Check Proposition 1 as a prose proof.
- Fix access, allowed gates, priors, phase, gain, decoder, copy preparation and measurement class at each implication. Check equality conditions and the [counterexamples](../../Universe/JointScope.lean), especially identical gains with different local records and unknown or vanishing gain.
- Check the [block count](../../Universe/RedundancyCount.lean) and [spectral hypotheses](../../Universe/SpectralCut.lean). Which conclusions survive for noncommuting states without a rational spectral decomposition?
- Check the [three-copy example](../../Universe/CollectiveSeparation.lean), [correlated channels](../../Universe/CorrelatedRecords.lean) and [gain calibration](../../Universe/TwoStageGain.lean). Identify any use of independence, environmental access or a lower gain bound beyond the hypotheses. Evaluate the distinction between collective and adaptive measurements.
- Compare exact statements with [prior work](../prior-art-review.md) and [Darwinism and SBS](../prior-art-redundancy.md), including Miatto, Uhlmann, Englert, Fuchs–van de Graaf, Helstrom and discrimination of copies. Cite matching results precisely.

Please return the reviewed SHA, conflicts, statement-level verdicts, unexamined questions, priority assessment, counterexamples and required revisions. Separate formal engineering, mathematical contributions and physical interpretation.
