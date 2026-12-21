# Three experiments with internal observers

The unit of review is one research module, its Python reproduction and its note on assumptions. Each experiment can be checked independently on top of the original 2.0 batch.

| Order              | Question                                              | Testable distinction                                                                | Formal target                                                                     |
| ------------------ | ----------------------------------------------------- | ----------------------------------------------------------------------------------- | --------------------------------------------------------------------------------- |
| 1. Recoverability  | Which coherence survives partial reversal?            | Independent controlled probes, all masks through five probes against explicit gates | `PartialRecovery.reduced_formula` and `purity_formula` for arbitrary finite lists |
| 2. Objectivity     | Can two disjoint observers each decode a pointer bit? | Copies and parity have the same reduced system and different local decoding power   | `Objectivity.system`, `copies_agree`, `joint_parity` and `no_local_decoder`       |
| 3. Identifiability | Which dynamics can a restricted observer distinguish? | One fresh output per trial versus correlations on the same pair                     | `Identifiability.adaptive_equal`, `reconstruct` and `witness`                     |

## Review and next experiments

1. Check the combined imports, Python suites on 3.11 and 3.14, Lean build, transitive axiom reports, existing contracts and exact rational points. Keep the 1.0 certificate stable during research review.
2. Test the boundary of each model. Allow initially correlated probes, replace two fragments by an arbitrary partition with an explicit error threshold, and quantify finite-sample error for phase estimates.
3. Before release, follow [the evidence and release criteria](universe-2.md). Promote reviewed results to the certificate, type contracts and independently computed points together. The non-diagonal effects milestone remains separate.

The three questions use different resources. The first assumes independent probes, the parity example uses correlations between records, and the third allows separate fresh trials with classical feedback. Conclusions must retain these distinctions.
