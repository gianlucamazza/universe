# Arithmetic attainment audit follow-up

Base: `1b7233f2ec622412a96ba68ef26babf49db91df1`. No automatic merge.
Each workstream is independently reviewable; no speculative applications.

| Priority | Workstream                       | Acceptance gate                                                                                                                                                                 |
| -------- | -------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| P0       | Independent oracle               | Reproduce false-irrational and zero-division errors; conservative unknown; exact verified exclusion; full experiment and log                                                    |
| P0       | General certificates             | Proof of no gap for all ranks; rational weighted upper certificate constructor; tests for zero, singular, obstructed and irrational cases; Lean proof or explicit remaining gap |
| P0       | Paper and claims                 | Correct open question, cite factorization, explain phase and update provenance; compile and check examples                                                                      |
| P1       | Formal classifier contracts      | Prove root enclosure and rational-grid/exclusion implications in Lean; separate algorithm termination and Python extraction                                                     |
| P1       | Replayable irrationality witness | Exact checker independent of approximator, test tampered matrices and grid, preserve bounded unknown                                                                            |
| P1       | External review                  | Deliver short review packet and obtain human specialist review before claiming novelty; no fabricated review                                                                    |

Do not infer that a bounded search failure means nonattainment. Check proof
axioms, not just theorem counts; each draft PR must show actual local tests
and clearly identify any unfinished formalization. Human review and hosted CI
are separate gates.
