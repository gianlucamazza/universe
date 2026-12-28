# Independent adversarial audit, 28 December 2026

- `REPORT.md`: the audit report (Italian).
- `oracle/`: an exact-arithmetic oracle that imports no code from `universe`.
  Run `python3 run_tests.py` (about ten minutes) and `python3 sec9.py`; both need `mpmath`.
  `run.log` is the output of the audit run, up to the last section, which `sec9.py` reruns.
- `lean/Restate.lean`: the criterion restated with Mathlib notions only and derived from
  `Descent.criterion`. Copy it into `descent/` and run `lake env lean Restate.lean`.

The audit was produced by an AI system and does not replace review by a specialist.

**Follow-up:** see [ADDENDUM.md](ADDENDUM.md) for the corrected oracle and
regressions. The original report and original log remain historical evidence.
