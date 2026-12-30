# Review and reproduction of the next Universe 2.0 candidate

**Candidate commit fixed, no external reports, no release approval, no RC6 tag.** The [adopted scope](release-2.0-scope.md) identifies which claims to check. [Issue #94](https://github.com/gianlucamazza/universe/issues/94) remains open. Use this record alongside the [release gates](release-2.0-gates.md).

## Evidence register

| Gate                                                                          | State                                       | Evidence still needed                                                                                                     |
| ----------------------------------------------------------------------------- | ------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------- |
| Internal promotion                                                            | Approved by delegation                      | [Record](release-2.0-gates.md#internal-promotion-review-30-december-2026) of two AI-assisted readings, 30 December 2026   |
| Scope #89–#93                                                                 | Adopted by delegation                       | [Adopted scope](release-2.0-scope.md#adopted-scope), 30 December 2026                                                     |
| [Arithmetic attainment](../papers/arithmetic-attainment/reviewer-packet.md)   | Inquiry sent 30 December 2026, no reply yet | Algebra specialist's report and disposition                                                                               |
| [Minimum joint affinity](../papers/minimum-joint-affinity/reviewer-packet.md) | Draft, not sent                             | Probability specialist's report and disposition                                                                           |
| [Recovery and objectivity](../papers/recovery-objectivity/reviewer-packet.md) | Draft, not sent                             | Quantum information specialist's report and disposition                                                                   |
| Independent reproduction                                                      | Missing                                     | Outside operator's clean checkout, logs and signed or attributable report                                                 |
| Hosted checks                                                                 | Passed on the candidate                     | [Run 52726457361](https://github.com/gianlucamazza/universe/actions/runs/52726457361). Repeat on the final release commit |
| Stable promotion                                                              | Blocked                                     | Approved dedicated release PR and final verification                                                                      |

## Candidate for review

Reviewers use this commit, not the tip of `main`. The change that records it comes later and touches notes only.

| Item                                  | Value                                                                                                                                 |
| ------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------- |
| Commit                                | [`aa271e7cb2dbeef5bbba3749be70fab65a4b4ae5`](https://github.com/gianlucamazza/universe/tree/aa271e7cb2dbeef5bbba3749be70fab65a4b4ae5) |
| Tree                                  | `f9ce84d2a90f6d240a1c9646ab54a30a5925ff2b`                                                                                            |
| Lean                                  | `leanprover/lean4:v4.34.1`                                                                                                            |
| Mathlib                               | `d13f23b723b8a846827a245b89c10fc7d3f11612`                                                                                            |
| Evidence TSV, SHA-256                 | `0863d7cb8d35be8e7df92699b9c9bdaceba9a8e5ec3770bbcca92050227e0421`                                                                    |
| Arithmetic attainment PDF, SHA-256    | `a63e3d5fb900ff49889278914a6aa9d38fa51269023dd8cb912b75ff620c156d`                                                                    |
| Minimum joint affinity PDF, SHA-256   | `24bcf1eb32ca40c09fd94ac48719d0cb8d0c8e7b0d0f4c0152f32e720ac15c28`                                                                    |
| Recovery and objectivity PDF, SHA-256 | `ebcd29e3177eafd1ddaf8b707e914b2dc86587dcb18e5140e5572c2ed06d6ed2`                                                                    |

The project ran `verify.sh` on it on 30 December 2026, on Linux x86_64, each stage in a clean clone. Python 3.11.17 and 3.14.10 passed 1740 tests each. The axiom audits covered 10343 `Universe` and 120 `Descent` theorems. The [hosted checks](https://github.com/gianlucamazza/universe/actions/runs/52726457361) passed on the same commit. Neither run is an outside reproduction.

## Decisions of 30 December 2026

The maintainer delegated these decisions to a comparison between Claude and OpenAI Codex. Codex worked in a separate checkout that contained the earlier internal review text, so its reading was not blind. A second pass checked the corrections and asked for further ones. Neither tool counts as a reviewer in the register above.

- **Promotion.** Codex accepted 36 of the 39 rows and rejected the wording of rows 102, 124 and 136. Claude flagged rows 102 and 103. All four labels were corrected. No value changed.
- **Scope.** Adopted as proposed, with four changes. The higher-order dividend algebra is included. Phase recovery with an unrestricted unknown gain is withdrawn, since a counterexample refutes it. Channel results state their own access conditions. The three-copy result claims one witness near its bound, not an approaching sequence.
- **No RC6 tag for now.** A full commit SHA and its tree identify the review target. A tag would add a public release without adding evidence. Reconsider it after the first external report.
- **First request.** Arithmetic attainment, then minimum joint affinity, then recovery and objectivity.

## Freeze and dispatch

1. Reconcile the [milestones](universe-2.md) with the accepted scope. Review the [certificate index](release-2.0-scope.md) and each post-RC5 addition. Resolve any incorrect claim or remove it from the candidate. Keep the 137 rows and 201 exact values of RC5. A reworded label needs an entry in the [correction table](../tests/data/label-corrections-rc5.tsv).
2. Select the reviewed commit. Record its full SHA, tree, toolchain and Mathlib revision. Ensure the commit is accessible to the reviewer. Do not silently substitute the tip of a branch, a manuscript's historical snapshot or the RC5 tag.
3. Attach this cover sheet to each request. Fill in candidate SHA, tree, manuscript path, review date, reviewer expertise and conflicts, applicable issue items and the exact comparison material. Include the TSV, manuscript, source, examples, cited statements and scope limitations. Select recipients and obtain authorization before sending.
4. Record sent and accepted dates separately. For each returned report record author, date, revision, report reference, affected claim and severity, requested correction, response, fix SHA, recheck and closure. Obtain permission before publishing personal details or correspondence. An unanswered request, internal audit or automated pass leaves the gate open.
5. For each included claim require a competent human assessment and disposition of substantive objections. Reopen affected reviews after a material change. Preserve failed attempts and withdrawn claims in the register.

## Instructions to the independent reproducer

Use a machine and clone under your control. Install Git, Python 3.11 or later, uv, the pinned Lean toolchain through elan, and Node with npm. The verifier uses Python 3.11 and 3.14 and Prettier 3.8.1. Allow network access for dependencies. Run from a fresh directory, replacing the placeholder with the full SHA supplied in the cover sheet.

```bash
set -euo pipefail
sha='<full candidate SHA>'
git clone https://github.com/gianlucamazza/universe.git
cd universe
git checkout --detach "$sha"
test "$(git rev-parse HEAD)" = "$sha"
test -z "$(git status --porcelain)"
git rev-parse HEAD 'HEAD^{tree}'
uname -sm
git --version
uv --version
node --version
npm --version
lake --version
lean --version
python3 - <<'PY'
import json
from pathlib import Path
packages = json.loads(Path("descent/lake-manifest.json").read_text())["packages"]
print(next(p["rev"] for p in packages if p["name"] == "mathlib"))
PY
./verify.sh "$sha"
cat ".verify/$sha.md"
python3 -m universe.certificate.evidence > ".verify/$sha.tsv"
for paper in papers/*/check_examples.py; do
  (cd "$(dirname "$paper")" && python3 check_examples.py)
done
```

Record the host OS and versions above. Return the report, TSV and the three stage logs under `.verify/<sha>.logs/` after checking them for private information. Include the example results, any cache reuse, network retries, local deviations and first failing command. If verification stops, return the partial evidence and error. The report covers clean committed sources only.

Both Python stages must pass lint, formatting, types, the complete tests, CLI, Lean build with warnings fatal, axiom audit, exact points and PSD comparisons. Require the separate Mathlib build and axiom audit. A skipped stage or unexplained mismatch blocks reproduction. Compare the tree with the cover sheet. Report hosted CI separately.

## Release decision

A maintainer records the approved scope and links the promotion review, scientific reports, independent reproduction and all dispositions. Only then prepare a dedicated release change for version metadata, citation, research note, changelog and artifact. Repeat local verification and hosted checks on the final combined commit. Record the diff from the reviewed candidate and repeat external checks for affected changes. Require explicit approval before merge or tagging.
