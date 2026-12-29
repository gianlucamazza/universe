# Universe working papers

Gianluca Mazza · 29 December 2026 · Independent research · Internal reading edition

Open [index.html](index.html) locally or serve this directory as a static site. The Italian guides are companion pieces. Cite the full English draft with its revision. These manuscripts have not undergone independent peer review.

| Scope | English manuscript                                                                   | Italian introduction                                                     | Suggested subject for review             |
| ----- | ------------------------------------------------------------------------------------ | ------------------------------------------------------------------------ | ---------------------------------------- |
| 00    | [Universe: A machine-verified laboratory for quantum information](overview/main.pdf) | [Come si legge Universe?](overview/brief.pdf)                            | Quantum information, overview            |
| I     | [When Does a Quantum Optimum Exist?](arithmetic-attainment/main.pdf)                 | [Si può migliorare per sempre?](arithmetic-attainment/brief.pdf)         | Hermitian forms, matrix analysis         |
| II    | [What Remains After a Quantum Measurement?](recovery-objectivity/main.pdf)           | [Dove rimane la traccia?](recovery-objectivity/brief.pdf)                | Quantum measurement                      |
| III   | [How Much Can Two Observers Know Together?](minimum-joint-affinity/main.pdf)         | [Quando due lettori sbagliano insieme](minimum-joint-affinity/brief.pdf) | Probability, statistical decision theory |

## Rebuild and package

Run `bash papers/build.sh` from the repository root on Linux with TeX Live (pdfLaTeX, TikZ, Latin Modern, AMS, microtype, enumitem and booktabs), Poppler, GNU coreutils and zip. The script prints a fresh temporary directory. It stages the style locally, builds eight PDFs in three passes without shell escape, checks the logs and brief lengths, and emits one flat TeX archive per manuscript plus checksums. Compare the output before replacing any tracked PDF. For byte comparisons use the same TeX environment. This is separate from the Python and Lean tests in `./verify.sh`.

## Deposit worksheet

- **Creator** Gianluca Mazza. Use the full title and subtitle in the respective main.tex and the matching abstract. Use the date of the edition actually deposited. Do not invent an affiliation, ORCID, DOI or journal status.
- **arXiv** Review overlap first. The overview synthesizes I–III and may be better kept as an introductory note. For each selected research manuscript, inspect the corresponding source ZIP, choose a category with its subject specialist and compare the submission preview with the local PDF. See [TeX submission guidance](https://info.arxiv.org/help/submit_tex.html). No submission has been made.
- **Zenodo** Prepare a draft preprint record for each selected work. Include its PDF, source archive, description, creator, language, version and the reviewed repository permalink. Verify license and rights for the text separately from the software. Link related works only after identifiers exist. Review the [upload workflow](https://help.zenodo.org/docs/deposit/create-new-upload/) before publishing.
- **Provenance** Keep the AI assistance disclosures. The formal source links point to 7127f75. The individual evidence tables retain their historical snapshots. Record the eventual release revision separately.

## Independent review packet

A search miss cannot establish priority. The two-dimensional complex ceiling has a [direct precedent](https://arxiv.org/abs/1410.2313). Density, measurement complementarity and redundant records also have prior work in the [internal survey](prior-art-review.md). The present drafts retain two narrower questions.

1. For I, compare the [descent lemma and field hypotheses](arithmetic-attainment/reviewer-packet.md) with existing results on Hermitian forms. Does an earlier theorem imply the normalized positive root step, including singular matrices? Separate that question from the known complex optimum.
2. For III, check both asymmetric corner values against earlier fixed-marginal bounds for Bhattacharyya affinity or Hellinger distance. Check the degenerate edge a = 0, the tie at 1/6 and which statements concern real distributions versus rational certificates.
3. For II and the overview, compare each implication with its domain. In particular, try to falsify the passage from joint decoding to local readability or from a sample lower bound to an achievable protocol.
4. Ask a reader unfamiliar with the project to explain the 3/4 obstruction, the last surviving copy and the 1/6 switch before reading any proof. Record misunderstandings verbatim with consent.

### Draft invitation, not sent

Dear colleague,

I am Gianluca Mazza, an independent software engineer working on exact finite models of quantum information. I would appreciate a short critical reading of one result in the attached draft. Could you identify the closest earlier theorem you know and flag any missing hypothesis? A citation or a counterexample would be especially helpful. The repository includes Lean proofs of selected statements and Python examples. I would like to distinguish the mathematical contribution from the formalization before submitting the work.

Thank you for your time,  
Gianluca Mazza

### Review record

For each response record the reviewer’s agreed attribution, date, exact manuscript revision, potential conflicts, relevant references, objections, resolution and remaining uncertainty. Keep private correspondence out of the repository. No review or endorsement is implied by inclusion in this worksheet.
