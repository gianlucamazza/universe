# Prior-art search for readers with fixed individual errors

Date: 25 December 2026. Subject: claim 17 of [joint-theorem-scope.md](joint-theorem-scope.md) (two readers at fixed errors, [../researches/lettori-eterogenei.md](../researches/lettori-eterogenei.md)) and the neighbouring claim 18. It answers the third item of issue #93 for this candidate.

Result in one line: the closed form of the minimum for two readers was not found. The maximum is a special case of a published theorem, and the method for the minimum is standard. The label "candidate novel result" stays, for the minimum only, with the same weak evidence as before.

"Read" means the statement was read in the source. "Summary" means it was seen only through a search-engine or machine summary.

## Statement examined

Two binary readers, two equiprobable branches with conditional joint laws `P` and `Q`, mirrored individual errors `a ≤ b ≤ 1/2`, no assumption on the dependence. With `B = Σ√(PQ)`:

- minimum of `B²` over all such pairs: `min(4ab, a(1 − 2a) + 2a√((1 − a − b)(b − a)))`; for `a = b = e` this is `min(4e², e(1 − 2e))`;
- maximum of `B²`: `4a(1 − a)`, the value of the better reader alone;
- three or more readers: the minimum is zero.

I checked the minimum numerically, outside the repository, on a 401 × 401 grid of the two free parameters for six pairs `(a, b)`; the grid minimum and the formula agree to six decimals.

## Queries

Nine searches, generic terms only: extreme Bhattacharyya coefficient or Hellinger affinity between joint laws with fixed marginals; f-divergences over Fréchet classes; information combining for two binary symmetric channels with arbitrary dependence; hypothesis testing with known marginals and unknown dependence; fusion of correlated binary decisions; joint information structures with fixed marginal accuracy, complements and substitutes; limits of majority voting for dependent classifiers; quantum Darwinism with observers of different accuracy.

No query returned the closed form.

## Closest sources

| Source                                                                                                                                               | Level                                          | What it contains                                                                                                                                                                                                                                                 | Relation                                                                                                                                                                                                                                              |
| ---------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| de Oliveira, Ishii, Lin, "Robust aggregation of correlated information", arXiv:2106.00088v3                                                          | Read: introduction, Sections 2–3 and part of 4 | Marginal experiments known, joint unknown. For a binary state the least informative joint experiment with the given marginals is their Blackwell supremum, and it exists. Theorem 1: with two states and two actions a best-source strategy is robustly optimal. | Gives the maximum. For two symmetric binary readers the worse one is a garbling of the better, so the supremum is the better reader and the affinity is at most `4a(1 − a)`. The most informative joint, which is the side of the minimum, is absent. |
| Börgers, Hernando-Veciana, Krähmer, "When are signals complements or substitutes?", MPRA paper 29124 (2010); published in J. Econ. Theory 148 (2013) | Read: Section 4 of the working paper           | Binary state, two binary signals, arbitrary joint law conditional on the state. Proposition 2: substitutes iff, after an extreme realization of one signal, the other is uninformative. Proposition 3: complements iff a "meaning reversal" condition holds.     | Same family of joint laws, classified by the value of information in every decision problem. No extreme of a distance between the two conditional laws, and no formula in `a`, `b`.                                                                   |
| Kuncheva, Whitaker, Shipp, Duin, "Limits on the majority vote accuracy in classifier fusion", Pattern Anal. Appl. 6 (2003) 22–31                     | Summary (abstract)                             | Upper and lower limits of majority-vote accuracy for classifiers of equal accuracy, through two extreme joint laws, the "pattern of success" and the "pattern of failure".                                                                                       | Extreme joint laws at fixed individual accuracy, for the error of one fixed rule, not for an affinity. The full text is paywalled and was not read.                                                                                                   |
| Fréchet classes and couplings (for example arXiv:2505.12227 on extreme points of couplings)                                                          | Summary                                        | The laws with given marginals form a polytope with known extreme points.                                                                                                                                                                                         | The method: `B` is concave in the pair of laws, so its minimum is at a pair of vertices. For two bits each polytope is a segment, which gives the four corners of the note.                                                                           |
| Zwolak, Riedel, Zurek (2014); Zwolak, Zurek (2017)                                                                                                   | Read for the redundancy search                 | Discrimination error and Chernoff information of fragments made of independent subsystems.                                                                                                                                                                       | Independence is assumed; dependent readers of different accuracy are not treated.                                                                                                                                                                     |

## Assessment

| Part                                                             | Status                                                                                                                                                                       |
| ---------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Maximum `4a(1 − a)`                                              | Known. Data processing; also the binary-state case of de Oliveira, Ishii and Lin.                                                                                            |
| Minimum for two readers, equal or unequal errors, closed form    | Not found. Elementary: a concave function on a product of two segments.                                                                                                      |
| The rational cut that replaces the square roots                  | Specific to this project; a formalization device, not a mathematical claim to compare.                                                                                       |
| Three or more readers: minimum zero                              | Corollary, as already classified: disjoint supports by a parity-type construction.                                                                                           |
| Every intermediate value is realized                             | Not found; follows by continuity.                                                                                                                                            |
| A physical reading as "a bound for observers of different error" | The bound on visibility is the known chain visibility ≤ fidelity ≤ affinity. What the claim adds is the range of the affinity when only the individual errors are specified. |

The earlier classification, "apparently new in this specific form, elementary", stands. The public summary should say "the least joint affinity compatible with given individual errors", not "an optimal bound for observers with different errors": the second wording suggests a new physical inequality, and there is none.

## Changes suggested

1. `researches/lettori-eterogenei.md` and `papers/universe-2.md`: cite de Oliveira, Ishii and Lin for the maximum, and Börgers, Hernando-Veciana and Krähmer as the closest classification of the same joint laws.
2. `papers/joint-theorem-scope.md`, row 17: add these two sources to the column of closest work.
3. Keep the label. Do not describe the result as a bound on observers.

Items 1 and 2 were made in later commits. Item 3 needed no change in the repository: its documents say "least joint bound" at fixed individual errors; the wording to avoid appeared only in a status summary outside the repository.

## Limits

- Kuncheva et al. was not read. The published version of Börgers et al. was not read, only the 2010 working paper. Sections 4 onward of de Oliveira et al. were read only in part.
- The statistics literature on dependence uncertainty and the engineering literature on distributed detection are large; nine queries do not cover them. A two-parameter extremal computation of this kind can appear as an example or an exercise.
- The search was run by an AI assistant and should be checked by a person.
