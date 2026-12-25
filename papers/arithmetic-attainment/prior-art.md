# Prior-art search for the arithmetic attainment criterion

Date: 25 December 2026. Commit examined: `1e529a9` (2.0.0-rc.3). Subject: the claims of [main.tex](main.tex) only. This continues row 1b of [../prior-art-review.md](../prior-art-review.md), which covered the two-dimensional case, and answers the third item of issue #93 for this candidate.

Result in one line: no source was found that states the criterion, the descent lemma or the parity theorem. Every ingredient of the proof is classical. The search was done with a web search engine and open-access full texts; it is not a substitute for a reviewer in the field, and three relevant sources could not be opened.

"Read" below means the statement was read in the source. "Summary" means it was seen only through a search-engine or machine summary. "Not read" means the source could not be opened.

## Claims examined

| Id  | Statement in `main.tex`                                                                                                                                                                  |
| --- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| T1  | Theorem 1.1 and 4.1. For `C` over `ℚ(i)` (or over `F ⊄ ℝ`, `F̄ = F`), the supremum of `\|tr(UC)\|²` over `U_n(F)` is `t = ‖C‖₁²`, and is attained iff `t` is a norm.                      |
| T2  | Theorem 1.2 (descent). `B` positive semidefinite, `B² ∈ M_n(F)`, `tr B ∈ F` imply `B ∈ M_n(F)`.                                                                                          |
| T3  | Theorems 1.3 and 6.1. `t^r = d(V) d(im C)` in `F₀ˣ/N(Fˣ)`; for invertible `C` of odd size, attained iff `t ∈ F`; obstruction in every even size.                                         |
| T4  | Theorem 5.1. With `c = tr(WC) ≠ 0`, a rational unitary `W` is a maximum iff `c̄·WC` is positive semidefinite; then it is a maximum over `U(n)`. With `c = 0` it is a maximum iff `C = 0`. |
| T5  | Proposition 7.1. Norms from `ℚ(i, √2)`: primes `p ≡ 7 (mod 8)` to even power.                                                                                                            |

## Queries

Twenty searches, generic mathematical terms only, no project names. Topics:

- rationality of the positive semidefinite square root of a rational matrix; field of definition; trace of the square root;
- polar decomposition over a subfield; rational unitary polar factor; trace norm of a rational matrix;
- unitary Procrustes problem over rational unitaries; nearest rational orthogonal or unitary matrix; supremum not attained;
- sum of square roots of rationals and a matrix analogue; Besicovitch; Galois argument;
- Hermitian forms over imaginary quadratic fields; Landherr; discriminant and norm classes;
- rational orthogonal and unitary matrices; Cayley transform; Liebeck–Osborne; density;
- Uhlmann fidelity and Uhlmann transformation with exact or rational unitaries; exact synthesis and norm equations; quantum erasure with an arithmetic obstruction;
- recent arXiv and Lean formalizations of trace-norm attainment.

No query returned a statement of T1, T2 or T3.

## Closest sources

| Source                                                                                                                                                | Level                                            | What it contains                                                                                                                                                                                                                                        | Relation                                                                                                                                             |
| ----------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------- |
| Groenewald, Goosen, Janse van Rensburg, Ran, van Straaten, "Galois groups and rational solutions of p(X) = A", arXiv:2307.06303                       | Read (main theorems); last quarter summary       | Rational solutions `X` of `p(X) = A` for `A` with irreducible characteristic polynomial, by Galois theory; extends R. Reams, Linear Algebra Appl. 258 (1997) 187–194.                                                                                   | Nearest Galois treatment of matrix roots. No positivity, no trace hypothesis, no symmetric case. Does not contain T2.                                |
| Sprehn, Wahl, "Forms over fields and Witt's lemma", arXiv:1811.12219 (arXiv lists Math. Scand. 126 (2020) 401–423)                                    | Read (Theorem B and examples)                    | Witt's lemma for forms over a field with involution, Hermitian included, degenerate forms allowed, no restriction on characteristic. Example 2.8 identifies the automorphisms of the standard Hermitian form with `U_n(F)`.                             | Supports Lemma 2.2 as cited. The form is nondegenerate, so the kernel hypothesis is empty.                                                           |
| Đoković, Severini, Szöllősi, "Rational orthogonal versus real orthogonal", arXiv:0903.2853                                                            | Read (first half); rest summary                  | Proposition 8: `SO_n(ℚ)` is dense in `SO(n)`, by the Cayley transform. Zero patterns of rational orthogonal matrices.                                                                                                                                   | Same argument as Lemma 2.3 in the real case. No optimization, no attainment question, no polar factor.                                               |
| Cano, Castro, Gusevskii, "Splitting fields of complex hyperbolic groups: matrix extraction, Hermitian descent, and spectral fields", arXiv:2610.10894 | Read (abstract, Sections 1–3); Section 5 summary | Realizing a group over a field with its Hermitian form in standard shape; the obstruction is a similarity class of Hermitian forms, described by Landherr's invariants; for imaginary quadratic fields a norm class in even dimension.                  | Same invariant as T3 (discriminant modulo norms, parity of the dimension) in a different problem. "Descent" there is not T2.                         |
| Landherr's classification of Hermitian forms over number fields (1935)                                                                                | Summary only                                     | Hermitian forms over a number field are classified by dimension, discriminant in `K₀ˣ/N(Kˣ)` and signatures.                                                                                                                                            | The invariant `d(V)` of Section 6 is this discriminant. Equation (6.1) says that `t·h` on `V` and `h` on `im C` have the same discriminant.          |
| Giles, Selinger, arXiv:1212.0506; Kliuchnikov, Maslov, Mosca, arXiv:1206.5236; Forest et al., arXiv:1501.04944; Kliuchnikov, Yard, arXiv:1504.04350   | Summary (two were read for the earlier review)   | Which unitaries over a ring are exactly synthesizable; approximation by rounding to the ring and solving a norm equation.                                                                                                                               | Norm equations decide existence of a unitary with prescribed entries. None optimizes a functional or asks whether an optimum over the ring is exact. |
| Issue 34074 of the public repository `the-omega-institute/trureturing`, opened 25 November 2026 by an automated account                               | Read                                             | A Gaussian-rational joint extension of rank at most two of two diagonal marginals exists iff two explicit rationals are sums of two rational squares; example with determinant 3/64. States that its Lean verification is pending. Cites no literature. | Same kind of obstruction (a norm from `ℚ(i)`) for a different object: positive semidefinite completions, not unitaries or a trace norm.              |
| Lean developments of trace-norm duality (pull requests in `LionSR/QICLean` and `facebookresearch/atlas-lean`)                                         | Summary only                                     | The complex variational formula `max \|tr(UA)\| = ‖A‖₁` with attainment over `U(n)`.                                                                                                                                                                    | Formula (1.1) of the paper has other formalizations. None restricts the field of `U`.                                                                |

## Assessment by claim

- T1. Not found. The two implications use known tools: the forward one is the definition of a norm; the converse is T2 plus Witt's lemma. The exact-synthesis literature is the nearest community and does not pose the question.
- T2. Not found in matrix form. The scalar case (a rational sum of square roots of nonnegative rationals has rational terms) is classical and appears as an exercise; the Galois proof in the paper is the standard scalar argument carried to `f(B²)`. A specialist may regard T2 as folklore. That is a risk for the claim of novelty, not for correctness, which is machine-checked.
- T3. The statement was not found, but its content is the classical discriminant of a Hermitian form. A referee will expect Landherr, or a textbook such as Scharlau's _Quadratic and Hermitian Forms_, to be cited. The paper cites neither.
- T4. Not found. It is the first-order optimality condition of the polar decomposition, proved with rational reflections. Likely to be judged elementary.
- T5. Classical local computation; no novelty should be claimed, and the paper claims none.

The classification in the earlier review, "apparently new in this specific form, elementary", stands for T1 and T2 and now extends from dimension two to every dimension. The evidence is still absence from search results.

## Changes suggested for `main.tex`

1. Section 6: cite the classification of Hermitian forms (Landherr 1935; a textbook reference) and say that `d(V)` is the usual discriminant. Mention arXiv:2610.10894 as a recent place where the same parity phenomenon appears.
2. Lemma 2.3: the Cayley-transform argument is standard; cite Liebeck and Osborne, "The generation of all rational orthogonal matrices", Amer. Math. Monthly (year to be checked: 1991 or 1994), and Đoković–Severini–Szöllősi, Proposition 8, for the orthogonal case.
3. The sentence "density in `U(n)` itself is due to Schmutz" rests on the abstract only. Read the paper before submission.
4. Introduction, after Theorem 1.2: the scalar statement is attributed to "the circle of results of Besicovitch and Mordell". Their theorems are about linear independence of radicals; the scalar statement follows from them but is not stated there as far as this search could tell. Word it as a consequence.
5. "Status of the claims": keep "we have not found"; add that the search covered square roots and polar factors over subfields, rational orthogonal and unitary groups, Hermitian forms over number fields, and exact synthesis.

All five were applied to `main.tex` in a later commit. Liebeck–Osborne is 1991 (vol. 98, 131–133), from a citing paper; Landherr is Abh. Math. Sem. Univ. Hamburg 11 (1935) 245–248, doi:10.1007/BF02940728, as listed in the journal's own archive; a citing paper gives 1936. The sentence on Schmutz was weakened and carries an author note; the paper is still unread. The edited file was not compiled: no LaTeX is installed in the environment used.

## Limits

- Not read: Schmutz (2008), paywalled, and the author's copy is on a host this environment cannot reach; Ikramov, "Square roots of Hermitian matrices and a rational algorithm for checking their congruence" (title seen only); Reams (1997); Landherr (1935); Liebeck–Osborne.
- MathSciNet and zbMATH were not available. Books were not searched. Results stated as exercises or lemmas under other names would not be found by these queries.
- Several arXiv full texts were read only in part; the table says which.
- The search was run by an AI assistant. It should be repeated or checked by a person, ideally a number theorist who works on Hermitian forms and someone from the exact-synthesis community, before any statement stronger than "not found" is made.
