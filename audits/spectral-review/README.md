# Request for independent review · spectral descent

30 December 2026 · Unsent drafts. No invitation, acceptance or human verdict has been recorded. AI assisted the proofs, tests and literature review. This packet is separate from the [release register](../../plans/release-2.0-review.md).

## Start with the statements

Let F be any subfield of ℂ. A is diagonalizable with entries in F and real spectrum. Select all eigenvalues strictly above a real separator outside the spectrum, with multiplicity. Write S for their sum, V for their subspace and P for the spectral projection along the remaining eigenspaces. F(M) adjoins every entry of M to F.

- **S** — V has an F-defined basis exactly when S belongs to F. The Lean definition uses an F-valued projection Q with PQ = Q and QP = P. Please check the translation to the basis formulation. The eigenbasis may be complex and nonunitary.
- **R** — For a Hermitian positive semidefinite B with square over F, trace membership implies entry membership. Recover B from the lower left block of a spectral projection, first replacing its zero eigenvalues by one.
- **F** — Under those respective hypotheses F(P) = F(S) and F(B) = F(tr B). These equalities follow by changing the base field.
- **A** — Separately assess whether the [application to Gaussian rational unitaries](../../papers/arithmetic-attainment/main.tex) follows immediately from known work. Do not infer priority from the formalization.

Try a reconstruction before reading the proof. In particular test a repeated eigenvalue straddling a proposed cut, cancellation in a nonextremal pair, a singular square and a field not stable under complex conjugation. Distinguish the need for a unique maximal selection from squarefreeness of an entire resolvent.

## Exact versions

| Key     | Commit and source                                                                                                                                                    | Commands after checkout                              |
| ------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------- |
| S       | [95f0af1b4e4ff19bf20b4748b013e889609f89f1](https://github.com/gianlucamazza/universe/blob/95f0af1b4e4ff19bf20b4748b013e889609f89f1/descent/Descent/Spectral.lean)    | python -m pytest -q tests/test_spectral_descent.py   |
| R       | [926b4255c8da2a458e3d466d106cb82020975c62](https://github.com/gianlucamazza/universe/blob/926b4255c8da2a458e3d466d106cb82020975c62/descent/Descent/RootFromCut.lean) | python -m pytest -q tests/test_root_from_cut.py      |
| F       | [3c05edb7996bb783884ff66adb7eebfd41a714bb](https://github.com/gianlucamazza/universe/blob/3c05edb7996bb783884ff66adb7eebfd41a714bb/descent/Descent/Fields.lean)      | python -m pytest -q tests/test_trace_fields.py       |
| Sources | [ac95144c199d301e360a284891716a9ee926fc64](https://github.com/gianlucamazza/universe/blob/ac95144c199d301e360a284891716a9ee926fc64/researches/spectral-prior-art.md) | python -m pytest -q tests/test_spectral_prior_art.py |

Use separate fresh checkouts for each SHA. R and F independently include S. For each of S, R and F, enter descent/ and run the following with the pinned toolchain and dependencies.

```sh
lake exe cache get
lake build --wfail
lake env lean Audit.lean
```

From descent/ run `lake env lean /absolute/path/to/Statements.lean` using [the attached file](Statements.lean) for S, R or F. For R also inspect Descent.Spectral.root_from_cut. For F inspect Descent.root_field and Descent.projector_field with #print axioms. Record head, manifest, exit status, tools and logs. A local replay by an author does not count as external reproduction.

## Three private invitation templates

### Matrix equations

Dear Professor,

I am Gianluca Mazza, an independent software engineer working on exactly checkable matrix optimization. Could you help identify the closest earlier result for claim R, including repeated eigenvalues and singular matrices? I would especially value a precise pointer to the scope of Ingraham or Ikramov, and whether selecting the positive branch is already implicit there. The attached AI-assisted note states the hypotheses and separates the optimization application.

Best regards,  
Gianluca Mazza

### Computational Galois theory

Dear Professor,

I am studying the field of definition of a spectral projector. Could you check whether claims S and F are standard specializations of relative resolvents? The selected sum is uniquely maximal, while other subset sums can collide. I would appreciate a reference covering multiplicities or a correction to the reduction. The formalization and source comparison were prepared with AI assistance.

Best regards,  
Gianluca Mazza

### Spectral methods

Dear Professor,

I am seeking a mathematical reading of a short AI-assisted note on spectral cuts. Does the literature on additive compounds already state the field identity for an oblique leading projector? I would welcome a check of the doubled matrix construction, particularly what happens at zero, and any relevant reference.

Best regards,  
Gianluca Mazza

## Return form

For each of S, R, F and A give the version, conflicts, checked hypotheses, correctness verdict (valid, gap, counterexample or unchecked), attribution (earlier statement, immediate corollary, distinct contribution or unresolved), exact source and page, proof dependencies, significance and requested correction. Separately state whether quotation is permitted. Keep correspondence private. A missing response leaves the claim unreviewed.
