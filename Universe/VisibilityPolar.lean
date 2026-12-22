/- Exact polar witnesses in arbitrary finite dimension.
   No spectral theorem or field descent is assumed by these certificates. -/
import Universe.VisibilityMaximum

namespace Universe.VisibilityPolar

open Universe.Ring Universe.RationalRecovery Universe.VisibilityBounds
open Universe.LocalRecovery (normSq)

variable {n : Nat}

/-- Equal Gram matrices suffice to attain the specified trace using a
rational gate, including singular matrices and arbitrary dimensions. -/
theorem attain_trace (G : Matrix n) (target : Fin n → Col n)
    (h : reduced G = reduced target) :
    ∃ W : Matrix n, Unitary (act W) ∧
      (∀ j, act W (G j) = target j) ∧
      pair W G = VisibilityMaximum.trace target := by
  obtain ⟨U, un, hits⟩ := (full_iff G target).mpr h
  obtain ⟨W, eq⟩ := VisibilityMaximum.matrix_of_unitary un
  refine ⟨W, ?_, ?_, ?_⟩
  · rw [eq]
    exact un
  · intro j
    rw [eq]
    exact hits j
  · rw [VisibilityMaximum.pair_trace, eq]
    congr 1
    funext j
    exact hits j

/-- A Gram/trace witness plus a matching positive factor upper certificate
proves an exact global rational optimum. The certificate is finite and
contains no square roots, sign guesses or numerical tolerance. -/
theorem certified_optimum (G : Matrix n) (target : Fin n → Col n)
    (ts : List (Term n)) (c : Gauss)
    (h : reduced G = reduced target)
    (ht : VisibilityMaximum.trace target = c)
    (hf : cross ts = G)
    (hc : cost Term.x ts * cost Term.y ts = normSq c) :
    (∃ W : Matrix n, Unitary (act W) ∧ pair W G = c) ∧
    ∀ W : Matrix n, Unitary (act W) → normSq (pair W G) ≤ normSq c := by
  obtain ⟨W, un, _, e⟩ := attain_trace G target h
  refine ⟨⟨W, un, e.trans ht⟩, ?_⟩
  intro V uV
  rw [← hf, factor_signal, ← hc]
  exact bound V uV ts

/-- The arithmetic obstruction does not depend on dimension. -/
theorem norm_obstruction (G : Matrix n) (t : Rat)
    (h : ¬ ∃ c : Gauss, normSq c = t) :
    ¬ ∃ W : Matrix n, Unitary (act W) ∧ normSq (pair W G) = t := by
  rintro ⟨W, _, hw⟩
  exact h ⟨pair W G, hw⟩

/-- Sufficient certificate interface for an iff criterion. The construction
of the positive root and matching factor witnesses is a separate task. -/
theorem criterion_of_witnesses (G : Matrix n) (t : Rat)
    (certs : ∀ c : Gauss, normSq c = t →
      ∃ (target : Fin n → Col n) (ts : List (Term n)),
        reduced G = reduced target ∧ VisibilityMaximum.trace target = c ∧
        cross ts = G ∧ cost Term.x ts * cost Term.y ts = t) :
    (∃ W : Matrix n, Unitary (act W) ∧ normSq (pair W G) = t) ↔
      ∃ c : Gauss, normSq c = t := by
  constructor
  · rintro ⟨W, _, hw⟩
    exact ⟨pair W G, hw⟩
  · rintro ⟨c, hc⟩
    obtain ⟨target, ts, h, ht, hf, he⟩ := certs c hc
    obtain ⟨⟨W, un, e⟩, _⟩ := certified_optimum G target ts c h ht hf (he.trans hc.symm)
    exact ⟨W, un, by rw [e, hc]⟩

end Universe.VisibilityPolar
