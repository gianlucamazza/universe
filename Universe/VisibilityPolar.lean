/- Exact polar witnesses in arbitrary finite dimension.
   No spectral theorem or field descent is assumed by these certificates. -/
import Universe.VisibilityBounds
import Universe.Recoverability

namespace Universe.VisibilityPolar

open Universe.Ring Universe.RationalRecovery Universe.VisibilityBounds
open Universe.LocalRecovery (normSq)

variable {n : Nat}

/-- Represent any rational unitary map by a matrix.
Pick a preimage of each coordinate functional's representing basis vector. -/
theorem matrix_of_unitary (U : Col n → Col n) (hu : Unitary U) :
    ∃ W : Matrix n, act W = U := by
  classical
  let pre (i : Fin n) : Col n := Classical.choose (hu.2 (Universe.Recoverability.basis i))
  have hit (i : Fin n) : U (pre i) = Universe.Recoverability.basis i :=
    Classical.choose_spec (hu.2 _)
  let W : Matrix n := fun i j => (pre i j).conj
  refine ⟨W, ?_⟩
  funext x i
  change inner (pre i) x = U x i
  rw [← hu.1 (pre i) x, hit, Universe.Recoverability.basis_inner]

/-- Column representation of the transpose of the repository's cross matrix. -/
def columns (G : Matrix n) : Fin n → Col n := fun j i => G j i

def diagGain (v : Fin n → Col n) : Gauss :=
  (List.finRange n).foldr (fun i a => v i i + a) 0

theorem pair_diag (W G : Matrix n) :
    pair W G = diagGain (act W ∘ columns G) := rfl

/-- Equal Gram matrices suffice to attain the specified trace using a
rational gate, including singular matrices and arbitrary dimensions. -/
theorem attain_trace (G : Matrix n) (target : Fin n → Col n)
    (h : reduced (columns G) = reduced target) :
    ∃ W : Matrix n, Unitary (act W) ∧
      (∀ j, act W (columns G j) = target j) ∧
      pair W G = diagGain target := by
  obtain ⟨U, un, hits⟩ := (full_iff (columns G) target).mpr h
  obtain ⟨W, eq⟩ := matrix_of_unitary U un
  refine ⟨W, ?_, ?_, ?_⟩
  · rw [eq]
    exact un
  · intro j
    rw [eq]
    exact hits j
  · rw [pair_diag, eq]
    congr 1
    funext j
    exact hits j

/-- A Gram/trace witness plus a matching positive factor upper certificate
proves an exact global rational optimum. The certificate is finite and
contains no square roots, sign guesses or numerical tolerance. -/
theorem certified_optimum (G : Matrix n) (target : Fin n → Col n)
    (ts : List (Term n)) (c : Gauss)
    (h : reduced (columns G) = reduced target)
    (ht : diagGain target = c)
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
        reduced (columns G) = reduced target ∧ diagGain target = c ∧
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
