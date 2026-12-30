import Descent.Spectral

namespace Descent
open Matrix
open scoped ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Adjoin all entries, including the base field even for an empty matrix. -/
noncomputable def entryField (F : Subfield ℂ) (B : Matrix n n ℂ) :=
  Subfield.closure ((F : Set ℂ) ∪ {z | ∃ i j, B i j = z})

noncomputable def scalarField (F : Subfield ℂ) (z : ℂ) :=
  Subfield.closure ((F : Set ℂ) ∪ {z})

omit [Fintype n] [DecidableEq n] in
lemma entry_mem (F : Subfield ℂ) (B : Matrix n n ℂ) (i j : n) :
    B i j ∈ entryField F B := Subfield.subset_closure (Or.inr ⟨i,j,rfl⟩)

/-- The trace is a single generator for the entire positive root matrix. -/
theorem root_field (F : Subfield ℂ) {B : Matrix n n ℂ} (h : B.PosSemidef)
    (sq : ∀ i j, (B * B) i j ∈ F) :
    entryField F B = scalarField F B.trace := by
  apply le_antisymm
  · apply Subfield.closure_le.mpr
    rintro z (hz | ⟨i,j,rfl⟩)
    · exact Subfield.subset_closure (Or.inl hz)
    exact root_mem (scalarField F B.trace) h
      (fun a b => Subfield.subset_closure (Or.inl (sq a b)))
      (Subfield.subset_closure (Or.inr rfl)) i j
  · apply Subfield.closure_le.mpr
    rintro z (hz | hz)
    · exact Subfield.subset_closure (Or.inl hz)
    change z = B.trace at hz
    rw [hz, Matrix.trace]
    exact (entryField F B).sum_mem fun i _ => entry_mem F B i i

/-- For a separated top cluster, one spectral sum generates precisely the
field of all entries of the (possibly oblique) spectral projector. -/
theorem projector_field (F : Subfield ℂ) (A U V : Matrix n n ℂ) (b : n → ℝ)
    (s : Finset n) (c : ℝ) (ha : ∀ i j, A i j ∈ F)
    (uv : U * V = 1) (vu : V * U = 1)
    (spec : A = U * diagonal (fun i => (b i : ℂ)) * V)
    (gap : ∀ i, if i ∈ s then c < b i else b i < c) :
    entryField F (U * diagonal (fun i => if i ∈ s then (1 : ℂ) else 0) * V) =
      scalarField F (∑ i ∈ s, (b i : ℂ)) := by
  let d : n → ℂ := fun i => if i ∈ s then 1 else 0
  let P := U * diagonal d * V
  have eq : P * P = P := by
    have dd : diagonal d * diagonal d = diagonal d := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      simp [d]
    unfold P
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc V U, vu, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal d) (diagonal d), dd]
  apply le_antisymm
  · apply Subfield.closure_le.mpr
    rintro z (hz | ⟨i,j,rfl⟩)
    · exact Subfield.subset_closure (Or.inl hz)
    exact Spectral.projector (scalarField F (∑ k ∈ s, (b k : ℂ))) A U V b s c
      (fun a e => Subfield.subset_closure (Or.inl (ha a e))) uv vu spec gap
      (Subfield.subset_closure (Or.inr rfl)) i j
  · apply Subfield.closure_le.mpr
    rintro z (hz | hz)
    · exact Subfield.subset_closure (Or.inl hz)
    change z = ∑ i ∈ s, (b i : ℂ) at hz
    rw [hz]
    exact (Spectral.top_iff (entryField F P) A U V b s c
      (fun a e => Subfield.subset_closure (Or.inl (ha a e))) uv vu spec gap).mp
      ⟨P,entry_mem F P,eq,eq⟩

end Descent
