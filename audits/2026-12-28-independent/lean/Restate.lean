/- AUDIT ONLY (not part of the repository): the criterion restated with Mathlib notions
   alone, derived from `Descent.criterion`. If this compiles, the project's own
   definitions (Gauss, act, pair, Unitary, normSq, ofColumns) carry no hidden restriction. -/
import Descent

open Matrix
open scoped ComplexOrder MatrixOrder

def IsGaussRat (z : ℂ) : Prop := ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * Complex.I

theorem gaussRat_iff (z : ℂ) : IsGaussRat z ↔ z ∈ Descent.gaussField := by
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨⟨a, b⟩, by apply Complex.ext <;> simp [Descent.toC]⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g.re, g.im, by apply Complex.ext <;> simp [Descent.toC]⟩

theorem restated (n : ℕ) (C : Matrix (Fin n) (Fin n) ℂ) (hC : ∀ i j, IsGaussRat (C i j)) :
    (∃ U ∈ unitaryGroup (Fin n) ℂ, (∀ i j, IsGaussRat (U i j)) ∧
        ‖(U * C).trace‖ ^ 2 = ((CFC.sqrt (Cᴴ * C)).trace.re) ^ 2) ↔
      ∃ x y : ℚ, ((CFC.sqrt (Cᴴ * C)).trace.re) ^ 2 = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
  have hC' : ∀ i j, C i j ∈ Descent.gaussField := fun i j => (gaussRat_iff _).mp (hC i j)
  choose g hg using hC'
  let G : Universe.VisibilityBounds.Matrix n := fun j i => g i j
  have hG : Descent.ofColumns G = C := funext fun i => funext fun j => hg i j
  have hopt : Descent.optimum G = ((CFC.sqrt (Cᴴ * C)).trace.re) ^ 2 := by
    simp only [Descent.optimum, Descent.root, hG]
  rw [← hopt, ← Descent.criterion G]
  constructor
  · rintro ⟨U, hU, hF, h⟩
    obtain ⟨W, rfl⟩ := Descent.exists_gate (fun i j => (gaussRat_iff _).mp (hF i j))
    refine ⟨W, (Descent.gate_unitary W).mpr hU, ?_⟩
    rw [Descent.toC_normSq, Descent.toC_pair, hG]
    exact h
  · rintro ⟨W, hW, h⟩
    refine ⟨Descent.gate W, (Descent.gate_unitary W).mp hW,
      fun i j => (gaussRat_iff _).mpr ⟨W i j, rfl⟩, ?_⟩
    rw [Descent.toC_normSq, Descent.toC_pair, hG] at h
    exact h

#print axioms restated
