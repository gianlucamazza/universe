import Descent.Line
import Descent.Criterion
import Descent.CertificateCompleteness
import Descent.Fields
import Descent.OddDimension
import Descent.AttainmentContracts
import Descent.Spectral
import Descent.RootFromCut

namespace Descent
open Universe.RationalRecovery Universe.VisibilityMaximum
variable {n : ℕ}

/-- The zero branch needs neither division by the optimum nor full rank. -/
theorem zero_attained (G : Universe.VisibilityBounds.Matrix n) (h : optimum G = 0) :
    ∃ W, Maximum W G := by
  apply (maximum_iff G).mpr
  exact ⟨0, 0, by simp [h]⟩

/-- A rational obstruction in odd dimension forces singularity. -/
theorem obstruction_singular (G : Universe.VisibilityBounds.Matrix n) (hn : Odd n)
    (ht : ∃ t : ℚ, optimum G = (t : ℝ))
    (h : ¬ ∃ x y : ℚ, optimum G = (x : ℝ) ^ 2 + (y : ℝ) ^ 2) :
    (ofColumns G).det = 0 := by
  by_contra hd
  exact h ((maximum_iff G).mp ((odd_maximum_iff G hn hd).mpr ht))

/-- Even for singular matrices, every strict lower threshold is beaten
strictly below the supremum when the norm obstruction holds. -/
theorem strict_approximation (G : Universe.VisibilityBounds.Matrix n)
    (h : ¬ ∃ x y : ℚ, optimum G = (x : ℝ) ^ 2 + (y : ℝ) ^ 2)
    (b : ℝ) (hb : b < optimum G) :
    ∃ W, Unitary (Universe.VisibilityBounds.act W) ∧
      b < ((Universe.LocalRecovery.normSq (Universe.VisibilityBounds.pair W G) : ℚ) : ℝ) ∧
      ((Universe.LocalRecovery.normSq (Universe.VisibilityBounds.pair W G) : ℚ) : ℝ) <
        optimum G := by
  by_contra hnone
  apply (not_le.mpr hb)
  apply (rational_supremum G).2
  rintro _ ⟨W, hW, rfl⟩
  apply le_of_not_gt
  intro hgt
  apply hnone
  refine ⟨W, hW, hgt, lt_of_le_of_ne (gain_le G W hW) ?_⟩
  exact fun he => h ((criterion G).mp ⟨W, hW, he⟩)

end Descent
