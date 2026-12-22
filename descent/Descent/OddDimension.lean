/-
In dimensione dispari l'ostacolo aritmetico sparisce per matrici invertibili.

Se `B² = t C* C` con `B` su ℚ(i), i determinanti danno `(det B)² = tⁿ |det C|²`.
Per `n = 2k + 1` questo scrive `t` come `|det B / (tᵏ det C)|²`.
L'invertibilità serve: in dimensione tre c'è una matrice singolare con ottimo 3/4.
-/
import Descent.Criterion

namespace Descent

open Matrix Universe.Ring Universe.RationalRecovery Universe.VisibilityMaximum
open scoped ComplexOrder

variable {n : ℕ}

/-- Un ottimo razionale in dimensione dispari è somma di due quadrati razionali. -/
theorem odd_two_squares (G : Universe.VisibilityBounds.Matrix n) (hn : Odd n)
    (hd : (ofColumns G).det ≠ 0) (t : ℚ) (ht : optimum G = (t : ℝ)) :
    ∃ x y : ℚ, optimum G = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
  obtain ⟨B, hB, hBB, _, hBF⟩ := scaled_root G t ht
  by_cases h0 : t = 0
  · exact ⟨0, 0, by rw [ht, h0]; simp⟩
  obtain ⟨k, hk⟩ := hn
  let c := (ofColumns G).det
  have det_mem {A : Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, A i j ∈ gaussField) :
      A.det ∈ gaussField := by
    rw [det_apply]
    refine sum_mem fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    exact mul_mem (intCast_mem _ _) (prod_mem fun i _ => hA _ _)
  have hdet : B.det ^ 2 = (t : ℂ) ^ n * (star c * c) := by
    have := congrArg Matrix.det hBB
    rwa [det_mul, det_smul, det_mul, det_conjTranspose, Fintype.card_fin, ← pow_two] at this
  have hz : B.det / ((t : ℂ) ^ k * c) ∈ gaussField :=
    div_mem (det_mem hBF) (mul_mem (pow_mem (rat_mem t) k) (det_mem fun i j => ⟨_, rfl⟩))
  obtain ⟨g, hg⟩ := hz
  have t0 : (0 : ℝ) ≤ t := by rw [← ht]; exact sq_nonneg _
  have tne : (t : ℝ) ≠ 0 := by exact_mod_cast h0
  have cne : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have nt : ‖(t : ℂ)‖ = (t : ℝ) := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_of_nonneg t0]
  have hnorm : ‖B.det‖ ^ 2 = (t : ℝ) ^ n * ‖c‖ ^ 2 := by
    have := congrArg norm hdet
    rwa [norm_pow, norm_mul, norm_mul, norm_pow, nt, norm_star, ← pow_two] at this
  have key : ‖toC g‖ ^ 2 = (t : ℝ) := by
    rw [hg, norm_div, norm_mul, norm_pow, nt, div_pow, hnorm, hk]
    field_simp
    ring
  refine ⟨g.re, g.im, ?_⟩
  rw [ht, ← key, ← toC_normSq]
  simp only [Universe.LocalRecovery.normSq]
  push_cast
  ring

/-- **Dimensione dispari.** Per una matrice invertibile di dimensione dispari un massimo
fra le porte su ℚ(i) esiste se e solo se `(tr √(C* C))²` è razionale. -/
theorem odd_maximum_iff (G : Universe.VisibilityBounds.Matrix n) (hn : Odd n)
    (hd : (ofColumns G).det ≠ 0) :
    (∃ W, Maximum W G) ↔ ∃ t : ℚ, optimum G = (t : ℝ) := by
  rw [maximum_iff]
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨x ^ 2 + y ^ 2, by rw [h]; push_cast; rfl⟩
  · rintro ⟨t, ht⟩
    exact odd_two_squares G hn hd t ht

end Descent
