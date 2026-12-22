/-
In dimensione dispari, per una matrice invertibile, un ottimo razionale è sempre
raggiunto. La radice riscalata ha entrate in ℚ(i) per la discesa; i determinanti
di `B² = t · C* C` scrivono `t` come norma di un elemento di ℚ(i).
-/
import Descent.Criterion

namespace Descent

open Matrix Universe.Ring Universe.RationalRecovery Universe.VisibilityMaximum
open scoped ComplexOrder MatrixOrder

variable {n : ℕ}

theorem det_mem_entries (F : Subfield ℂ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, A i j ∈ F) : A.det ∈ F := by
  let A' : Matrix (Fin n) (Fin n) F := fun i j => ⟨A i j, hA i j⟩
  have dm : F.subtype A'.det = A.det := by rw [RingHom.map_det]; rfl
  rw [← dm]
  exact A'.det.2

/-- Se l'ottimo è un razionale `t`, la radice riscalata `(tr √(C* C)) · √(C* C)` ha
entrate in ℚ(i), è hermitiana e il suo quadrato è `t · C* C`. -/
theorem scaled_root (G : Universe.VisibilityBounds.Matrix n) (t : ℚ)
    (ht : optimum G = (t : ℝ)) :
    ∃ B : Matrix (Fin n) (Fin n) ℂ, B.IsHermitian ∧ (∀ i j, B i j ∈ gaussField) ∧
      B * B = (t : ℂ) • ((ofColumns G)ᴴ * ofColumns G) := by
  let T := (root G).trace.re
  have hTC : (T : ℂ) * T = (t : ℂ) := by
    rw [← pow_two]; exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) ht
  let B : Matrix (Fin n) (Fin n) ℂ := (T : ℂ) • root G
  have hB : B.PosSemidef := (root_pos G).smul (Complex.zero_le_real.mpr (root_trace G).1)
  have hBB : B * B = (t : ℂ) • ((ofColumns G)ᴴ * ofColumns G) := by
    simp only [B, Matrix.smul_mul, Matrix.mul_smul, smul_smul, root_sq, hTC]
  have ratF (q : ℚ) : (q : ℂ) ∈ gaussField := ⟨⟨q, 0⟩, toC_rat q⟩
  have trB : B.trace = (t : ℂ) := by
    rw [trace_smul, (root_trace G).2, smul_eq_mul]
    exact hTC
  refine ⟨B, hB.isHermitian, root_mem gaussField hB (fun i j => ?_) (by rw [trB]; exact ratF t),
    hBB⟩
  rw [hBB, Matrix.smul_apply, smul_eq_mul]
  refine mul_mem (ratF t) ?_
  rw [← toC_reduced]
  exact ⟨_, rfl⟩

/-- **Dimensione dispari.** Per `C` invertibile di dimensione dispari, un ottimo
razionale è somma di due quadrati razionali. -/
theorem odd_two_squares (hn : Odd n) (G : Universe.VisibilityBounds.Matrix n)
    (hG : (ofColumns G).det ≠ 0) (t : ℚ) (ht : optimum G = (t : ℝ)) :
    ∃ x y : ℚ, optimum G = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
  by_cases h0 : t = 0
  · exact ⟨0, 0, by rw [ht, h0]; simp⟩
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨B, hH, hF, hBB⟩ := scaled_root G t ht
  have tC : (t : ℂ) ≠ 0 := by exact_mod_cast h0
  have ratF (q : ℚ) : (q : ℂ) ∈ gaussField := ⟨⟨q, 0⟩, toC_rat q⟩
  let d := B.det
  let m := (ofColumns G).det
  have dstar : star d = d := by
    have := congrArg Matrix.det hH.eq
    rwa [det_conjTranspose] at this
  have dd : d * d = (t : ℂ) ^ (2 * k + 1) * (star m * m) := by
    have := congrArg Matrix.det hBB
    rwa [det_mul, det_smul, det_mul, det_conjTranspose, Fintype.card_fin] at this
  let w : ℂ := d / ((t : ℂ) ^ k * m)
  have hw : w ∈ gaussField :=
    div_mem (det_mem_entries _ hF)
      (mul_mem (pow_mem (ratF t) k) (det_mem_entries _ fun i j => ⟨_, rfl⟩))
  have ww : w * star w = (t : ℂ) := by
    have ms : star m ≠ 0 := star_ne_zero.mpr hG
    simp only [w, star_div₀, star_mul', star_pow, dstar]
    rw [show star (t : ℂ) = (t : ℂ) from by
      rw [← Complex.ofReal_ratCast]; exact Complex.conj_ofReal _]
    have hm : m ≠ 0 := hG
    rw [div_mul_div_comm, div_eq_iff (by positivity), dd]
    ring
  obtain ⟨g, hg⟩ := hw
  refine ⟨g.re, g.im, ?_⟩
  have e : ((Universe.LocalRecovery.normSq g : ℚ) : ℝ) = (t : ℝ) := by
    rw [toC_normSq, hg, ← Complex.normSq_eq_norm_sq]
    have := congrArg Complex.re ww
    rw [Complex.star_def, Complex.mul_conj] at this
    simpa using this
  rw [ht, ← e]
  simp only [Universe.LocalRecovery.normSq]
  push_cast
  ring

/-- Per `C` invertibile di dimensione dispari, un massimo fra le porte su ℚ(i) esiste
se e solo se `(tr √(C* C))²` è razionale. -/
theorem odd_maximum_iff (hn : Odd n) (G : Universe.VisibilityBounds.Matrix n)
    (hG : (ofColumns G).det ≠ 0) :
    (∃ W, Maximum W G) ↔ ∃ t : ℚ, optimum G = (t : ℝ) := by
  rw [maximum_iff]
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨x ^ 2 + y ^ 2, by rw [h]; push_cast; ring⟩
  · rintro ⟨t, ht⟩
    exact odd_two_squares hn G hG t ht

end Descent
