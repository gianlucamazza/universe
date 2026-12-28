import Descent.Criterion
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic

namespace Descent
open Matrix Polynomial
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem trace_re_mono {A B : Matrix n n ℂ} (h : A ≤ B) : A.trace.re ≤ B.trace.re := by
  have p := Complex.nonneg_iff.mp (sub_nonneg.mpr h).posSemidef.trace_nonneg
  rw [trace_sub, Complex.sub_re] at p
  exact sub_nonneg.mp p.1

theorem trace_square_enclosure {A X Y : Matrix n n ℂ}
    (hy : Y.PosSemidef) (hx : X.PosSemidef)
    (hl : Y * Y ≤ A) (hu : A ≤ X * X) :
    Y.trace.re ^ 2 ≤ (CFC.sqrt A).trace.re ^ 2 ∧
      (CFC.sqrt A).trace.re ^ 2 ≤ X.trace.re ^ 2 := by
  have lo := CFC.sqrt_le_sqrt _ _ hl
  have hi := CFC.sqrt_le_sqrt _ _ hu
  rw [CFC.sqrt_mul_self _ hy.nonneg] at lo
  rw [CFC.sqrt_mul_self _ hx.nonneg] at hi
  have y0 := (Complex.nonneg_iff.mp hy.trace_nonneg).1
  have a0 := (Complex.nonneg_iff.mp (CFC.sqrt_nonneg A).posSemidef.trace_nonneg).1
  exact ⟨pow_le_pow_left₀ y0 (trace_re_mono lo) 2,
    pow_le_pow_left₀ a0 (trace_re_mono hi) 2⟩

theorem trace_integral_of_square_entries {B : Matrix n n ℂ} (hB : B.IsHermitian)
    (h : ∀ i j, IsIntegral ℤ ((B * B) i j)) : IsIntegral ℤ B.trace := by
  let S := integralClosure ℤ ℂ
  let M : Matrix n n S := fun i j => ⟨(B * B) i j, h i j⟩
  have hm : M.map (algebraMap S ℂ) = B * B := rfl
  let V := (hB.eigenvectorUnitary : Matrix n n ℂ)
  let d := hB.eigenvalues
  let D : Matrix n n ℂ := diagonal fun i => (d i : ℂ)
  have hV : star V * V = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have spec : B = V * D * star V := by
    have := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have bsq : B * B = V * (D * D) * star V := by
    rw [spec]
    calc (V * D * star V) * (V * D * star V) = V * D * (star V * V) * D * star V := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one, Matrix.mul_assoc V D D]
  have hchar : (B * B).charpoly = ∏ i, (X - C ((d i : ℂ) ^ 2)) := by
    rw [bsq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul,
      diagonal_mul_diagonal, Matrix.charpoly_diagonal]
    simp only [pow_two]
  rw [hB.trace_eq_sum_eigenvalues]
  apply IsIntegral.sum
  intro i _
  apply IsIntegral.of_pow (n := 2) (by decide)
  apply isIntegral_trans (A := S)
  refine ⟨M.charpoly, M.charpoly_monic, ?_⟩
  rw [← eval_map, ← Matrix.charpoly_map, hm, hchar, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [d])
/-- A rational optimum belongs to the grid cleared by the Gram matrix. -/
theorem rational_optimum_grid {m : ℕ} (G : Universe.VisibilityBounds.Matrix m)
    (N : ℕ) (hN : 0 < N)
    (hclear : ∀ i j, ∃ a b : ℤ,
      (N : ℂ) * ((ofColumns G)ᴴ * ofColumns G) i j = (a : ℂ) + (b : ℂ) * Complex.I)
    (t : ℚ) (ht : optimum G = (t : ℝ)) : ∃ k : ℤ, (N : ℚ) * t = (k : ℚ) := by
  let r : ℝ := Real.sqrt N
  let B : Matrix (Fin m) (Fin m) ℂ := (r : ℂ) • root G
  have hr : r ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
  have hrC : (r : ℂ) * r = (N : ℂ) := by
    rw [← pow_two]
    exact_mod_cast hr
  have hB : B.PosSemidef := (root_pos G).smul (Complex.zero_le_real.mpr (Real.sqrt_nonneg _))
  have hs : B * B = (N : ℂ) • ((ofColumns G)ᴴ * ofColumns G) := by
    simp only [B, Matrix.smul_mul, Matrix.mul_smul, smul_smul, root_sq, hrC]
  have hi : IsIntegral ℤ B.trace := trace_integral_of_square_entries hB.isHermitian (by
    intro i j
    rw [hs, Matrix.smul_apply, smul_eq_mul]
    obtain ⟨a,b,e⟩ := hclear i j
    rw [e]
    exact (isIntegral_intCast a).add ((isIntegral_intCast b).mul (Complex.isIntegral_I ℤ)))
  have hval : B.trace ^ 2 = (N : ℂ) * (t : ℂ) := by
    rw [show B.trace = (r : ℂ) * ((root G).trace.re : ℂ) by
      change ((r : ℂ) • root G).trace = _
      rw [trace_smul, smul_eq_mul]
      exact congrArg ((r : ℂ) * ·) (root_trace G).2, mul_pow, pow_two, hrC]
    have htC : ((root G).trace.re : ℂ) ^ 2 = (t : ℂ) := by
      exact_mod_cast ht
    rw [htC]
  have hI := hi.pow 2
  rw [hval] at hI
  have qI : IsIntegral ℤ ((N : ℚ) * t) := by
    apply (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)).mp
    simpa using hI
  obtain ⟨k,hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp qI
  exact ⟨k, by simpa using hk.symm⟩

/-- No admissible grid point in a certified interval implies nonattainment. -/
theorem irrational_of_grid_exclusion {m : ℕ} (G : Universe.VisibilityBounds.Matrix m)
    (N : ℕ) (hN : 0 < N)
    (hclear : ∀ i j, ∃ a b : ℤ,
      (N : ℂ) * ((ofColumns G)ᴴ * ofColumns G) i j = (a : ℂ) + (b : ℂ) * Complex.I)
    (lo hi : ℝ) (hl : lo ≤ optimum G) (hh : optimum G ≤ hi)
    (hgrid : ∀ k : ℤ, ¬ ((N : ℝ) * lo ≤ (k : ℝ) ∧ (k : ℝ) ≤ (N : ℝ) * hi)) :
    ¬ ∃ t : ℚ, optimum G = (t : ℝ) := by
  rintro ⟨t,ht⟩
  obtain ⟨k,hk⟩ := rational_optimum_grid G N hN hclear t ht
  have hkR : (N : ℝ) * optimum G = (k : ℝ) := by rw [ht]; exact_mod_cast hk
  exact hgrid k ⟨hkR ▸ mul_le_mul_of_nonneg_left hl (by positivity),
    hkR ▸ mul_le_mul_of_nonneg_left hh (by positivity)⟩
/-- A replayed exact PSD enclosure excluding the rational grid proves
nonattainment. No assertion about convergence of the numerical search. -/
theorem nonattainment_of_checked_enclosure {m : ℕ} (G : Universe.VisibilityBounds.Matrix m)
    (N : ℕ) (hN : 0 < N)
    (hclear : ∀ i j, ∃ a b : ℤ,
      (N : ℂ) * ((ofColumns G)ᴴ * ofColumns G) i j = (a : ℂ) + (b : ℂ) * Complex.I)
    (Y X : Matrix (Fin m) (Fin m) ℂ)
    (hy : Y.PosSemidef) (hx : X.PosSemidef)
    (hl : Y * Y ≤ (ofColumns G)ᴴ * ofColumns G)
    (hu : (ofColumns G)ᴴ * ofColumns G ≤ X * X)
    (hgrid : ∀ k : ℤ, ¬ ((N : ℝ) * Y.trace.re ^ 2 ≤ (k : ℝ) ∧
      (k : ℝ) ≤ (N : ℝ) * X.trace.re ^ 2)) :
    ¬ ∃ W, Universe.VisibilityMaximum.Maximum W G := by
  obtain ⟨lo,hi⟩ := trace_square_enclosure hy hx hl hu
  have irrational := irrational_of_grid_exclusion G N hN hclear _ _ lo hi hgrid
  intro h
  obtain ⟨a,b,hab⟩ := (maximum_iff G).mp h
  apply irrational
  refine ⟨a^2+b^2, ?_⟩
  rw [hab]
  push_cast
  ring

end Descent
