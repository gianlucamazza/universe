/-
Il massimo di `|tr (U M)|` sulle unitarie complesse è la traccia della radice
positiva `H` di `M* M`, ed è raggiunto.
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

namespace Descent

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Base in cui `M` ha colonne ortogonali di norma `d j`, con somma `tr H`. -/
theorem exists_columns {M H : Matrix n n ℂ} (hH : H.PosSemidef) (sq : H * H = Mᴴ * M) :
    ∃ (V : Matrix n n ℂ) (d : n → ℝ), V ∈ unitaryGroup n ℂ ∧ (∀ j, 0 ≤ d j) ∧
      (M * V)ᴴ * (M * V) = diagonal (fun j => (d j : ℂ) ^ 2) ∧ H.trace = ∑ j, (d j : ℂ) := by
  let V := (hH.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  let d := hH.isHermitian.eigenvalues
  let D : Matrix n n ℂ := diagonal fun i => (d i : ℂ)
  have hV : star V * V = 1 := Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary
  have spec : H = V * D * star V := by
    have := hH.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  refine ⟨V, d, hH.isHermitian.eigenvectorUnitary.2, hH.eigenvalues_nonneg, ?_,
    hH.isHermitian.trace_eq_sum_eigenvalues⟩
  calc (M * V)ᴴ * (M * V) = star V * (Mᴴ * M) * V := by
        rw [conjTranspose_mul, star_eq_conjTranspose]; simp only [Matrix.mul_assoc]
    _ = star V * (V * D * star V * (V * D * star V)) * V := by rw [← sq, ← spec]
    _ = (star V * V) * D * (star V * V) * D * (star V * V) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hV, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, diagonal_mul_diagonal]
      simp only [pow_two]

theorem column_norm {N : Matrix n n ℂ} {d : n → ℝ}
    (h : Nᴴ * N = diagonal (fun j => (d j : ℂ) ^ 2)) (j : n) :
    ∑ k, ‖N k j‖ ^ 2 = d j ^ 2 := by
  have e := congrFun (congrFun h j) j
  rw [mul_apply, diagonal_apply_eq] at e
  have : ((∑ k, ‖N k j‖ ^ 2 : ℝ) : ℂ) = ((d j ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply]
    exact (Complex.conj_mul' _).symm
  exact_mod_cast this

theorem norm_trace_le {M H : Matrix n n ℂ} (hH : H.PosSemidef) (sq : H * H = Mᴴ * M)
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) : ‖(U * M).trace‖ ≤ H.trace.re := by
  obtain ⟨V, d, hV, hd, gram, tr⟩ := exists_columns hH sq
  let N := star V * U * (M * V)
  have hN : Nᴴ * N = diagonal (fun j => (d j : ℂ) ^ 2) := by
    rw [← gram]
    have hV' : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp hV
    have hU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
    simp only [N, conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose]
    calc Vᴴ * Mᴴ * (Uᴴ * V) * (Vᴴ * U * (M * V))
        = Vᴴ * Mᴴ * (Uᴴ * (V * Vᴴ) * U) * (M * V) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV', Matrix.mul_one, hU', Matrix.mul_one]
  have t : (U * M).trace = N.trace := by
    have hV' : V * star V = 1 := mem_unitaryGroup_iff.mp hV
    calc (U * M).trace = (U * M * (V * star V)).trace := by rw [hV', Matrix.mul_one]
      _ = ((U * M * V) * star V).trace := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [trace_mul_comm]; simp only [N, Matrix.mul_assoc]
  rw [t, tr]
  have : (∑ j, (d j : ℂ)).re = ∑ j, d j := by simp
  rw [this]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (hd j) two_ne_zero).mp ?_
  rw [← column_norm hN j]
  exact Finset.single_le_sum (f := fun k => ‖N k j‖ ^ 2) (fun k _ => by positivity)
    (Finset.mem_univ j)

/-- Un fattore polare unitario raggiunge la traccia, anche per `M` singolare. -/
theorem exists_unitary {M H : Matrix n n ℂ} (hH : H.PosSemidef) (sq : H * H = Mᴴ * M) :
    ∃ U ∈ unitaryGroup n ℂ, (U * M).trace = H.trace := by
  obtain ⟨V, d, hV, hd, gram, tr⟩ := exists_columns hH sq
  let N := M * V
  let v : n → EuclideanSpace ℂ n := fun j => WithLp.toLp 2 fun k => ((d j)⁻¹ : ℂ) * N k j
  have ip (i j : n) : inner ℂ (v i) (v j) = ((d i)⁻¹ : ℂ) * (d j)⁻¹ * (Nᴴ * N) i j := by
    rw [mul_apply, Finset.mul_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [v, conjTranspose_apply]
    ring
  have on : Orthonormal ℂ (({j | d j ≠ 0} : Set n).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    change inner ℂ (v i) (v j) = _
    rw [ip, gram, diagonal_apply]
    by_cases h : i = j
    · subst h
      have : (d i : ℂ) ≠ 0 := by exact_mod_cast hi
      simp
      field_simp
    · simp [h]
  obtain ⟨b, hb⟩ := on.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let Q : Matrix n n ℂ := fun k j => b j k
  have hQ : Qᴴ * Q = 1 := by
    ext i j
    have := orthonormal_iff_ite.mp b.orthonormal i j
    rw [mul_apply, one_apply, ← this, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply]
    exact mul_comm _ _
  have hN : N = Q * diagonal fun j => (d j : ℂ) := by
    ext k j
    rw [mul_diagonal]
    by_cases h : d j = 0
    · have c := column_norm gram j
      rw [h, zero_pow two_ne_zero, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at c
      have := c k (Finset.mem_univ k)
      rw [h]
      simpa using this
    · have hc : (d j : ℂ) ≠ 0 := by exact_mod_cast h
      change N k j = b j k * _
      rw [hb j h]
      simp only [v]
      field_simp
  refine ⟨V * Qᴴ, mul_mem hV (Unitary.star_mem (mem_unitaryGroup_iff'.mpr hQ)), ?_⟩
  calc (V * Qᴴ * M).trace = (Qᴴ * N).trace := by
        rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    _ = _ := by rw [hN, ← Matrix.mul_assoc, hQ, Matrix.one_mul, trace_diagonal, tr]

end Descent
