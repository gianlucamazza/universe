import Descent.Criterion

set_option maxHeartbeats 1500000

namespace Descent
open Matrix Filter
open scoped Topology
open scoped ComplexOrder MatrixOrder
variable {n : ℕ}

/-- Squared Frobenius norm, in trace form. -/
noncomputable def frobSq (A : Matrix (Fin n) (Fin n) ℂ) : ℝ := (Aᴴ * A).trace.re

@[fun_prop] theorem continuous_frobSq : Continuous (frobSq : Matrix (Fin n) (Fin n) ℂ → ℝ) := by
  unfold frobSq
  fun_prop

/-- Complex balanced factors, including zero singular values. -/
theorem balanced_factors (G : Universe.VisibilityBounds.Matrix n) :
    ∃ X Y : Matrix (Fin n) (Fin n) ℂ, X * Yᴴ = ofColumns G ∧
      frobSq X = (root G).trace.re ∧ frobSq Y = (root G).trace.re := by
  let C := ofColumns G
  obtain ⟨V,d,hV,hd,gram,tr⟩ := exists_columns (root_pos G) (root_sq G)
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => (Real.sqrt (d i) : ℂ)
  let E : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => ((Real.sqrt (d i))⁻¹ : ℂ)
  let L : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => (d i : ℂ)
  let X := (C * V) * E
  let Y := V * D
  have hD : Dᴴ = D := by
    ext i j
    by_cases h : i = j
    · simp [D,h]
    · simp [D,h,Ne.symm h]
  have hE : Eᴴ = E := by
    ext i j
    by_cases h : i = j
    · simp [E,h]
    · simp [E,h,Ne.symm h]
  have hv : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp hV
  have hv' : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp hV
  have ds (j : Fin n) : (Real.sqrt (d j) : ℂ)^2 = (d j : ℂ) := by
    exact_mod_cast Real.sq_sqrt (hd j)
  have DD : D * D = L := by
    change (diagonal fun i => (Real.sqrt (d i) : ℂ)) * diagonal (fun i => (Real.sqrt (d i) : ℂ)) = diagonal (fun i => (d i : ℂ))
    rw [diagonal_mul_diagonal]
    congr 1
    funext j
    simpa [pow_two] using ds j
  have col_zero (j : Fin n) (h : d j = 0) (i : Fin n) : (C * V) i j = 0 := by
    have e := column_norm gram j
    rw [h, zero_pow two_ne_zero, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at e
    have ee := e i (Finset.mem_univ i)
    simpa [C] using ee
  have xED : (C * V) * E * D = C * V := by
    ext i j
    change (((C * V) * diagonal (fun i => ((Real.sqrt (d i))⁻¹ : ℂ))) * diagonal (fun i => (Real.sqrt (d i) : ℂ))) i j = _
    rw [mul_diagonal, mul_diagonal]
    by_cases h : d j = 0
    · simp [col_zero j h i, h]
    · have h0 : (Real.sqrt (d j) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hd j) (Ne.symm h)))
      rw [mul_assoc, inv_mul_cancel₀ h0, mul_one]
  have xgram : Xᴴ * X = L := by
    change ((C * V) * E)ᴴ * ((C * V) * E) = L
    rw [conjTranspose_mul, hE]
    calc E * (C * V)ᴴ * ((C * V) * E) = E * ((C * V)ᴴ * (C * V)) * E := by simp only [Matrix.mul_assoc]
      _ = L := by
        rw [show (C * V)ᴴ * (C * V) = diagonal (fun j => (d j : ℂ)^2) from gram]
        change diagonal (fun j => ((Real.sqrt (d j))⁻¹ : ℂ)) * diagonal (fun j => (d j : ℂ)^2) * diagonal (fun j => ((Real.sqrt (d j))⁻¹ : ℂ)) = diagonal (fun j => (d j : ℂ))
        rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
        congr 1
        funext j
        by_cases h : d j = 0
        · simp [h]
        · have h0 : (Real.sqrt (d j) : ℂ) ≠ 0 := by
            exact_mod_cast (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hd j) (Ne.symm h)))
          have : (Real.sqrt (d j) : ℂ)^2 = (d j : ℂ) := ds j
          rw [← this]
          field_simp
  have ygram : Yᴴ * Y = L := by
    change (V * D)ᴴ * (V * D) = L
    rw [conjTranspose_mul, hD]
    calc D * Vᴴ * (V * D) = D * (Vᴴ * V) * D := by simp only [Matrix.mul_assoc]
      _ = L := by rw [hv, Matrix.mul_one, DD]
  have htr : L.trace = (root G).trace := by
    change (diagonal fun j => (d j : ℂ)).trace = _
    rw [trace_diagonal, tr]
  refine ⟨X,Y,?_,?_,?_⟩
  · change ((C * V) * E) * (V * D)ᴴ = C
    rw [conjTranspose_mul,hD]
    rw [← Matrix.mul_assoc, xED, Matrix.mul_assoc, hv', Matrix.mul_one]
  · rw [frobSq,xgram,htr]
  · rw [frobSq,ygram,htr]

/-- Entrywise Gaussian-rational matrices form a dense set. -/
theorem gauss_matrix_dense : Dense {A : Matrix (Fin n) (Fin n) ℂ | ∀ i j, A i j ∈ gaussField} := by
  have h1 : Dense (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => (gaussField : Set ℂ)) :=
    dense_pi _ fun _ _ => dense_pi _ fun _ _ => gauss_dense
  refine h1.mono ?_
  intro A hA i j
  exact hA i trivial j trivial

/-- An exact unit-weight rational factorization of at most `2*n` columns,
with cost below every strict upper threshold. Residual correction avoids
any invertibility or rank assumptions. -/
theorem rational_factor_above (G : Universe.VisibilityBounds.Matrix n) (q : ℝ)
    (hq : optimum G < q) :
    ∃ X Y R S : Matrix (Fin n) (Fin n) ℂ,
      (∀ i j, X i j ∈ gaussField ∧ Y i j ∈ gaussField ∧ R i j ∈ gaussField ∧ S i j ∈ gaussField) ∧
      X * Yᴴ + R * Sᴴ = ofColumns G ∧
      (frobSq X + frobSq R) * (frobSq Y + frobSq S) < q := by
  obtain ⟨X0,Y0,xy,xc,yc⟩ := balanced_factors G
  let C := ofColumns G
  let s := (root G).trace.re
  let f : ℝ → ℝ := fun e => s * (s + frobSq ((e : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)))
  have cf : Continuous f := by fun_prop
  have f0 : f 0 = optimum G := by
    simp [f, frobSq, s, optimum, pow_two]
  have hf0 : f 0 < q := by rw [f0]; exact hq
  have ev : {x : ℝ | f x < q} ∈ 𝓝 0 := cf.continuousAt.eventually (gt_mem_nhds hf0)
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp ev
  obtain ⟨e,he,hed⟩ := exists_rat_btwn hδ
  have er : (e : ℝ) ≠ 0 := ne_of_gt he
  have e0 : (e : ℂ) ≠ 0 := by exact_mod_cast er
  have fe : f (e : ℝ) < q := by
    apply ball
    change dist (e : ℝ) 0 < δ
    rw [Real.dist_eq, sub_zero, abs_of_pos he]
    exact hed
  let J : Matrix (Fin n) (Fin n) ℂ := (e : ℂ) • 1
  let correction (p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :=
    (e : ℂ)⁻¹ • (C - p.1 * p.2ᴴ)
  let F (p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :=
    (frobSq p.1 + frobSq (correction p)) * (frobSq p.2 + frobSq J)
  have cF : Continuous F := by fun_prop
  have close : F (X0,Y0) < q := by
    have ecast : ((e : ℝ) : ℂ) = (e : ℂ) := by norm_cast
    have hcor : correction (X0,Y0) = 0 := by simp [correction,C,xy]
    have fz : frobSq (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by simp [frobSq]
    change (frobSq X0 + frobSq (correction (X0,Y0))) * (frobSq Y0 + frobSq J) < q
    rw [hcor,fz,add_zero,xc,yc]
    change s * (s + frobSq ((e : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))) < q
    change s * (s + frobSq (((e : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))) < q at fe
    rw [ecast] at fe
    exact fe
  have ev' := cF.continuousAt.eventually (gt_mem_nhds close)
  have dense := (gauss_matrix_dense (n := n)).prod (gauss_matrix_dense (n := n))
  obtain ⟨p,hp,hq'⟩ := ((mem_closure_iff_frequently.mp (dense (X0,Y0))).and_eventually ev').exists
  refine ⟨p.1,p.2,correction p,J,?_,?_,hq'⟩
  · intro i j
    refine ⟨hp.1 i j,hp.2 i j,?_,?_⟩
    · simp only [correction, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
      refine mul_mem (inv_mem (rat_mem e)) (sub_mem ⟨_,rfl⟩ ?_)
      exact mul_mem_entries gaussField hp.1 (fun i j => gauss_star _ (hp.2 j i)) i j
    · simp only [J,Matrix.smul_apply,smul_eq_mul]
      exact mul_mem (rat_mem e) (one_mem_entries gaussField i j)
  · have jh : Jᴴ = J := by
      ext i j
      by_cases h : i = j
      · simp [J,one_apply,h]
      · simp [J,one_apply,h,Ne.symm h]
    rw [jh]
    simp only [correction,J,Matrix.mul_smul,Matrix.mul_one,smul_smul]
    rw [show (e : ℂ) * (e : ℂ)⁻¹ = 1 from mul_inv_cancel₀ e0, one_smul]
    change p.1 * p.2ᴴ + (C - p.1 * p.2ᴴ) = C
    abel
end Descent
