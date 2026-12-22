/-
Densità: un valore di `|tr (U M)|` raggiunto da una unitaria complessa è
approssimato da unitarie a entrate in un sottocampo denso chiuso per coniugio.
Trasformata di Cayley, dopo una fase globale che allontana lo spettro da `-1`.
-/
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Separation.Connected
import Mathlib.Tactic

namespace Descent

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Una fase `ω` per cui `1 + ω U` è invertibile. -/
theorem exists_phase (U : Matrix n n ℂ) : ∃ ω : ℂ, ‖ω‖ = 1 ∧ IsUnit (1 + ω • U).det := by
  let p : Polynomial ℂ := U.charpoly
  have hp : p ≠ 0 := U.charpoly_monic.ne_zero
  have inf : (Metric.sphere (0 : ℂ) 1).Infinite := by
    have h : IsPreconnected (Metric.sphere (0 : ℂ) 1) :=
      isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1
    exact h.infinite_of_nontrivial ⟨1, by simp, -1, by simp, by norm_num⟩
  obtain ⟨μ, hμ, hr⟩ := inf.exists_notMem_finset p.roots.toFinset
  have h1 : ‖μ‖ = 1 := by simpa using hμ
  have h0 : μ ≠ 0 := by rintro rfl; simp at h1
  refine ⟨-μ⁻¹, by simp [h1], ?_⟩
  have ne : p.eval μ ≠ 0 := fun h => hr (by simpa [hp] using h)
  have e : 1 + (-μ⁻¹) • U = μ⁻¹ • (scalar n μ - U) := by
    rw [smul_sub, neg_smul, ← sub_eq_add_neg]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h, h0, one_apply]
  rw [e, det_smul, isUnit_iff_ne_zero]
  refine mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) ?_
  rwa [← eval_charpoly]

/-- Trasformata di Cayley. -/
noncomputable def cayley (K : Matrix n n ℂ) : Matrix n n ℂ := (1 - K) * (1 + K)⁻¹

theorem cayley_unitary {K : Matrix n n ℂ} (hK : Kᴴ = -K) (hd : IsUnit (1 + K).det) :
    cayley K ∈ unitaryGroup n ℂ := by
  have h1 : (1 + K)ᴴ = 1 - K := by simp [hK, sub_eq_add_neg]
  have h2 : (1 - K)ᴴ = 1 + K := by simp [hK]
  have hd' : IsUnit (1 - K).det := by rw [← h1, det_conjTranspose]; exact hd.star
  have c : (1 + K) * (1 - K) = (1 - K) * (1 + K) := by noncomm_ring
  rw [mem_unitaryGroup_iff']
  change (cayley K)ᴴ * cayley K = 1
  unfold cayley
  rw [conjTranspose_mul, conjTranspose_nonsing_inv, h1, h2]
  calc (1 - K)⁻¹ * (1 + K) * ((1 - K) * (1 + K)⁻¹)
      = (1 - K)⁻¹ * ((1 + K) * (1 - K)) * (1 + K)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = ((1 - K)⁻¹ * (1 - K)) * ((1 + K) * (1 + K)⁻¹) := by rw [c]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul _ hd', mul_nonsing_inv _ hd, Matrix.one_mul]

/-- Ogni unitaria con `1 + U` invertibile è una trasformata di Cayley. -/
theorem exists_cayley {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (hd : IsUnit (1 + U).det) :
    ∃ K : Matrix n n ℂ, Kᴴ = -K ∧ IsUnit (1 + K).det ∧ cayley K = U := by
  have hs : (1 + U)ᴴ = Uᴴ * (1 + U) := by
    rw [Matrix.mul_add, show Uᴴ * U = 1 from mem_unitaryGroup_iff'.mp hU]
    simp [add_comm]
  have hm : (1 - U)ᴴ = -(Uᴴ * (1 - U)) := by
    rw [Matrix.mul_sub, show Uᴴ * U = 1 from mem_unitaryGroup_iff'.mp hU]
    simp
  have i1 := mul_nonsing_inv _ hd
  have i2 := nonsing_inv_mul _ hd
  have hds : IsUnit ((1 + U)ᴴ).det := by rw [det_conjTranspose]; exact hd.star
  have hinv : (1 + U)⁻¹ * (1 - U) = (1 - U) * (1 + U)⁻¹ := by
    have c : (1 - U) * (1 + U) = (1 + U) * (1 - U) := by noncomm_ring
    calc (1 + U)⁻¹ * (1 - U) = (1 + U)⁻¹ * ((1 - U) * (1 + U)) * (1 + U)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, i1, Matrix.mul_one]
      _ = ((1 + U)⁻¹ * (1 + U)) * (1 - U) * (1 + U)⁻¹ := by rw [c]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [i2, Matrix.one_mul]
  have plus : 1 + cayley U = (2 : ℂ) • (1 + U)⁻¹ := by
    calc 1 + cayley U = (1 + U) * (1 + U)⁻¹ + (1 - U) * (1 + U)⁻¹ := by rw [i1]; rfl
      _ = ((2 : ℂ) • (1 : Matrix n n ℂ)) * (1 + U)⁻¹ := by
        rw [← Matrix.add_mul]; congr 1; rw [two_smul]; abel
      _ = _ := by rw [Matrix.smul_mul, Matrix.one_mul]
  have minus : 1 - cayley U = (2 : ℂ) • (U * (1 + U)⁻¹) := by
    calc 1 - cayley U = (1 + U) * (1 + U)⁻¹ - (1 - U) * (1 + U)⁻¹ := by rw [i1]; rfl
      _ = ((2 : ℂ) • U) * (1 + U)⁻¹ := by
        rw [← Matrix.sub_mul]; congr 1; rw [two_smul]; abel
      _ = _ := by rw [Matrix.smul_mul]
  have hp : (1 + cayley U) * ((1 / 2 : ℂ) • (1 + U)) = 1 := by
    rw [plus, Matrix.smul_mul, Matrix.mul_smul, i2, smul_smul]; norm_num
  have hu : IsUnit (1 + cayley U).det :=
    (isUnit_iff_isUnit_det _).mp (IsUnit.of_mul_eq_one _ hp)
  refine ⟨cayley U, ?_, hu, ?_⟩
  · have a : (1 + U)ᴴ * (cayley U)ᴴ = (1 + U)ᴴ * -cayley U := by
      unfold cayley
      have l : ((1 - U) * (1 + U)⁻¹)ᴴ = ((1 + U)ᴴ)⁻¹ * (1 - U)ᴴ := by
        rw [conjTranspose_mul, conjTranspose_nonsing_inv]
      rw [l, ← Matrix.mul_assoc, mul_nonsing_inv _ hds, Matrix.one_mul, hm, hs, Matrix.mul_neg,
        ← hinv, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + U), i1, Matrix.one_mul]
    have b := congrArg (fun X => ((1 + U)ᴴ)⁻¹ * X) a
    simpa only [← Matrix.mul_assoc, nonsing_inv_mul _ hds, Matrix.one_mul] using b
  · have e : (1 + cayley U)⁻¹ = (1 / 2 : ℂ) • (1 + U) := inv_eq_right_inv hp
    change (1 - cayley U) * (1 + cayley U)⁻¹ = U
    rw [e, minus, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, i2, Matrix.mul_one, smul_smul]
    norm_num

theorem inv_mem_entries (F : Subfield ℂ) {A : Matrix n n ℂ} (hA : ∀ i j, A i j ∈ F)
    (hd : IsUnit A.det) (i j : n) : A⁻¹ i j ∈ F := by
  let A' : Matrix n n F := fun i j => ⟨A i j, hA i j⟩
  have m : A'.map F.subtype = A := rfl
  have dm : F.subtype A'.det = A.det := by rw [RingHom.map_det]; rfl
  have hd' : IsUnit A'.det := by
    rw [isUnit_iff_ne_zero] at hd ⊢
    intro h
    rw [h, map_zero] at dm
    exact hd dm.symm
  have e : A⁻¹ = (A'⁻¹).map F.subtype := by
    refine inv_eq_right_inv ?_
    rw [← m, ← Matrix.map_mul, mul_nonsing_inv _ hd']
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [e]
  exact (A'⁻¹ i j).2

omit [DecidableEq n] in
theorem mul_mem_entries (F : Subfield ℂ) {A B : Matrix n n ℂ} (hA : ∀ i j, A i j ∈ F)
    (hB : ∀ i j, B i j ∈ F) (i j : n) : (A * B) i j ∈ F := by
  rw [mul_apply]
  exact sum_mem fun k _ => mul_mem (hA i k) (hB k j)

omit [Fintype n] in
theorem one_mem_entries (F : Subfield ℂ) (i j : n) : (1 : Matrix n n ℂ) i j ∈ F := by
  rw [one_apply]
  split
  · exact one_mem F
  · exact zero_mem F

/-- **Densità.** Ogni soglia sotto un valore complesso è superata in `F`. -/
theorem exists_near (F : Subfield ℂ) (hF : Dense (F : Set ℂ)) (star_mem : ∀ z ∈ F, star z ∈ F)
    (M : Matrix n n ℂ) {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) {q : ℝ}
    (hq : q < ‖(U * M).trace‖) :
    ∃ W ∈ unitaryGroup n ℂ, (∀ i j, W i j ∈ F) ∧ q < ‖(W * M).trace‖ := by
  obtain ⟨ω, hω, hd⟩ := exists_phase U
  have hωU : ω • U ∈ unitaryGroup n ℂ := by
    rw [mem_unitaryGroup_iff'] at hU ⊢
    rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, hU, smul_smul]
    have : star ω * ω = 1 := by
      have := Complex.conj_mul' ω
      rw [hω] at this
      simpa using this
    rw [this, one_smul]
  obtain ⟨K, hK, hKd, hKU⟩ := exists_cayley hωU hd
  let skew : Matrix n n ℂ → Matrix n n ℂ := fun X => (1 / 2 : ℂ) • (X - Xᴴ)
  have hs : skew K = K := by
    simp only [skew, hK, sub_neg_eq_add, ← two_smul ℂ K, smul_smul]
    norm_num
  have cs : Continuous skew := by fun_prop
  have cd : Continuous fun X => (1 + skew X).det := by fun_prop
  have ca : ContinuousAt (fun X => ‖(cayley (skew X) * M).trace‖) K := by
    have ci : ContinuousAt (fun X => (1 + skew X)⁻¹) K := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      refine ContinuousAt.smul (cd.continuousAt.inv₀ ?_) ?_
      · rw [hs]; exact hKd.ne_zero
      · exact (Continuous.matrix_adjugate (by fun_prop)).continuousAt
    have cm : ContinuousAt (fun X => (1 - skew X) * (1 + skew X)⁻¹ * M) K := by
      have h1 : ContinuousAt (fun X => 1 - skew X) K := by fun_prop
      exact (h1.mul ci).mul continuousAt_const
    exact ((Continuous.matrix_trace continuous_id).continuousAt.comp cm).norm
  have val : ‖(cayley (skew K) * M).trace‖ = ‖(U * M).trace‖ := by
    rw [hs, hKU, Matrix.smul_mul, trace_smul, norm_smul, hω, one_mul]
  have ev := (ca.eventually (lt_mem_nhds (a := q) (hq.trans_eq val.symm))).and
    (cd.continuousAt.eventually_ne (y := 0) (by rw [hs]; exact hKd.ne_zero))
  have dense : Dense {X : Matrix n n ℂ | ∀ i j, X i j ∈ F} := by
    have h1 : Dense (Set.univ.pi fun _ : n => Set.univ.pi fun _ : n => (F : Set ℂ)) :=
      dense_pi _ fun _ _ => dense_pi _ fun _ _ => hF
    refine h1.mono ?_
    intro X hX i j
    exact hX i trivial j trivial
  obtain ⟨X, hXF, hX, hXd⟩ :=
    ((mem_closure_iff_frequently.mp (dense K)).and_eventually ev).exists
  have hSF (i j : n) : skew X i j ∈ F := by
    simp only [skew, Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul]
    refine mul_mem (div_mem (one_mem F) ?_) (sub_mem (hXF i j) (star_mem _ (hXF j i)))
    exact ofNat_mem F 2
  have hSk : (skew X)ᴴ = -skew X := by
    simp only [skew, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    rw [← smul_neg, neg_sub]
    congr 1
    simp
  refine ⟨cayley (skew X), cayley_unitary hSk (isUnit_iff_ne_zero.mpr hXd), ?_, hX⟩
  refine mul_mem_entries F (fun i j => sub_mem (one_mem_entries F i j) (hSF i j)) ?_
  exact inv_mem_entries F (fun i j => add_mem (one_mem_entries F i j) (hSF i j))
    (isUnit_iff_ne_zero.mpr hXd)

end Descent
