import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/- The determinant line in two scalar extensions. No field automorphisms. -/
namespace Descent.Line
open Matrix
open scoped TensorProduct ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {R : Type*} [CommRing R] (l r : ℂ →+* R)

private lemma cancel {a : ℂ} (ha : a ≠ 0) {w : R} (h : l a * w = 0) : w = 0 :=
  (ha.isUnit.map l).mul_right_eq_zero.mp h

-- A product of matching entries admits a decomposition into sign choices.
-- Induct on the indices whose signs are not yet fixed.
private lemma signs (a b : n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (_hb : ∀ i, 0 ≤ b i) (tr : ∑ i, l (a i) = ∑ i, r (b i))
    (s : Finset n) (w : R)
    (sq : ∀ i, (l (a i) ^ 2 - r (b i) ^ 2) * w = 0)
    (fixed : ∀ i ∉ s, ∃ t : ℝ, (t = a i ∨ t = -a i) ∧ r (b i) * w = l t * w)
    (j : n) : r (b j) * w = l (a j) * w := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    choose t ht he using fun i => fixed i (Finset.notMem_empty i)
    have h : l ((↑(∑ i, a i - ∑ i, t i) : ℂ)) * w = 0 := by
      push_cast
      rw [map_sub, map_sum, map_sum, tr, sub_mul, Finset.sum_mul, Finset.sum_mul]
      simp_rw [he, sub_self]
    by_cases hw : w = 0
    · simp [hw]
    have eq : ∑ i, a i = ∑ i, t i := by
      by_contra hn
      exact hw (cancel l (by exact_mod_cast sub_ne_zero.mpr hn) h)
    have le (i : n) (_ : i ∈ Finset.univ) : t i ≤ a i := by
      rcases ht i with hi|hi <;> linarith [ha i]
    rw [he, (Finset.sum_eq_sum_iff_of_le le).mp eq.symm j (Finset.mem_univ _)]
  | @insert i s hi ih =>
    let x := l (a i)
    let y := r (b i)
    have step (z : R) (t : ℝ) (ht : t = a i ∨ t = -a i)
        (e : y * (z * w) = l t * (z * w)) :
        r (b j) * (z * w) = l (a j) * (z * w) := by
      apply ih
      · intro k
        rw [mul_left_comm, sq k, mul_zero]
      intro k hk
      by_cases hki : k = i
      · subst k
        exact ⟨t, ht, e⟩
      obtain ⟨v,hv,ev⟩ := fixed k (by simp [hk,hki])
      exact ⟨v,hv,by rw [mul_left_comm, ev, mul_left_comm]⟩
    have q : (x^2-y^2)*w = 0 := sq i
    by_cases h : a i = 0
    · have h0 : y*w = 0 := by
        by_cases h' : b i = 0
        · simp [y,h']
        apply cancel r (a := b i) (by exact_mod_cast h')
        have hx : x = 0 := by simp [x,h]
        change y * (y*w) = 0
        linear_combination -q + x*w*hx
      simpa using step 1 (a i) (.inl rfl) (by simp [h0,h])
    have u := step (x+y) (a i) (.inl rfl) (by change _ = x * _; linear_combination -q)
    have v := step (x-y) (-a i) (.inr rfl) (by
      rw [Complex.ofReal_neg, map_neg]
      change _ = -x * _
      linear_combination q)
    apply sub_eq_zero.mp
    apply cancel l (a := a i) (by exact_mod_cast h)
    apply cancel l (a := 2) (by norm_num)
    rw [map_ofNat]
    change 2 * (x * _) = 0
    linear_combination u + v

private lemma intertwine (b : n → ℝ) (hb : ∀ i, 0 ≤ b i)
    (tr : ∑ i, l (b i) = ∑ i, r (b i))
    (M : Matrix n n R) (unit : IsUnit M.det)
    (sq : ∀ i j, (l (b i)^2 - r (b j)^2)*M i j = 0) (i j : n) :
    l (b i)*M i j = M i j*r (b j) := by
  apply unit.mul_left_cancel
  rw [det_apply', Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_assoc, mul_assoc]
  congr 1
  let w := ∏ k, M (σ k) k
  have hw (k : n) : (l (b (σ k))^2 - r (b k)^2)*w = 0 := by
    unfold w
    rw [Finset.prod_eq_mul_prod_sdiff_singleton k _ (by simp), ← mul_assoc, sq, zero_mul]
  have e := signs l r (fun k => b (σ k)) b (fun k => hb _) hb
    ((Equiv.sum_comp σ (fun k => l (b k))).trans tr)
    Finset.univ w hw (by simp) j
  change w * _ = w * _
  by_cases h : b i = b (σ j)
  · rw [h]
    linear_combination -(M i j)*e
  have nz : (b i : ℂ)^2 - (b (σ j) : ℂ)^2 ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr (mt (pow_left_inj₀ (hb i) (hb (σ j)) two_ne_zero).mp h)
  have z : w * M i j = 0 := by
    apply cancel l nz
    rw [map_sub, map_pow, map_pow]
    linear_combination w * sq i j - M i j * hw j
  linear_combination (l (b i) - r (b j))*z

private lemma compare (B U V : Matrix n n ℂ) (b : n → ℝ) (hb : ∀ i, 0 ≤ b i)
    (uv : U * V = 1) (vu : V * U = 1)
    (diag : B = U * diagonal (fun i => (b i : ℂ)) * V)
    (same : (B*B).map l = (B*B).map r)
    (tr : ∑ i, l (b i) = ∑ i, r (b i)) : B.map l = B.map r := by
  let M := V.map l * U.map r
  let D (f : ℂ →+* R) := diagonal fun i => f (b i)
  have one (f : ℂ →+* R) : U.map f * V.map f = 1 := by
    rw [← Matrix.map_mul, uv, Matrix.map_one _ (map_zero f) (map_one f)]
  have eq (f : ℂ →+* R) : V.map f * U.map f = 1 := by
    rw [← Matrix.map_mul, vu, Matrix.map_one _ (map_zero f) (map_one f)]
  have unit : IsUnit M.det := by
    have q : M * (V.map r * U.map l) = 1 := by
      unfold M
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U.map r), one, Matrix.one_mul, eq]
    exact .of_mul_eq_one _ (by rw [← det_mul, q, det_one])
  have spec (f : ℂ →+* R) : B.map f = U.map f * D f * V.map f := by
    have hd : (diagonal fun i => (b i : ℂ)).map f = D f := by
      ext i j
      by_cases h : i = j <;> simp [h,D]
    rw [diag, Matrix.map_mul, Matrix.map_mul, hd]
  have mid : D l * (D l * M) = (M * D r) * D r := by
    have h := congrArg (fun Z => V.map l * Z * U.map r) same
    simp only [Matrix.map_mul, spec] at h
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (V.map l) (U.map l),
      ← Matrix.mul_assoc (V.map r) (U.map r), eq, Matrix.one_mul] at h
    simpa only [M, Matrix.mul_assoc, Matrix.mul_one] using h
  have sq (i j : n) : (l (b i)^2 - r (b j)^2)*M i j = 0 := by
    have h := congrFun (congrFun mid i) j
    simp only [D, diagonal_mul, mul_diagonal] at h
    linear_combination h
  have key : D l * M = M * D r := by
    ext i j
    rw [diagonal_mul, mul_diagonal]
    exact intertwine l r b hb tr M unit sq i j
  have h := congrArg (fun Z => U.map l * Z * V.map r) key
  rw [spec, spec]
  simp only [M, Matrix.mul_assoc, ← Matrix.mul_assoc (U.map l) (V.map l),
    one, Matrix.one_mul, Matrix.mul_one] at h
  simpa only [Matrix.mul_assoc] using h

/-- The two copies of a scalar coincide exactly on the base field. -/
private lemma descend (F : Subfield ℂ) (z : ℂ)
    (h : z ⊗ₜ[F] (1 : ℂ) = (1 : ℂ) ⊗ₜ[F] z) : z ∈ F := by
  by_contra hn
  have hz : z ∉ Submodule.span F ({(1 : ℂ)} : Set ℂ) := by
    intro he
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp he
    exact hn (by rw [Algebra.smul_def, mul_one]; exact a.property)
  obtain ⟨f,hf,ker⟩ := Submodule.exists_le_ker_of_notMem hz
  have h1 : f 1 = 0 := ker (Submodule.subset_span (by simp))
  have e := congrArg (TensorProduct.lift (f.smulRight (LinearMap.id : ℂ →ₗ[F] ℂ))) h
  simp [h1,Algebra.smul_def] at e
  exact hf e

/-- Descent via the determinant line, including zero and repeated eigenvalues. -/
theorem root_mem (F : Subfield ℂ) {B : Matrix n n ℂ} (hB : B.PosSemidef)
    (sq : ∀ i j, (B * B) i j ∈ F) (tr : B.trace ∈ F) (i j : n) : B i j ∈ F := by
  let L : ℂ →ₐ[F] ℂ ⊗[F] ℂ := Algebra.TensorProduct.includeLeft
  let P : ℂ →ₐ[F] ℂ ⊗[F] ℂ := Algebra.TensorProduct.includeRight
  have agree (x : ℂ) (hx : x ∈ F) : L x = P x :=
    (L.commutes (⟨x,hx⟩ : F)).trans (P.commutes (⟨x,hx⟩ : F)).symm
  let b := hB.isHermitian.eigenvalues
  let U := (hB.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  have spec : B = U * diagonal (fun k => (b k : ℂ)) * star U := by
    have := hB.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have et := agree _ tr
  rw [hB.isHermitian.trace_eq_sum_eigenvalues] at et
  simp only [map_sum] at et
  have key := compare L.toRingHom P.toRingHom B U (star U) b hB.eigenvalues_nonneg
    (Unitary.coe_mul_star_self _) (Unitary.coe_star_mul_self _) spec
    (Matrix.ext fun u v => agree _ (sq u v)) et
  exact descend F _ (congrFun (congrFun key i) j)
end Descent.Line
