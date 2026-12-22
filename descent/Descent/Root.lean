/-
Discesa di Galois per radici positive.

Se `B` è semidefinita positiva su ℂ, e `B²` e `tr B` stanno in un sottocampo `F`,
allora `B` sta in `F`. Un automorfismo su `F` permuta i quadrati degli autovalori,
quindi cambia al più il segno delle radici; la traccia fissa vieta ogni cambio.
La radice è allora `f(B²)` con `f` interpolante di Lagrange fissato dal gruppo.
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

namespace Descent

open Matrix Polynomial
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Numeri con somma uguale alla somma dei moduli sono i loro moduli. -/
theorem eq_norm_of_sum {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (h : ∑ i ∈ s, z i = ((∑ i ∈ s, ‖z i‖ : ℝ) : ℂ)) : ∀ i ∈ s, z i = (‖z i‖ : ℂ) := by
  have hr : ∑ i ∈ s, (z i).re = ∑ i ∈ s, ‖z i‖ := by
    have := congrArg Complex.re h
    simpa using this
  have e := (Finset.sum_eq_sum_iff_of_le fun i _ => Complex.re_le_norm (z i)).mp hr
  intro i hi
  have hz := e i hi
  have him : (z i).im = 0 := by
    have := Complex.sq_norm (z i)
    rw [Complex.normSq_apply, ← hz] at this
    nlinarith
  apply Complex.ext
  · simpa using hz
  · simpa using him

section Scalars

omit [DecidableEq n] in
theorem roots_prod {R : Type*} [CommRing R] [IsDomain R] (g : n → R) :
    (∏ i, (X - C (g i))).roots = Finset.univ.val.map g := by
  rw [← roots_multiset_prod_X_sub_C (Finset.univ.val.map g), Multiset.map_map]
  rfl

variable (F : Subfield ℂ)

local notation "L" => algebraicClosure F ℂ

instance : IsGalois F L where
  to_isSeparable := inferInstance
  to_normal := IsAlgClosure.normal F L

omit [DecidableEq n] in
/-- Radici non negative di quadrati permutati: con somma fissa sono permutate anch'esse. -/
theorem root_fixed (b : n → ℝ) (hb : ∀ i, 0 ≤ b i) (β : n → L) (hβ : ∀ i, (β i : ℂ) = b i)
    (σ : L ≃ₐ[F] L)
    (perm : (Finset.univ.val.map fun i => σ (β i ^ 2)) = Finset.univ.val.map fun i => β i ^ 2)
    (tr : σ (∑ i, β i) = ∑ i, β i) (i : n) :
    ((σ (β i) : L) : ℂ) = ‖((σ (β i) : L) : ℂ)‖ := by
  refine eq_norm_of_sum Finset.univ (fun i => ((σ (β i) : L) : ℂ)) ?_ i (Finset.mem_univ i)
  have key : ∑ i, ‖((σ (β i) : L) : ℂ)‖ = ∑ i, b i := by
    have h := congrArg (fun s => (s.map fun x : L => √‖(x : ℂ)‖).sum) perm
    simp only [Multiset.map_map, Function.comp_def] at h
    have h1 (i : n) : √‖((σ (β i ^ 2) : L) : ℂ)‖ = ‖((σ (β i) : L) : ℂ)‖ := by
      rw [map_pow]; push_cast; rw [norm_pow, Real.sqrt_sq (norm_nonneg _)]
    have h2 (i : n) : √‖((β i ^ 2 : L) : ℂ)‖ = b i := by
      push_cast
      rw [norm_pow, Real.sqrt_sq (norm_nonneg _), hβ, Complex.norm_real, Real.norm_of_nonneg (hb i)]
    simp only [h1, h2] at h
    exact h
  rw [key]
  have := congrArg (fun x : L => (x : ℂ)) tr
  simp only [map_sum] at this
  push_cast at this
  rw [this]
  push_cast
  exact Finset.sum_congr rfl fun i _ => hβ i

omit [DecidableEq n] in
/-- Un polinomio su `F` che manda ogni `b i ^ 2` in `b i`. -/
theorem exists_interpolant (b : n → ℝ) (hb : ∀ i, 0 ≤ b i) (p : F[X])
    (hp : p.map (algebraMap F ℂ) = ∏ i, (X - C ((b i : ℂ) ^ 2)))
    (tr : ((∑ i, b i : ℝ) : ℂ) ∈ F) :
    ∃ f : F[X], ∀ i, aeval ((b i : ℂ) ^ 2) f = (b i : ℂ) := by
  classical
  have p0 : p ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hp
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _) hp.symm
  have alg (i : n) : IsAlgebraic F (b i : ℂ) := by
    refine IsAlgebraic.of_pow (n := 2) two_pos ⟨p, p0, ?_⟩
    rw [aeval_def, ← eval_map, hp, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  let β : n → L := fun i => ⟨b i, mem_algebraicClosure_iff.mpr (alg i)⟩
  have hβ (i : n) : (β i : ℂ) = b i := rfl
  have hpL : p.map (algebraMap F L) = ∏ i, (X - C (β i ^ 2)) := by
    apply Polynomial.map_injective (algebraMap L ℂ) (algebraMap L ℂ).injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, hp, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_sub, map_X, map_C]
    rfl
  have perm (σ : L ≃ₐ[F] L) : (Finset.univ.val.map fun i => σ (β i ^ 2)) =
      Finset.univ.val.map fun i => β i ^ 2 := by
    have h := congrArg (Polynomial.map (σ : L →+* L)) hpL
    have c : (σ : L →+* L).comp (algebraMap F L) = algebraMap F L :=
      RingHom.ext fun x => σ.commutes x
    rw [Polynomial.map_map, c, hpL, Polynomial.map_prod] at h
    have r := congrArg Polynomial.roots h
    simp only [Polynomial.map_sub, map_X, map_C] at r
    rw [roots_prod, roots_prod] at r
    exact r.symm
  have tr' (σ : L ≃ₐ[F] L) : σ (∑ i, β i) = ∑ i, β i := by
    have e : ∑ i, β i = algebraMap F L ⟨_, tr⟩ := by
      apply Subtype.ext
      change ((∑ i, β i : L) : ℂ) = ((∑ i, b i : ℝ) : ℂ)
      push_cast
      rfl
    rw [e, σ.commutes]
  let s : Finset L := Finset.univ.image fun i => β i ^ 2
  let r : L → L := fun x => if h : ∃ i, β i ^ 2 = x then β h.choose else 0
  have inj {i j : n} (h : β i ^ 2 = β j ^ 2) : β i = β j := by
    have := congrArg (fun x : L => (x : ℂ)) h
    push_cast at this
    rw [hβ, hβ] at this
    have : b i ^ 2 = b j ^ 2 := by exact_mod_cast this
    apply Subtype.ext
    rw [hβ, hβ, (pow_left_inj₀ (hb i) (hb j) two_ne_zero).mp this]
  have hr (i : n) : r (β i ^ 2) = β i := by
    have h : ∃ j, β j ^ 2 = β i ^ 2 := ⟨i, rfl⟩
    simp only [r, dite_eq_left h]
    exact inj h.choose_spec
  let f : L[X] := Lagrange.interpolate s id r
  have hf (i : n) : f.eval (β i ^ 2) = β i := by
    have := Lagrange.eval_interpolate_at_node (s := s) (v := id) (i := β i ^ 2) r
      (Set.injOn_id _) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact this.trans (hr i)
  have fixed (σ : L ≃ₐ[F] L) : f.map (σ : L →+* L) = f := by
    refine Lagrange.eq_interpolate_of_eval_eq r (Set.injOn_id _)
      (lt_of_le_of_lt (degree_map_le) (Lagrange.degree_interpolate_lt r (Set.injOn_id _))) ?_
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    have mem : β j ^ 2 ∈ Finset.univ.val.map fun i => σ (β i ^ 2) := by
      rw [perm σ]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp mem
    have e : σ (β i) = β j := by
      apply Subtype.ext
      rw [root_fixed F b hb β hβ σ (perm σ) (tr' σ) i, hβ]
      have q := congrArg (fun x : L => ‖(x : ℂ)‖) hi
      simp only [map_pow] at q
      push_cast at q
      rw [norm_pow, norm_pow, hβ, Complex.norm_real, Real.norm_of_nonneg (hb j)] at q
      rw [(pow_left_inj₀ (norm_nonneg _) (hb j) two_ne_zero).mp q]
    change (f.map (σ : L →+* L)).eval (β j ^ 2) = r (β j ^ 2)
    rw [hr, ← hi, eval_map]
    change eval₂ (σ : L →+* L) ((σ : L →+* L) (β i ^ 2)) f = _
    rw [eval₂_at_apply, hf]
    exact e
  have lift : f ∈ Polynomial.lifts (algebraMap F L) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    have := congrArg (fun q => coeff q k) (fixed σ)
    simpa using this
  obtain ⟨g, hg⟩ := (mem_lifts _).mp lift
  refine ⟨g, fun i => ?_⟩
  have e := congrArg (fun x : L => (x : ℂ)) (hf i)
  rw [← hg, eval_map_algebraMap] at e
  have a := aeval_algebraMap_apply ℂ (β i ^ 2) g
  rw [show algebraMap L ℂ (β i ^ 2) = (b i : ℂ) ^ 2 by simp [β]] at a
  rw [a]
  exact e

end Scalars

/-- **Discesa.** Una matrice semidefinita positiva con quadrato e traccia in `F` è in `F`. -/
theorem root_mem (F : Subfield ℂ) {B : Matrix n n ℂ} (hB : B.PosSemidef)
    (sq : ∀ i j, (B * B) i j ∈ F) (tr : B.trace ∈ F) (i j : n) : B i j ∈ F := by
  let b := hB.isHermitian.eigenvalues
  have hb (i : n) : 0 ≤ b i := hB.eigenvalues_nonneg i
  let U := (hB.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  let D : Matrix n n ℂ := diagonal fun i => (b i : ℂ)
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hB.isHermitian.eigenvectorUnitary
  have hU' : U * star U = 1 := Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
  have spec : B = U * D * star U := by
    have := hB.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  let A : Matrix n n F := fun i j => ⟨_, sq i j⟩
  have hA : A.map (algebraMap F ℂ) = B * B := rfl
  have sqd : B * B = U * diagonal (fun i => (b i : ℂ) ^ 2) * star U := by
    conv_lhs => rw [spec]
    calc U * D * star U * (U * D * star U) = U * (D * (star U * U) * D) * star U := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one, diagonal_mul_diagonal]; simp only [pow_two]
  have hp : A.charpoly.map (algebraMap F ℂ) = ∏ i, (X - C ((b i : ℂ) ^ 2)) := by
    rw [← charpoly_map, hA, sqd, charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      charpoly_diagonal]
  obtain ⟨f, hf⟩ := exists_interpolant F b hb A.charpoly hp (by
    have := hB.isHermitian.trace_eq_sum_eigenvalues
    push_cast
    rw [this] at tr
    exact tr)
  have key : B = (aeval A f).map (algebraMap F ℂ) := by
    let φ : Matrix n n F →ₐ[F] Matrix n n ℂ := (Algebra.ofId F ℂ).mapMatrix
    have h1 : (aeval A f).map (algebraMap F ℂ) = aeval (B * B) f :=
      (aeval_algHom_apply φ A f).symm
    let u : (Matrix n n ℂ)ˣ := ⟨U, star U, hU', hU⟩
    have h2 : aeval (B * B) f = U * aeval (diagonal fun i => (b i : ℂ) ^ 2) f * star U := by
      rw [sqd]
      clear hf h1
      induction f using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
      | monomial k a =>
        rw [aeval_monomial, aeval_monomial]
        have := Units.conj_pow u (diagonal fun i => (b i : ℂ) ^ 2) k
        change (U * _ * star U) ^ k = U * _ ^ k * star U at this
        rw [this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          Algebra.commutes a U]
    rw [h1, h2, spec]
    congr 2
    have h3 := aeval_algHom_apply (diagonalAlgHom F : (n → ℂ) →ₐ[F] Matrix n n ℂ)
      (fun i => (b i : ℂ) ^ 2) f
    change aeval (diagonal fun i => (b i : ℂ) ^ 2) f = _ at h3
    rw [h3]
    change D = diagonal (aeval (fun i => (b i : ℂ) ^ 2) f)
    refine congrArg diagonal (funext fun i => ?_)
    have := aeval_algHom_apply (Pi.evalAlgHom F (fun _ : n => ℂ) i) (fun i => (b i : ℂ) ^ 2) f
    exact congrArg (fun z : ℂ => z) ((hf i).symm.trans this)
  rw [key]
  exact (aeval A f i j).2

end Descent
