import Descent.Root

/- Descent by extremal spectral labels. The scalar argument never assumes
   that field automorphisms preserve the order or complex conjugation. -/
namespace Descent.Spectral
open Matrix Polynomial
variable {n : Type*} [Fintype n] [DecidableEq n]
variable (F : Subfield ℂ)
local notation "L" => algebraicClosure F ℂ

omit [DecidableEq n] in
lemma algebraic_nodes (u : n → ℂ) (p : F[X])
    (hp : p.map (algebraMap F ℂ) = ∏ i, (X - C (u i))) (i : n) :
    IsAlgebraic F (u i) := by
  classical
  have p0 : p ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hp
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _) hp.symm
  refine ⟨p, p0, ?_⟩
  rw [aeval_def, ← eval_map, hp, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

omit [DecidableEq n] in
lemma extremal (u v : n → L) (p : F[X])
    (hp : p.map (algebraMap F ℂ) = ∏ i, (X - C (u i : ℂ)))
    (score : L → L → ℝ)
    (total : ∀ σ : L ≃ₐ[F] L, ∑ i, score (σ (u i)) (σ (v i)) = ∑ i, score (u i) (v i))
    (best : ∀ (σ : L ≃ₐ[F] L) (i j : n), σ (u i) = u j →
      score (u j) (σ (v i)) ≤ score (u j) (v j) ∧
      (score (u j) (σ (v i)) = score (u j) (v j) → σ (v i) = v j)) :
    ∃ f : F[X], ∀ i, aeval (u i : ℂ) f = (v i : ℂ) := by
  classical
  have hpL : p.map (algebraMap F L) = ∏ i, (X - C (u i)) := by
    apply Polynomial.map_injective (algebraMap L ℂ) (algebraMap L ℂ).injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, hp, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_sub, map_X, map_C]
    rfl
  have perm (σ : L ≃ₐ[F] L) : (Finset.univ.val.map fun i => σ (u i)) =
      Finset.univ.val.map fun i => u i := by
    have h := congrArg (Polynomial.map (σ : L →+* L)) hpL
    have c : (σ : L →+* L).comp (algebraMap F L) = algebraMap F L :=
      RingHom.ext fun x => σ.commutes x
    rw [Polynomial.map_map, c, hpL, Polynomial.map_prod] at h
    have r := congrArg Polynomial.roots h
    simp only [Polynomial.map_sub, map_X, map_C] at r
    rw [roots_prod, roots_prod] at r
    exact r.symm

  have inj {i j : n} (h : u i = u j) : v i = v j := by
    have e := best (AlgEquiv.refl : L ≃ₐ[F] L) i j h
    have d := best (AlgEquiv.refl : L ≃ₐ[F] L) j i h.symm
    rw [h] at d
    exact e.2 (le_antisymm e.1 d.1)
  let s : Finset L := Finset.univ.image u
  let r : L → L := fun x => if h : ∃ i, u i = x then v h.choose else 0
  have hr (i : n) : r (u i) = v i := by
    have h : ∃ j, u j = u i := ⟨i, rfl⟩
    simp only [r, dite_eq_left h]
    exact inj h.choose_spec
  have stable (σ : L ≃ₐ[F] L) (i j : n) (h : σ (u i) = u j) : σ (v i) = v j := by
    have bound (k : n) (_ : k ∈ Finset.univ) :
        score (σ (u k)) (σ (v k)) ≤ score (σ (u k)) (r (σ (u k))) := by
      have m : σ (u k) ∈ Finset.univ.val.map u := by
        rw [← perm σ]
        exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val k)
      obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp m
      rw [← ha, hr]
      exact (best σ k a ha.symm).1
    have sums := congrArg (fun m => (m.map fun x : L => score x (r x)).sum) (perm σ)
    simp only [Multiset.map_map, Function.comp_def, hr] at sums
    have eq := (Finset.sum_eq_sum_iff_of_le bound).mp ((total σ).trans sums.symm) i (Finset.mem_univ i)
    rw [h, hr] at eq
    exact (best σ i j h).2 eq
  let f : L[X] := Lagrange.interpolate s id r
  have hf (i : n) : f.eval (u i) = v i := by
    have := Lagrange.eval_interpolate_at_node (s := s) (v := id) (i := u i) r
      (Set.injOn_id _) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact this.trans (hr i)
  have fixed (σ : L ≃ₐ[F] L) : f.map (σ : L →+* L) = f := by
    refine Lagrange.eq_interpolate_of_eval_eq r (Set.injOn_id _)
      (lt_of_le_of_lt (degree_map_le) (Lagrange.degree_interpolate_lt r (Set.injOn_id _))) ?_
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    have mem : u j ∈ Finset.univ.val.map fun i => σ (u i) := by
      rw [perm σ]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp mem
    have e := stable σ i j hi
    change (f.map (σ : L →+* L)).eval (u j) = r (u j)
    rw [hr, ← hi, eval_map]
    change eval₂ (σ : L →+* L) ((σ : L →+* L) (u i)) f = _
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
  have a := aeval_algebraMap_apply ℂ (u i) g

  change aeval (algebraMap L ℂ (u i)) g = _
  rw [a]
  exact e

/-- Transport an F-polynomial through an arbitrary complex diagonalization. -/
lemma evaluate (A U V : Matrix n n ℂ) (u v : n → ℂ) (ha : ∀ i j, A i j ∈ F)
    (uv : U * V = 1) (vu : V * U = 1) (spec : A = U * diagonal u * V)
    (f : F[X]) (hf : ∀ i, aeval (u i) f = v i) (i j : n) :
    (U * diagonal v * V) i j ∈ F := by
  let M : Matrix n n F := fun i j => ⟨_, ha i j⟩
  have key : U * diagonal v * V = (aeval M f).map (algebraMap F ℂ) := by
    let φ : Matrix n n F →ₐ[F] Matrix n n ℂ := (Algebra.ofId F ℂ).mapMatrix
    have h1 : (aeval M f).map (algebraMap F ℂ) = aeval A f :=
      (aeval_algHom_apply φ M f).symm
    let unit : (Matrix n n ℂ)ˣ := ⟨U, V, uv, vu⟩
    have h2 : aeval A f = U * aeval (diagonal u) f * V := by
      rw [spec]
      clear hf h1
      induction f using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
      | monomial k a =>
        rw [aeval_monomial, aeval_monomial]
        have := Units.conj_pow unit (diagonal u) k
        change (U * _ * V) ^ k = U * _ ^ k * V at this
        rw [this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          Algebra.commutes a U]
    rw [h1, h2]
    congr 2
    have h3 := aeval_algHom_apply (diagonalAlgHom F : (n → ℂ) →ₐ[F] Matrix n n ℂ)
      u f
    change aeval (diagonal u) f = _ at h3
    rw [h3]
    change diagonal v = diagonal (aeval u f)
    refine congrArg diagonal (funext fun i => ?_)
    have := aeval_algHom_apply (Pi.evalAlgHom F (fun _ : n => ℂ) i) u f
    exact congrArg (fun z : ℂ => z) ((hf i).symm.trans this)
  rw [key]
  exact (aeval M f i j).2

lemma polynomial (A U V : Matrix n n ℂ) (u : n → ℂ) (ha : ∀ i j, A i j ∈ F)
    (vu : V * U = 1) (spec : A = U * diagonal u * V) :
    ∃ p : F[X], p.map (algebraMap F ℂ) = ∏ i, (X - C (u i)) := by
  let M : Matrix n n F := fun i j => ⟨_, ha i j⟩
  have e : M.map (algebraMap F ℂ) = A := rfl
  exact ⟨M.charpoly, by
    rw [← charpoly_map, e, spec, charpoly_mul_comm, ← Matrix.mul_assoc,
      vu, Matrix.one_mul, charpoly_diagonal]⟩

omit [Fintype n] [DecidableEq n] in
lemma fixed_sum (s : Finset n) (x : n → L) (h : (↑(∑ i ∈ s, x i) : ℂ) ∈ F)
    (σ : L ≃ₐ[F] L) : ∑ i ∈ s, σ (x i) = ∑ i ∈ s, x i := by
  have e : ∑ i ∈ s, x i = algebraMap F L ⟨_, h⟩ := rfl
  rw [← map_sum, e, σ.commutes]

/-- A spectral projector is defined over F if the selected eigenvalue sum is.
The basis need not be unitary. A real separator lies strictly inside the gap. -/
theorem projector (A U V : Matrix n n ℂ) (b : n → ℝ) (s : Finset n) (c : ℝ)
    (ha : ∀ i j, A i j ∈ F) (uv : U * V = 1) (vu : V * U = 1)
    (spec : A = U * diagonal (fun i => (b i : ℂ)) * V)
    (gap : ∀ i, if i ∈ s then c < b i else b i < c)
    (hs : (∑ i ∈ s, (b i : ℂ)) ∈ F) (i j : n) :
    (U * diagonal (fun k => if k ∈ s then (1 : ℂ) else 0) * V) i j ∈ F := by
  obtain ⟨p,hp⟩ := polynomial F A U V _ ha vu spec
  let u : n → L := fun k => ⟨b k, mem_algebraicClosure_iff.mpr (algebraic_nodes F _ p hp k)⟩
  let v : n → L := fun k => if k ∈ s then 1 else 0
  let score : L → L → ℝ := fun x y => ((x : ℂ).re - c) * (y : ℂ).re
  have sum (σ : L ≃ₐ[F] L) :
      ∑ k, score (σ (u k)) (σ (v k)) = ∑ k, score (u k) (v k) := by
    have e := fixed_sum F s u (by push_cast; exact hs) σ
    have re := congrArg (fun z : L => (z : ℂ).re) e
    push_cast at re
    simp [score, v, apply_ite, Finset.sum_ite_mem, Finset.sum_sub_distrib]
    simpa only [Complex.re_sum] using re
  have best (σ : L ≃ₐ[F] L) (k m : n) (_ : σ (u k) = u m) :
      score (u m) (σ (v k)) ≤ score (u m) (v m) ∧
      (score (u m) (σ (v k)) = score (u m) (v m) → σ (v k) = v m) := by
    have h := gap m
    by_cases h1 : k ∈ s <;> by_cases h2 : m ∈ s <;>
      simp [v, score, u, h1, h2] at h ⊢ <;> grind
  obtain ⟨f,hf⟩ := extremal F u v p hp score sum best
  exact evaluate F A U V _ _ ha uv vu spec f (fun k => by by_cases h : k ∈ s <;> simpa [v,u,h] using hf k) i j

/-- The subspace admits an F-defined projection, not necessarily the spectral one.
For an idempotent P, PQ = Q and QP = P express equality of images. -/
def DefinedOver (P : Matrix n n ℂ) : Prop :=
  ∃ Q : Matrix n n ℂ, (∀ i j, Q i j ∈ F) ∧ P * Q = Q ∧ Q * P = P

omit [DecidableEq n] in
lemma trace_mem {A P : Matrix n n ℂ} (ha : ∀ i j, A i j ∈ F)
    (comm : A * P = P * A) (h : DefinedOver F P) : (A * P).trace ∈ F := by
  obtain ⟨Q,hq,pq,qp⟩ := h
  have t : (A * Q).trace = (A * P).trace := by
    calc
      _ = (A * (P * Q)).trace := by rw [pq]
      _ = (P * A * Q).trace := by rw [← Matrix.mul_assoc, comm]
      _ = _ := by rw [trace_mul_cycle, qp, trace_mul_comm]
  rw [← t, Matrix.trace]
  exact F.sum_mem fun i _ => F.sum_mem fun j _ => F.mul_mem (ha i j) (hq j i)

theorem top_iff (A U V : Matrix n n ℂ) (b : n → ℝ) (s : Finset n) (c : ℝ)
    (ha : ∀ i j, A i j ∈ F) (uv : U * V = 1) (vu : V * U = 1)
    (spec : A = U * diagonal (fun i => (b i : ℂ)) * V)
    (gap : ∀ i, if i ∈ s then c < b i else b i < c) :
    DefinedOver F (U * diagonal (fun i => if i ∈ s then (1 : ℂ) else 0) * V) ↔
      (∑ i ∈ s, (b i : ℂ)) ∈ F := by
  let d : n → ℂ := fun i => if i ∈ s then 1 else 0
  let P := U * diagonal d * V
  have prod (x y : n → ℂ) :
      U * diagonal x * V * (U * diagonal y * V) =
      U * diagonal (fun i => x i * y i) * V := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc V U, vu, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal x) (diagonal y), diagonal_mul_diagonal]
  constructor
  · intro h
    have comm : A * P = P * A := by
      unfold P
      rw [spec, prod, prod]
      congr 3
      funext i
      exact mul_comm _ _
    have ht := trace_mem F ha comm h
    unfold P at ht
    rw [spec, prod, trace_mul_cycle, vu, Matrix.one_mul, trace_diagonal] at ht
    simpa [d, mul_ite, Finset.sum_ite_mem] using ht
  · intro hs
    have eq : P * P = P := by
      unfold P
      rw [prod]
      congr 3
      funext i
      simp [d]
    exact ⟨P, projector F A U V b s c ha uv vu spec gap hs, eq, eq⟩

end Descent.Spectral
