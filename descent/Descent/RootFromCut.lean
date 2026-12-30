import Descent.Spectral

namespace Descent.Spectral
open Matrix
open scoped ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]
variable (F : Subfield ℂ)

omit [Fintype n] [DecidableEq n] in
private lemma half (X : Matrix n n ℂ) : (2 : ℂ)⁻¹ • (X + X) = X := by
  rw [← two_smul ℂ X, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

-- The positive spectral projection of the doubled operator has B/2
-- in its lower left corner. No adjoint over the base field is needed.
private lemma doubled (U V : Matrix n n ℂ) (b : n → ℝ)
    (pos : ∀ i, 0 < b i) (uv : U * V = 1) (vu : V * U = 1)
    (sq : ∀ i j, (U * diagonal (fun k => (b k : ℂ)^2) * V) i j ∈ F)
    (tr : (∑ i, (b i : ℂ)) ∈ F) (i j : n) :
    (U * diagonal (fun k => (b k : ℂ)) * V) i j ∈ F := by
  let D := diagonal fun k => (b k : ℂ)
  let E := diagonal fun k => (b k : ℂ)⁻¹
  have nz (k : n) : (b k : ℂ) ≠ 0 := by exact_mod_cast (pos k).ne'
  have de : D * E = 1 := by simp [D,E,diagonal_mul_diagonal,nz]
  have ed : E * D = 1 := by simp [D,E,diagonal_mul_diagonal,nz]
  let M := U * D
  let N := E * V
  have mn : M * N = 1 := by
    unfold M N
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, de, Matrix.one_mul, uv]
  have nm : N * M = 1 := by
    unfold M N
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, vu, Matrix.one_mul, ed]
  let X := fromBlocks U U M (-M)
  let Y := (2 : ℂ)⁻¹ • fromBlocks V N V (-N)
  have xy : X * Y = 1 := by
    unfold X Y
    rw [Matrix.mul_smul, fromBlocks_multiply, fromBlocks_smul]
    simp [uv,mn,-smul_add,half]
  have yx : Y * X = 1 := by
    unfold X Y
    rw [Matrix.smul_mul, fromBlocks_multiply, fromBlocks_smul]
    simp [vu,nm,-smul_add,half]
  let A := fromBlocks (0 : Matrix n n ℂ) (1 : Matrix n n ℂ)
    (U * diagonal (fun k => (b k : ℂ)^2) * V) (0 : Matrix n n ℂ)
  have ha (a d : n ⊕ n) : A a d ∈ F := by
    cases a <;> cases d <;> simp [A,Matrix.one_apply,sq,apply_ite]
  let w : n ⊕ n → ℝ := Sum.elim b (fun k => -b k)
  have diag : diagonal (fun k => (w k : ℂ)) = fromBlocks D 0 0 (-D) := by
    rw [show -D = diagonal (fun k => -(b k : ℂ)) from diagonal_neg _, fromBlocks_diagonal]
    congr 1
    funext k
    cases k <;> simp [w]
  have spec : A = X * diagonal (fun k => (w k : ℂ)) * Y := by
    have low : (U * diagonal (fun k => (b k : ℂ)^2) * V) * U = M * D := by
      rw [Matrix.mul_assoc, vu, Matrix.mul_one]
      simp [M,D, Matrix.mul_assoc, diagonal_mul_diagonal,pow_two]
    have ax : A * X = X * diagonal (fun k => (w k : ℂ)) := by
      rw [diag]
      simp [A,X,fromBlocks_multiply,low]
      rfl
    rw [← ax, Matrix.mul_assoc, xy, Matrix.mul_one]
  let s := Finset.univ.filter fun k : n ⊕ n => Sum.isLeft k
  have gap (k : n ⊕ n) : if k ∈ s then 0 < w k else w k < 0 := by
    cases k <;> simp [s,w,pos]
  have hs : (∑ k ∈ s, (w k : ℂ)) ∈ F := by
    simpa [s,Finset.sum_filter,Fintype.sum_sum_type,w] using tr
  have p := projector F A X Y w s 0 ha xy yx spec gap hs (.inr i) (.inl j)
  have select : diagonal (fun k => if k ∈ s then (1 : ℂ) else 0) =
      fromBlocks (1 : Matrix n n ℂ) 0 0 (0 : Matrix n n ℂ) := by
    ext a d
    cases a <;> cases d <;> simp [s,diagonal_apply,Matrix.one_apply]
  rw [select] at p
  unfold X Y at p
  rw [Matrix.mul_smul, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_smul, fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul] at p
  simp only [Matrix.mul_one,Matrix.mul_zero,add_zero,Matrix.zero_mul] at p
  have h := F.mul_mem (F.add_mem F.one_mem F.one_mem) p
  rw [one_add_one_eq_two, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul] at h
  exact h

/-- Regularize only the zero eigenspace. The added projector is itself
obtained by applying spectral descent to the top cluster of -B². -/
theorem root_from_cut {B : Matrix n n ℂ} (hB : B.PosSemidef)
    (sq : ∀ i j, (B * B) i j ∈ F) (tr : B.trace ∈ F) (i j : n) : B i j ∈ F := by
  let b := hB.isHermitian.eigenvalues
  have hb (k : n) : 0 ≤ b k := hB.eigenvalues_nonneg k
  let U := (hB.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  have vu : star U * U = 1 := Unitary.coe_star_mul_self hB.isHermitian.eigenvectorUnitary
  have uv : U * star U = 1 := Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
  have spec : B = U * diagonal (fun k => (b k : ℂ)) * star U := by
    have := hB.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have square : B * B = U * diagonal (fun k => (b k : ℂ)^2) * star U := by
    rw [spec]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (star U) U, vu, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal, pow_two]
  let s := Finset.univ.filter fun k => b k = 0
  let z (k : n) : ℂ := if k ∈ s then 1 else 0
  let P := U * diagonal z * star U
  have hp (a d : n) : P a d ∈ F := by
    have sep : ∃ c : ℝ, ∀ k, if k ∈ s then c < -(b k)^2 else -(b k)^2 < c := by
      by_cases h : sᶜ.Nonempty
      · obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image sᶜ (fun m => (b m)^2) h
        have nz : 0 < (b k)^2 := sq_pos_of_ne_zero (by simpa [s] using hk)
        refine ⟨-(b k)^2/2, fun m => ?_⟩
        split
        · next hm =>
            have e : b m = 0 := by simpa [s] using hm
            rw [e]
            linarith
        · next hm => linarith [hmin m (Finset.mem_compl.mpr hm)]
      · refine ⟨-1, fun m => ?_⟩
        have hm : m ∈ s := by
          by_contra hn
          exact h ⟨m, Finset.mem_compl.mpr hn⟩
        have e : b m = 0 := by simpa [s] using hm
        simp [hm,e]
    obtain ⟨c,gap⟩ := sep
    apply projector F (-(B * B)) U (star U) (fun m => -(b m)^2) s c
      (fun x y => F.neg_mem (sq x y)) uv vu _ gap _ a d
    · rw [square, ← Matrix.neg_mul, ← Matrix.mul_neg, diagonal_neg]
      simp
    · have e : ∑ k ∈ s, ((-(b k)^2 : ℝ) : ℂ) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have h : b k = 0 := by simpa [s] using hk
        simp [h]
      rw [e]
      exact F.zero_mem
  let w (k : n) : ℝ := if b k = 0 then 1 else b k
  have pos (k : n) : 0 < w k := by
    unfold w
    split <;> grind
  have add (k : n) : (w k : ℂ) = (b k : ℂ) + z k := by
    by_cases h : b k = 0 <;> simp [w,z,s,h]
  have add2 (k : n) : (w k : ℂ)^2 = (b k : ℂ)^2 + z k := by
    by_cases h : b k = 0 <;> simp [w,z,s,h]
  have sq' (a d : n) : (U * diagonal (fun k => (w k : ℂ)^2) * star U) a d ∈ F := by
    simp_rw [add2]
    rw [← diagonal_add, Matrix.mul_add, Matrix.add_mul, ← square]
    exact F.add_mem (sq a d) (hp a d)
  have tr' : (∑ k, (w k : ℂ)) ∈ F := by
    simp_rw [add, Finset.sum_add_distrib]
    rw [spec, trace_mul_cycle, vu, Matrix.one_mul, trace_diagonal] at tr
    exact F.add_mem tr (F.sum_mem fun k _ => by unfold z; split <;> simp)
  have m := doubled F U (star U) w pos uv vu sq' tr' i j
  simp_rw [add] at m
  rw [← diagonal_add, Matrix.mul_add, Matrix.add_mul, ← spec, Matrix.add_apply] at m
  have h := F.sub_mem m (hp i j)
  simpa only [P, add_sub_cancel_right] using h

end Descent.Spectral
