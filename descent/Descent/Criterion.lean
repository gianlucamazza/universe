/-
Il criterio aritmetico in dimensione arbitraria, senza ipotesi sulla radice.

`optimum G` è `(tr √(C* C))²`, con `C` la trasposta della matrice incrociata `G`
del nucleo. È il massimo sulle unitarie complesse (`complex_maximum`) e
l'estremo superiore sulle porte di ℚ(i) (`rational_supremum`). Una porta su
ℚ(i) lo raggiunge se e solo se è somma di due quadrati razionali (`criterion`).
-/
import Universe.VisibilityMaximum
import Descent.Root
import Descent.TraceNorm
import Descent.Cayley
import Mathlib.Analysis.Matrix.Order

namespace Descent

open Matrix Universe.Ring Universe.RationalRecovery Universe.VisibilityMaximum
open scoped ComplexOrder MatrixOrder

/-! ℚ(i) in ℂ. -/

noncomputable def toC (z : Gauss) : ℂ := ⟨z.re, z.im⟩

theorem toC_injective : Function.Injective toC := by
  intro z w h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [toC] at h1 h2
  exact Gauss.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem toC_zero : toC 0 = 0 := by apply Complex.ext <;> simp [toC]
theorem toC_one : toC 1 = 1 := by apply Complex.ext <;> simp [toC]
theorem toC_add (z w : Gauss) : toC (z + w) = toC z + toC w := by
  apply Complex.ext <;> simp [toC]
theorem toC_mul (z w : Gauss) : toC (z * w) = toC z * toC w := by
  apply Complex.ext <;> simp [toC]
theorem toC_conj (z : Gauss) : toC z.conj = star (toC z) := by
  apply Complex.ext <;> simp [toC, Gauss.conj]
theorem toC_rat (q : ℚ) : toC ⟨q, 0⟩ = (q : ℂ) := by apply Complex.ext <;> simp [toC]

theorem toC_normSq (z : Gauss) :
    ((Universe.LocalRecovery.normSq z : ℚ) : ℝ) = ‖toC z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [toC, Universe.LocalRecovery.normSq]

/-- ℚ(i) come sottocampo di ℂ. -/
def gaussField : Subfield ℂ where
  carrier := Set.range toC
  zero_mem' := ⟨0, toC_zero⟩
  one_mem' := ⟨1, toC_one⟩
  add_mem' := by
    rintro _ _ ⟨z, rfl⟩ ⟨w, rfl⟩
    exact ⟨z + w, toC_add z w⟩
  mul_mem' := by
    rintro _ _ ⟨z, rfl⟩ ⟨w, rfl⟩
    exact ⟨z * w, toC_mul z w⟩
  neg_mem' := by
    rintro _ ⟨z, rfl⟩
    exact ⟨-z, by apply Complex.ext <;> simp [toC]⟩
  inv_mem' := by
    rintro _ ⟨z, rfl⟩
    refine ⟨⟨z.re / (z.re * z.re + z.im * z.im), -z.im / (z.re * z.re + z.im * z.im)⟩, ?_⟩
    apply Complex.ext <;> simp [toC, Complex.normSq_apply, Complex.inv_re, Complex.inv_im]

theorem mem_gauss {z : ℂ} : z ∈ gaussField ↔ ∃ g, toC g = z := Iff.rfl

theorem gauss_star (z : ℂ) (h : z ∈ gaussField) : star z ∈ gaussField := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g.conj, toC_conj g⟩

theorem gauss_dense : Dense (gaussField : Set ℂ) := by
  have h : DenseRange (fun p : ℚ × ℚ => Complex.equivRealProdCLM.symm ((p.1 : ℝ), (p.2 : ℝ))) :=
    (Complex.equivRealProdCLM.symm.surjective.denseRange).comp
      (Rat.denseRange_cast.prodMap Rat.denseRange_cast) Complex.equivRealProdCLM.symm.continuous
  refine Dense.mono ?_ h
  rintro _ ⟨p, rfl⟩
  exact ⟨⟨p.1, p.2⟩, by apply Complex.ext <;> rfl⟩

/-! Somme e matrici. -/

variable {n : ℕ}

theorem toC_total (f : Fin n → Gauss) :
    toC (Universe.Recoverability.total (List.finRange n) f) = ∑ i, toC (f i) := by
  rw [Fin.sum_univ_def]
  induction List.finRange n with
  | nil => exact toC_zero
  | cons i s ih =>
    change toC (f i + Universe.Recoverability.total s f) = _
    rw [toC_add, ih, List.map_cons, List.sum_cons]

noncomputable def gate (W : Universe.VisibilityBounds.Matrix n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => toC (W i j)

/-- Le colonne del nucleo come matrice complessa. -/
noncomputable def ofColumns (m : Columns n) : Matrix (Fin n) (Fin n) ℂ := fun i j => toC (m j i)

theorem toC_inner (x y : Col n) : toC (inner x y) = ∑ i, star (toC (x i)) * toC (y i) := by
  rw [Universe.Recoverability.inner_eq, toC_total]
  simp only [toC_mul, toC_conj]

theorem toC_act (W : Universe.VisibilityBounds.Matrix n) (y : Col n) (i : Fin n) :
    toC (Universe.VisibilityBounds.act W y i) = ∑ j, toC (W i j) * toC (y j) := by
  change toC (Universe.Recoverability.total (List.finRange n) fun j => W i j * y j) = _
  rw [toC_total]
  simp only [toC_mul]

theorem ofColumns_act (W : Universe.VisibilityBounds.Matrix n) (m : Columns n) :
    ofColumns (Universe.VisibilityBounds.act W ∘ m) = gate W * ofColumns m := by
  ext i j
  exact toC_act W (m j) i

theorem toC_trace (m : Columns n) : toC (Universe.VisibilityMaximum.trace m) =
    (ofColumns m).trace := toC_total _

theorem toC_pair (W G : Universe.VisibilityBounds.Matrix n) :
    toC (Universe.VisibilityBounds.pair W G) = (gate W * ofColumns G).trace := by
  rw [pair_trace, toC_trace, ofColumns_act]

theorem toC_reduced (m : Columns n) (i j : Fin n) :
    toC (reduced m i j) = ((ofColumns m)ᴴ * ofColumns m) j i := by
  rw [mul_apply]
  exact toC_inner _ _

theorem gate_unitary (W : Universe.VisibilityBounds.Matrix n) :
    Unitary (Universe.VisibilityBounds.act W) ↔ gate W ∈ unitaryGroup (Fin n) ℂ := by
  have entries (x y : Col n) (hW : star (gate W) * gate W = 1) :
      inner (Universe.VisibilityBounds.act W x) (Universe.VisibilityBounds.act W y) =
        inner x y := by
    apply toC_injective
    have h := ofColumns_act W (fun _ => x)
    have k := ofColumns_act W (fun _ => y)
    rcases n with _ | n
    · rfl
    have a (u v : Col (n + 1)) : toC (inner u v) =
        ((ofColumns fun _ => u)ᴴ * ofColumns fun _ => v) 0 0 := by
      rw [mul_apply]; exact toC_inner u v
    rw [a, a]
    change ((ofColumns (Universe.VisibilityBounds.act W ∘ fun _ => x))ᴴ *
      ofColumns (Universe.VisibilityBounds.act W ∘ fun _ => y)) 0 0 = _
    rw [h, k, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (gate W)ᴴ]
    rw [show (gate W)ᴴ * gate W = 1 from hW, Matrix.one_mul]
  rw [mem_unitaryGroup_iff']
  constructor
  · intro h
    ext i j
    have e := congrArg toC (h.1 (Universe.Recoverability.basis i) (Universe.Recoverability.basis j))
    have b (k l : Fin n) : Universe.VisibilityBounds.act W (Universe.Recoverability.basis l) k =
        W k l := by
      apply toC_injective
      rw [toC_act]
      simp [Universe.Recoverability.basis, apply_ite toC, toC_zero, toC_one]
    rw [toC_inner, Universe.Recoverability.basis_inner] at e
    simp only [b] at e
    rw [star_eq_conjTranspose, mul_apply, one_apply]
    refine e.trans ?_
    simp [Universe.Recoverability.basis, apply_ite toC, toC_zero, toC_one]
  · intro h
    refine ⟨fun x y => entries x y h, fun y => ?_⟩
    have h' : gate W * star (gate W) = 1 := mul_eq_one_comm.mp h
    let x : Col n := fun i => Universe.Recoverability.total (List.finRange n)
      fun k => (W k i).conj * y k
    have hx : (fun i => toC (x i)) = star (gate W) *ᵥ fun k => toC (y k) := by
      funext i
      simp only [x, toC_total, toC_mul, toC_conj]
      rfl
    refine ⟨x, funext fun i => toC_injective ?_⟩
    rw [toC_act]
    have : (gate W *ᵥ fun i => toC (x i)) i = toC (y i) := by
      rw [hx, mulVec_mulVec, h', one_mulVec]
    exact this

/-- Una matrice a entrate in ℚ(i) viene dal nucleo. -/
theorem exists_gate {U : Matrix (Fin n) (Fin n) ℂ} (h : ∀ i j, U i j ∈ gaussField) :
    ∃ W : Universe.VisibilityBounds.Matrix n, gate W = U := by
  choose W hW using h
  exact ⟨W, funext fun i => funext fun j => hW i j⟩

/-! L'ottimo. -/

/-- Radice positiva di `C* C`. -/
noncomputable def root (G : Universe.VisibilityBounds.Matrix n) : Matrix (Fin n) (Fin n) ℂ :=
  CFC.sqrt ((ofColumns G)ᴴ * ofColumns G)

noncomputable def optimum (G : Universe.VisibilityBounds.Matrix n) : ℝ := (root G).trace.re ^ 2

theorem root_pos (G : Universe.VisibilityBounds.Matrix n) : (root G).PosSemidef :=
  (CFC.sqrt_nonneg _).posSemidef

theorem root_sq (G : Universe.VisibilityBounds.Matrix n) :
    root G * root G = (ofColumns G)ᴴ * ofColumns G :=
  CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self _).nonneg

theorem root_trace (G : Universe.VisibilityBounds.Matrix n) :
    0 ≤ (root G).trace.re ∧ (root G).trace = ((root G).trace.re : ℂ) := by
  have h := Complex.nonneg_iff.mp (root_pos G).trace_nonneg
  exact ⟨h.1, Complex.ext (by simp) (by simpa using h.2.symm)⟩

/-- `optimum G` è il massimo sulle unitarie complesse. -/
theorem complex_maximum (G : Universe.VisibilityBounds.Matrix n) :
    IsGreatest {r : ℝ | ∃ U ∈ unitaryGroup (Fin n) ℂ, r = ‖(U * ofColumns G).trace‖ ^ 2}
      (optimum G) := by
  constructor
  · obtain ⟨U, hU, h⟩ := exists_unitary (root_pos G) (root_sq G)
    refine ⟨U, hU, ?_⟩
    rw [h, (root_trace G).2, Complex.norm_real, Real.norm_of_nonneg (root_trace G).1]
    simp [optimum]
  · rintro _ ⟨U, hU, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_trace_le (root_pos G) (root_sq G) hU) 2

theorem gain_le (G W : Universe.VisibilityBounds.Matrix n)
    (hW : Unitary (Universe.VisibilityBounds.act W)) :
    ((Universe.LocalRecovery.normSq (Universe.VisibilityBounds.pair W G) : ℚ) : ℝ) ≤
      optimum G := by
  rw [toC_normSq, toC_pair]
  exact (complex_maximum G).2 ⟨_, (gate_unitary W).mp hW, rfl⟩

/-- `optimum G` è l'estremo superiore sulle porte di ℚ(i). -/
theorem rational_supremum (G : Universe.VisibilityBounds.Matrix n) :
    IsLUB {r : ℝ | ∃ W, Unitary (Universe.VisibilityBounds.act W) ∧
      r = ((Universe.LocalRecovery.normSq (Universe.VisibilityBounds.pair W G) : ℚ) : ℝ)}
      (optimum G) := by
  constructor
  · rintro _ ⟨W, hW, rfl⟩
    exact gain_le G W hW
  · intro B hB
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨U, hU, h⟩ := (complex_maximum G).1
    have near (q : ℝ) (hq : q < ‖(U * ofColumns G).trace‖) :
        ∃ W, Unitary (Universe.VisibilityBounds.act W) ∧
          q < ‖toC (Universe.VisibilityBounds.pair W G)‖ := by
      obtain ⟨V, hV, hF, hVq⟩ := exists_near gaussField gauss_dense gauss_star (ofColumns G) hU hq
      obtain ⟨W, rfl⟩ := exists_gate hF
      exact ⟨W, (gate_unitary W).mpr hV, by rw [toC_pair]; exact hVq⟩
    have B0 : 0 ≤ B := by
      obtain ⟨W, hW, _⟩ := near (-1) (by linarith [norm_nonneg (U * ofColumns G).trace])
      refine le_trans ?_ (hB ⟨W, hW, rfl⟩)
      rw [toC_normSq]
      positivity
    obtain ⟨W, hW, hq⟩ := near (√B) (by
      rw [Real.sqrt_lt' ((sq_pos_iff.mp (h ▸ lt_of_le_of_lt B0 hlt)).lt_of_le' (norm_nonneg _))]
      exact h ▸ hlt)
    have := hB ⟨W, hW, rfl⟩
    rw [toC_normSq] at this
    exact absurd (Real.lt_sq_of_sqrt_lt hq) (not_lt.mpr this)

theorem rat_mem (q : ℚ) : (q : ℂ) ∈ gaussField := ⟨⟨q, 0⟩, toC_rat q⟩

/-- Se `optimum G` è un razionale `t`, la matrice `√t · √(C* C)` è a entrate in ℚ(i). -/
theorem scaled_root (G : Universe.VisibilityBounds.Matrix n) (t : ℚ) (ht : optimum G = (t : ℝ)) :
    ∃ B : Matrix (Fin n) (Fin n) ℂ, B.PosSemidef ∧
      B * B = (t : ℂ) • ((ofColumns G)ᴴ * ofColumns G) ∧ B.trace = (t : ℂ) ∧
      ∀ i j, B i j ∈ gaussField := by
  let T := (root G).trace.re
  have hTC : (T : ℂ) * T = (t : ℂ) := by
    rw [← pow_two]; exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) (show T ^ 2 = (t : ℝ) from ht)
  let B : Matrix (Fin n) (Fin n) ℂ := (T : ℂ) • root G
  have hB : B.PosSemidef := (root_pos G).smul (Complex.zero_le_real.mpr (root_trace G).1)
  have hBB : B * B = (t : ℂ) • ((ofColumns G)ᴴ * ofColumns G) := by
    simp only [B, Matrix.smul_mul, Matrix.mul_smul, smul_smul, root_sq, hTC]
  have trB : B.trace = (t : ℂ) := by
    rw [trace_smul, (root_trace G).2, smul_eq_mul]
    exact hTC
  refine ⟨B, hB, hBB, trB, root_mem gaussField hB (fun i j => ?_) (by rw [trB]; exact rat_mem t)⟩
  rw [hBB, Matrix.smul_apply, smul_eq_mul, ← toC_reduced]
  exact mul_mem (rat_mem t) ⟨_, rfl⟩

/-- **Criterio aritmetico.** In ogni dimensione, una porta su ℚ(i) raggiunge
`(tr √(C* C))²` se e solo se questo numero è somma di due quadrati razionali. -/
theorem criterion (G : Universe.VisibilityBounds.Matrix n) :
    (∃ W, Unitary (Universe.VisibilityBounds.act W) ∧
      ((Universe.LocalRecovery.normSq (Universe.VisibilityBounds.pair W G) : ℚ) : ℝ) =
        optimum G) ↔ ∃ x y : ℚ, optimum G = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
  constructor
  · rintro ⟨W, _, h⟩
    refine ⟨(Universe.VisibilityBounds.pair W G).re, (Universe.VisibilityBounds.pair W G).im, ?_⟩
    rw [← h]
    simp only [Universe.LocalRecovery.normSq]
    push_cast
    ring
  · rintro ⟨x, y, hxy⟩
    let t : ℚ := x * x + y * y
    have ht : optimum G = (t : ℝ) := by rw [hxy]; simp only [t]; push_cast; ring
    by_cases h0 : t = 0
    · refine ⟨fun i j => if i = j then 1 else 0, (gate_unitary _).mpr ?_, ?_⟩
      · have : gate (fun i j : Fin n => if i = j then (1 : Gauss) else 0) = 1 := by
          ext i j
          simp [gate, one_apply, apply_ite toC, toC_zero, toC_one]
        rw [this]
        exact one_mem _
      · refine le_antisymm (gain_le G _ ((gate_unitary _).mpr ?_)) ?_
        · have : gate (fun i j : Fin n => if i = j then (1 : Gauss) else 0) = 1 := by
            ext i j
            simp [gate, one_apply, apply_ite toC, toC_zero, toC_one]
          rw [this]
          exact one_mem _
        · rw [ht, h0, toC_normSq]
          simp
    · have tC : (t : ℂ) ≠ 0 := by exact_mod_cast h0
      obtain ⟨B, hB, hBB, trB, hBF⟩ := scaled_root G t ht
      let R : Matrix (Fin n) (Fin n) ℂ := (t : ℂ)⁻¹ • B
      have hRF (i j : Fin n) : R i j ∈ gaussField := mul_mem (inv_mem (rat_mem t)) (hBF i j)
      choose e he using hRF
      let r : Columns n := fun j i => e i j
      have hr : ofColumns r = R := funext fun i => funext fun j => he i j
      have t0 : (0 : ℝ) ≤ t := by rw [← ht]; exact sq_nonneg _
      have hR : R.PosSemidef := hB.smul (by
        rw [← Complex.ofReal_ratCast, ← Complex.ofReal_inv]
        exact Complex.zero_le_real.mpr (inv_nonneg.mpr t0))
      have hRR : (t : ℂ) • (Rᴴ * R) = (ofColumns G)ᴴ * ofColumns G := by
        rw [hR.isHermitian.eq]
        simp only [R, Matrix.smul_mul, Matrix.mul_smul, hBB, smul_smul]
        rw [show (t : ℂ) * ((t : ℂ)⁻¹ * ((t : ℂ)⁻¹ * t)) = 1 by field_simp, one_smul]
      have pos : Positive r := by
        intro w
        let z : Fin n → ℂ := fun i => toC (w i)
        have q : toC (sesq r w w) = star z ⬝ᵥ (R *ᵥ z) := by
          unfold sesq
          rw [toC_total, dotProduct_mulVec]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [toC_mul, toC_inner, ← hr]
          rfl
        have p := Complex.nonneg_iff.mp (hR.dotProduct_mulVec_nonneg z)
        rw [← q] at p
        simp only [toC] at p
        exact ⟨by exact_mod_cast p.2.symm, by exact_mod_cast p.1⟩
      have tr1 : Universe.VisibilityMaximum.trace r = 1 := by
        apply toC_injective
        rw [toC_trace, hr, toC_one, trace_smul, trB, smul_eq_mul, inv_mul_cancel₀ tC]
      have gram (i j : Fin n) : reduced G i j = (⟨t, 0⟩ : Gauss) * reduced r i j := by
        apply toC_injective
        rw [toC_mul, toC_rat, toC_reduced, toC_reduced, hr, ← hRR]
        rfl
      obtain ⟨W, hW, hg⟩ :=
        (Universe.VisibilityMaximum.criterion G r t h0 pos tr1 gram).mpr ⟨x, y, rfl⟩
      exact ⟨W, hW.1, by rw [hg, ht]⟩

/-- Un massimo fra le porte su ℚ(i), a qualunque valore, esiste se e solo se
`(tr √(C* C))²` è somma di due quadrati razionali. -/
theorem maximum_iff (G : Universe.VisibilityBounds.Matrix n) :
    (∃ W, Maximum W G) ↔ ∃ x y : ℚ, optimum G = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
  rw [← criterion]
  constructor
  · rintro ⟨W, hW, h⟩
    refine ⟨W, hW, le_antisymm (gain_le G W hW) ((rational_supremum G).2 ?_)⟩
    rintro _ ⟨V, hV, rfl⟩
    exact_mod_cast h V hV
  · rintro ⟨W, hW, h⟩
    refine ⟨W, hW, fun V hV => ?_⟩
    have := gain_le G V hV
    rw [← h] at this
    exact_mod_cast this

end Descent
