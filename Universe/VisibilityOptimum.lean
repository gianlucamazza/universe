/-
Ottimo della visibilità con due parole accessibili.
Dalla matrice incrociata `G` su `ℚ(i)` si leggono `F`, la somma dei moduli
quadri, e `D`, il modulo quadro del determinante. Ogni porta unitaria
soddisfa `V² ≤ F + 2√D`, scritto senza radici. Il limite è raggiunto
esattamente quando `D = δ²` con `δ` razionale e `F + 2δ` è somma di due
quadrati razionali. In quel caso la porta è esplicita.
`pair W G` è `Tr(W Gᵀ)`: `F` e `D` non cambiano con la trasposta.
-/
import Universe.VisibilityCut
import Universe.AccessCeiling

namespace Universe.VisibilityOptimum

open Universe.Ring Universe.LocalRecovery Universe.RationalRecovery Universe.VisibilityBounds

def frobenius (G : Matrix 2) : Rat :=
  normSq (G 0 0) + normSq (G 0 1) + normSq (G 1 0) + normSq (G 1 1)

def det (G : Matrix 2) : Gauss := G 0 0 * G 1 1 - G 0 1 * G 1 0

def detNorm (G : Matrix 2) : Rat := normSq (det G)

def visibilitySq (W G : Matrix 2) : Rat := normSq (pair W G)

private theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  have := normSq_nonneg ⟨x, 0⟩
  simp [normSq] at this
  grind

private theorem ip (x y : Col 2) :
    inner x y = (x 0).conj * y 0 + ((x 1).conj * y 1 + 0) := rfl

private theorem act_apply (W : Matrix 2) (x : Col 2) (i : Fin 2) :
    act W x i = W i 0 * x 0 + (W i 1 * x 1 + 0) := rfl

private theorem pair_apply (W G : Matrix 2) :
    pair W G = W 0 0 * G 0 0 + (W 0 1 * G 0 1 + 0) +
      (W 1 0 * G 1 0 + (W 1 1 * G 1 1 + 0) + 0) := rfl

/-! ### Il limite superiore -/

/-- Il nucleo senza radici: `(p − q)² ≤ U + V − 2c` quando `p² ≤ U`,
`V ≤ q²` e `c² ≤ UV`. -/
private theorem core (p q U V c : Rat) (h0 : 0 ≤ q) (h1 : q ≤ p) (h2 : p * p ≤ U)
    (h3 : V ≤ q * q) (h4 : 0 ≤ V) (h5 : c * c ≤ U * V) :
    (p - q) * (p - q) ≤ U + V - 2 * c := by
  have hpq : 0 ≤ q * (p - q) := Rat.mul_nonneg h0 (by grind)
  have hp : 0 ≤ p := by grind
  by_cases hc : c ≤ 0
  · grind
  · let α := U - p * p
    let β := q * q - V
    let T := U + V - (p - q) * (p - q)
    have hα : 0 ≤ α := by unfold α; grind
    have hβ : 0 ≤ β := by unfold β; grind
    have hT : 0 ≤ T := by unfold T; grind
    have e : T * T - 4 * (U * V) =
        (α + β) * (α + β) + 4 * (α * (q * (p - q))) + 4 * (β * (p * (p - q))) := by
      unfold T α β
      grind
    have s1 := sq_nonneg (α + β)
    have s2 := Rat.mul_nonneg hα hpq
    have s3 := Rat.mul_nonneg hβ (Rat.mul_nonneg hp (show 0 ≤ p - q by grind))
    have big : 4 * (c * c) ≤ T * T := by grind
    apply Classical.byContradiction
    intro hn
    have lt : T < 2 * c := by unfold T; grind
    have := Rat.mul_pos (show 0 < 2 * c - T by grind) (show 0 < 2 * c + T by grind)
    grind

/-- Una matrice qualsiasi: `|n₁₁ + n₂₂|²` contro `F` e `|det|²`. -/
private theorem trace_bound (a b c d : Gauss) :
    let v := normSq (a + d)
    let F := normSq a + normSq b + normSq c + normSq d
    v ≤ F ∨ (v - F) * (v - F) ≤ 4 * normSq (a * d - b * c) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d1, d2⟩ := d
  simp only [normSq, Gauss.re_add, Gauss.im_add, Gauss.re_sub, Gauss.im_sub,
    Gauss.re_mul, Gauss.im_mul]
  let p := a1 * d1 + a2 * d2
  let q := (b1 * b1 + b2 * b2 + (c1 * c1 + c2 * c2)) / 2
  let U := (a1 * a1 + a2 * a2) * (d1 * d1 + d2 * d2)
  let V := (b1 * b1 + b2 * b2) * (c1 * c1 + c2 * c2)
  let x := a1 * d1 - a2 * d2
  let y := a1 * d2 + a2 * d1
  let z := b1 * c1 - b2 * c2
  let w := b1 * c2 + b2 * c1
  let cc := x * z + y * w
  by_cases hq : p < q
  · left
    unfold p q at hq
    grind
  · right
    have hB := Rat.add_nonneg (sq_nonneg b1) (sq_nonneg b2)
    have hC := Rat.add_nonneg (sq_nonneg c1) (sq_nonneg c2)
    have h0 : 0 ≤ q := by unfold q; grind
    have h2 : p * p ≤ U := by
      have := sq_nonneg (a1 * d2 - a2 * d1)
      unfold p U
      grind
    have h3 : V ≤ q * q := by
      have := sq_nonneg ((b1 * b1 + b2 * b2 - (c1 * c1 + c2 * c2)) / 2)
      unfold V q
      grind
    have h4 : 0 ≤ V := Rat.mul_nonneg hB hC
    have h5 : cc * cc ≤ U * V := by
      have := sq_nonneg (x * w - y * z)
      unfold cc U V
      unfold x y z w at *
      grind
    have k := core p q U V cc h0 (by grind) h2 h3 h4 h5
    unfold p q U V cc x y z w at k
    grind

structure Columns (W : Matrix 2) : Prop where
  first : normSq (W 0 0) + normSq (W 1 0) = 1
  second : normSq (W 0 1) + normSq (W 1 1) = 1
  cross : (W 0 0).conj * W 0 1 + (W 1 0).conj * W 1 1 = 0

/-- Identità di Lagrange: colonne ortonormali danno `|det W|² = 1`. -/
private theorem det_unit (W : Matrix 2) (h : Columns W) : normSq (det W) = 1 := by
  have e : normSq (det W) = (normSq (W 0 0) + normSq (W 1 0)) *
      (normSq (W 0 1) + normSq (W 1 1)) -
      normSq ((W 0 0).conj * W 0 1 + (W 1 0).conj * W 1 1) := by
    unfold det
    generalize W 0 0 = a, W 0 1 = b, W 1 0 = c, W 1 1 = d
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨c1, c2⟩ := c
    obtain ⟨d1, d2⟩ := d
    simp only [normSq, Gauss.conj, Gauss.re_add, Gauss.im_add, Gauss.re_sub, Gauss.im_sub,
      Gauss.re_mul, Gauss.im_mul]
    grind
  rw [e, h.first, h.second, h.cross]
  decide +kernel

private def basis (j : Fin 2) : Col 2 := fun i => if i = j then 1 else 0

private theorem act_basis (W : Matrix 2) (i j : Fin 2) : act W (basis j) i = W i j := by
  rw [act_apply]
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;> simp [basis, Gauss.mul_zero, Gauss.mul_one,
    Gauss.add_zero, Gauss.zero_add]

theorem columns_of_unitary (W : Matrix 2) (h : Unitary (act W)) : Columns W := by
  have e (j k : Fin 2) : (W 0 j).conj * W 0 k + ((W 1 j).conj * W 1 k + 0) =
      inner (basis j) (basis k) := by
    rw [← h.1, ip, act_basis, act_basis, act_basis, act_basis]
  have e00 := e 0 0
  have e11 := e 1 1
  have e01 := e 0 1
  rw [show inner (basis 0) (basis 0) = 1 by decide +kernel] at e00
  rw [show inner (basis 1) (basis 1) = 1 by decide +kernel] at e11
  rw [show inner (basis 0) (basis 1) = 0 by decide +kernel, Gauss.add_zero] at e01
  refine ⟨?_, ?_, e01⟩
  · have := congrArg Gauss.re e00
    simp [Gauss.conj, normSq] at this ⊢
    grind
  · have := congrArg Gauss.re e11
    simp [Gauss.conj, normSq] at this ⊢
    grind

theorem unitary_of_columns (W : Matrix 2) (h : Columns W) : Unitary (act W) := by
  have hd := det_unit W h
  obtain ⟨h1, h2, h3⟩ := h
  unfold det at hd
  constructor
  · intro x y
    rw [ip, ip, act_apply, act_apply, act_apply, act_apply]
    have e : (W 0 0 * x 0 + (W 0 1 * x 1 + 0)).conj * (W 0 0 * y 0 + (W 0 1 * y 1 + 0)) +
        ((W 1 0 * x 0 + (W 1 1 * x 1 + 0)).conj * (W 1 0 * y 0 + (W 1 1 * y 1 + 0)) + 0) =
        (⟨normSq (W 0 0) + normSq (W 1 0), 0⟩ : Gauss) * ((x 0).conj * y 0) +
        ((W 0 0).conj * W 0 1 + (W 1 0).conj * W 1 1) * ((x 0).conj * y 1) +
        ((W 0 0).conj * W 0 1 + (W 1 0).conj * W 1 1).conj * ((x 1).conj * y 0) +
        (⟨normSq (W 0 1) + normSq (W 1 1), 0⟩ : Gauss) * ((x 1).conj * y 1) := by
      generalize W 0 0 = a, W 0 1 = b, W 1 0 = c, W 1 1 = d
      generalize x 0 = x0, x 1 = x1, y 0 = y0, y 1 = y1
      ext <;> simp [Gauss.conj, normSq] <;> grind
    rw [e, h1, h2, h3]
    ext <;> simp [Gauss.conj] <;> grind
  · intro y
    let k := (W 0 0 * W 1 1 - W 0 1 * W 1 0).conj
    let x : Col 2 := fun i =>
      if i.val = 0 then k * (W 1 1 * y 0 - W 0 1 * y 1) else k * (W 0 0 * y 1 - W 1 0 * y 0)
    refine ⟨x, ?_⟩
    have e (z : Gauss) : (W 0 0 * W 1 1 - W 0 1 * W 1 0) * (k * z) = z := by
      unfold k
      generalize W 0 0 * W 1 1 - W 0 1 * W 1 0 = t at hd ⊢
      unfold normSq at hd
      ext <;> simp [Gauss.conj] <;> grind
    funext j
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · rw [act_apply]
      refine Eq.trans ?_ (e (y 0))
      change W 0 0 * (k * (W 1 1 * y 0 - W 0 1 * y 1)) +
        (W 0 1 * (k * (W 0 0 * y 1 - W 1 0 * y 0)) + 0) = _
      generalize W 0 0 = a, W 0 1 = b, W 1 0 = c, W 1 1 = d, k = k, y 0 = y0, y 1 = y1
      ext <;> simp <;> grind
    · rw [act_apply]
      refine Eq.trans ?_ (e (y 1))
      change W 1 0 * (k * (W 1 1 * y 0 - W 0 1 * y 1)) +
        (W 1 1 * (k * (W 0 0 * y 1 - W 1 0 * y 0)) + 0) = _
      generalize W 0 0 = a, W 0 1 = b, W 1 0 = c, W 1 1 = d, k = k, y 0 = y0, y 1 = y1
      ext <;> simp <;> grind

theorem unitary_iff (W : Matrix 2) : Unitary (act W) ↔ Columns W :=
  ⟨columns_of_unitary W, unitary_of_columns W⟩

/-- Teorema A. Nessuna porta supera `F + 2√D`, scritto senza radici. -/
theorem upper (W G : Matrix 2) (h : Unitary (act W)) :
    visibilitySq W G ≤ frobenius G ∨
    (visibilitySq W G - frobenius G) * (visibilitySq W G - frobenius G) ≤
      4 * detNorm G := by
  have hc := columns_of_unitary W h
  have hd := det_unit W hc
  have keep (x y : Gauss) : normSq (W 0 0 * x + W 0 1 * y) + normSq (W 1 0 * x + W 1 1 * y) =
      normSq x + normSq y := by
    let s : Col 2 := fun i => if i.val = 0 then x else y
    have := congrArg Gauss.re (h.1 s s)
    rw [ip, ip, act_apply, act_apply] at this
    change ((W 0 0 * x + (W 0 1 * y + 0)).conj * (W 0 0 * x + (W 0 1 * y + 0)) +
      ((W 1 0 * x + (W 1 1 * y + 0)).conj * (W 1 0 * x + (W 1 1 * y + 0)) + 0)).re =
      (x.conj * x + (y.conj * y + 0)).re at this
    simp [Gauss.conj, normSq] at this ⊢
    grind
  have t := trace_bound (W 0 0 * G 0 0 + W 0 1 * G 0 1) (W 0 0 * G 1 0 + W 0 1 * G 1 1)
    (W 1 0 * G 0 0 + W 1 1 * G 0 1) (W 1 0 * G 1 0 + W 1 1 * G 1 1)
  have e1 : W 0 0 * G 0 0 + W 0 1 * G 0 1 + (W 1 0 * G 1 0 + W 1 1 * G 1 1) = pair W G := by
    rw [pair_apply]
    simp only [Gauss.add_zero]
  have e2 : (W 0 0 * G 0 0 + W 0 1 * G 0 1) * (W 1 0 * G 1 0 + W 1 1 * G 1 1) -
      (W 0 0 * G 1 0 + W 0 1 * G 1 1) * (W 1 0 * G 0 0 + W 1 1 * G 0 1) = det W * det G := by
    unfold det
    generalize W 0 0 = a, W 0 1 = b, W 1 0 = c, W 1 1 = d
    generalize G 0 0 = g1, G 0 1 = g2, G 1 0 = g3, G 1 1 = g4
    ext <;> simp <;> grind
  have k1 := keep (G 0 0) (G 0 1)
  have k2 := keep (G 1 0) (G 1 1)
  have eF : normSq (W 0 0 * G 0 0 + W 0 1 * G 0 1) + normSq (W 0 0 * G 1 0 + W 0 1 * G 1 1) +
      normSq (W 1 0 * G 0 0 + W 1 1 * G 0 1) + normSq (W 1 0 * G 1 0 + W 1 1 * G 1 1) =
      frobenius G := by
    unfold frobenius
    grind
  simp only [e1, e2, normSq_mul, hd, eF, Rat.one_mul] at t
  exact t

/-! ### La porta ottima -/

/-- Matrice dei cofattori: `cofactor G i j = (−1)^(i+j) G (1−i) (1−j)`. -/
def cofactor (G : Matrix 2) : Matrix 2 := fun i j =>
  if i = j then G (1 - i) (1 - j) else -G (1 - i) (1 - j)

/-- La porta `(conj G + ω · cof G) / conj c`. Con `M = Gᵀ` è
`(M† + ω · adj M) / conj c`. -/
def gate (G : Matrix 2) (ω c : Gauss) : Matrix 2 := fun i j =>
  inv c.conj * ((G i j).conj + ω * cofactor G i j)

private theorem col_norm (g1 g2 g3 g4 ω : Gauss) (hω : normSq ω = 1) :
    normSq (g1.conj + ω * g4) + normSq (g3.conj + ω * -g2) =
      normSq g1 + normSq g2 + normSq g3 + normSq g4 + 2 * (ω * (g1 * g4 - g2 * g3)).re := by
  have e : normSq (g1.conj + ω * g4) + normSq (g3.conj + ω * -g2) =
      normSq g1 + normSq g3 + normSq ω * (normSq g2 + normSq g4) +
        2 * (ω * (g1 * g4 - g2 * g3)).re := by
    simp only [normSq, Gauss.conj, Gauss.re_add, Gauss.im_add, Gauss.re_sub, Gauss.im_sub,
      Gauss.re_mul, Gauss.im_mul, Gauss.re_neg, Gauss.im_neg]
    grind
  rw [e, hω]
  grind

private theorem col_cross (g1 g2 g3 g4 ω : Gauss) (hω : normSq ω = 1) :
    (g1.conj + ω * g4).conj * (g2.conj + ω * -g3) +
      (g3.conj + ω * -g2).conj * (g4.conj + ω * g1) = 0 := by
  have e : (g1.conj + ω * g4).conj * (g2.conj + ω * -g3) +
      (g3.conj + ω * -g2).conj * (g4.conj + ω * g1) =
      (⟨1 - normSq ω, 0⟩ : Gauss) * (g1 * g2.conj + g3 * g4.conj) := by
    ext <;> simp [normSq, Gauss.conj] <;> grind
  rw [e, hω]
  ext <;> simp <;> grind

private theorem trace_value (g1 g2 g3 g4 ω : Gauss) :
    (g1.conj + ω * g4) * g1 + (g2.conj + ω * -g3) * g2 +
      ((g3.conj + ω * -g2) * g3 + (g4.conj + ω * g1) * g4) =
      (⟨normSq g1 + normSq g2 + normSq g3 + normSq g4, 0⟩ : Gauss) +
        2 * (ω * (g1 * g4 - g2 * g3)) := by
  ext <;> simp [normSq, Gauss.conj] <;> grind

private theorem inv_mul {d : Gauss} (hd : d ≠ 0) : inv d * d = 1 := by
  have hn : normSq d ≠ 0 := fun h => hd (normSq_eq_zero h)
  have he := Rat.mul_inv_cancel _ hn
  unfold normSq at he
  ext <;> simp [inv, normSq, Rat.div_def] <;> grind

private theorem conj_ne {c : Gauss} (h : c ≠ 0) : c.conj ≠ 0 := by
  intro e
  apply h
  have := congrArg Gauss.re e
  have := congrArg Gauss.im e
  ext <;> simp [Gauss.conj] at * <;> grind

/-- Teorema B. Se `ω` ha modulo uno, `ω · det G = δ` è razionale e
`|c|² = F + 2δ` con `c ≠ 0`, la porta è unitaria e il guadagno è `c`. -/
theorem attain (G : Matrix 2) (ω c : Gauss) (δ : Rat) (hω : normSq ω = 1)
    (hδ : ω * det G = ⟨δ, 0⟩) (hc : normSq c = frobenius G + 2 * δ) (h0 : c ≠ 0) :
    Unitary (act (gate G ω c)) ∧ pair (gate G ω c) G = c := by
  let k := inv c.conj
  have hk : k * c.conj = 1 := inv_mul (conj_ne h0)
  have hn : normSq k * (frobenius G + 2 * δ) = 1 := by
    have := congrArg normSq hk
    rw [normSq_mul, show normSq c.conj = normSq c by simp [normSq, Gauss.conj]; grind,
      hc] at this
    exact this.trans (by decide +kernel)
  have hr : (ω * (G 0 0 * G 1 1 - G 0 1 * G 1 0)).re = δ := congrArg Gauss.re hδ
  have e00 : gate G ω c 0 0 = k * ((G 0 0).conj + ω * G 1 1) := rfl
  have e01 : gate G ω c 0 1 = k * ((G 0 1).conj + ω * -G 1 0) := rfl
  have e10 : gate G ω c 1 0 = k * ((G 1 0).conj + ω * -G 0 1) := rfl
  have e11 : gate G ω c 1 1 = k * ((G 1 1).conj + ω * G 0 0) := rfl
  have c1 := col_norm (G 0 0) (G 0 1) (G 1 0) (G 1 1) ω hω
  have c2 := col_norm (G 1 1) (G 1 0) (G 0 1) (G 0 0) ω hω
  have c3 := col_cross (G 0 0) (G 0 1) (G 1 0) (G 1 1) ω hω
  have tv := trace_value (G 0 0) (G 0 1) (G 1 0) (G 1 1) ω
  have hr2 : (ω * (G 1 1 * G 0 0 - G 1 0 * G 0 1)).re = δ := by
    rw [← hr]
    simp only [Gauss.re_mul, Gauss.im_mul, Gauss.re_sub, Gauss.im_sub]
    grind
  rw [hr] at c1
  rw [hr2] at c2
  refine ⟨unitary_of_columns _ ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [e00, e10, normSq_mul, normSq_mul, ← Rat.mul_add, c1, ← hn]
    unfold frobenius
    grind
  · rw [e01, e11, normSq_mul, normSq_mul, ← Rat.mul_add, Rat.add_comm, c2, ← hn]
    unfold frobenius
    grind
  · rw [e00, e01, e10, e11]
    have e (x y z w : Gauss) : (k * x).conj * (k * y) + (k * z).conj * (k * w) =
        (k.conj * k) * (x.conj * y + z.conj * w) := by
      ext <;> simp [Gauss.conj] <;> grind
    rw [e, c3, Gauss.mul_zero]
  · rw [pair_apply, e00, e01, e10, e11]
    have e (x y z w : Gauss) : k * x * G 0 0 + (k * y * G 0 1 + 0) +
        (k * z * G 1 0 + (k * w * G 1 1 + 0) + 0) =
        k * (x * G 0 0 + y * G 0 1 + (z * G 1 0 + w * G 1 1)) := by
      ext <;> simp <;> grind
    change _ = _ at hδ
    unfold det at hδ
    rw [e, tv, hδ]
    have f : (⟨normSq (G 0 0) + normSq (G 0 1) + normSq (G 1 0) + normSq (G 1 1), 0⟩ : Gauss) +
        2 * ⟨δ, 0⟩ = c.conj * c := by
      change normSq c = normSq (G 0 0) + normSq (G 0 1) + normSq (G 1 0) + normSq (G 1 1) +
        2 * δ at hc
      unfold normSq at hc
      ext <;> simp [normSq, Gauss.conj] <;> grind
    rw [f, ← Gauss.mul_assoc, hk, Gauss.one_mul]

def identity : Matrix 2 := fun i j => if i = j then 1 else 0

private theorem identity_unitary : Unitary (act identity) :=
  unitary_of_columns _ ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem frobenius_nonneg (G : Matrix 2) : 0 ≤ frobenius G :=
  Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (normSq_nonneg _) (normSq_nonneg _))
    (normSq_nonneg _)) (normSq_nonneg _)

theorem rank_one_upper (G : Matrix 2) (hd : det G = 0) (W : Matrix 2)
    (h : Unitary (act W)) : visibilitySq W G ≤ frobenius G := by
  have hD : detNorm G = 0 := by unfold detNorm; rw [hd, normSq_zero]
  rcases upper W G h with k | k
  · exact k
  · rw [hD] at k
    have s := sq_nonneg (visibilitySq W G - frobenius G)
    have z : (visibilitySq W G - frobenius G) * (visibilitySq W G - frobenius G) = 0 := by
      grind
    rcases Rat.mul_eq_zero.mp z with e | e <;> grind

/-- Teorema B con `ω = δ / det G`: la porta ottima quando `det G ≠ 0`. -/
theorem optimal (G : Matrix 2) (δ : Rat) (c : Gauss) (hd : det G ≠ 0) (hp : 0 ≤ δ)
    (hδ : δ * δ = detNorm G) (hc : normSq c = frobenius G + 2 * δ) :
    let W := gate G (⟨δ, 0⟩ * inv (det G)) c
    Unitary (act W) ∧ pair W G = c := by
  have hF := frobenius_nonneg G
  have hD : detNorm G ≠ 0 := fun h => hd (normSq_eq_zero h)
  have hδ0 : δ ≠ 0 := by
    intro h
    rw [h] at hδ
    grind
  have hi : inv (det G) * det G = 1 := inv_mul hd
  let ω := (⟨δ, 0⟩ : Gauss) * inv (det G)
  have hω : normSq ω = 1 := by
    have e : normSq ω * detNorm G = 1 * detNorm G := by
      have n := congrArg normSq hi
      rw [normSq_mul] at n
      unfold ω detNorm
      rw [normSq_mul, Rat.mul_assoc, n, show normSq (⟨δ, 0⟩ : Gauss) = δ * δ by
        change δ * δ + 0 * 0 = δ * δ; grind, hδ]
      unfold detNorm
      rw [show normSq (1 : Gauss) = 1 by decide +kernel, Rat.mul_one, Rat.one_mul]
    have inv := Rat.mul_inv_cancel _ hD
    calc
      normSq ω = normSq ω * (detNorm G * (detNorm G)⁻¹) := by rw [inv, Rat.mul_one]
      _ = 1 * detNorm G * (detNorm G)⁻¹ := by rw [← Rat.mul_assoc, e]
      _ = 1 := by rw [Rat.mul_assoc, inv, Rat.mul_one]
  have hω2 : ω * det G = ⟨δ, 0⟩ := by
    unfold ω
    rw [Gauss.mul_assoc, hi, Gauss.mul_one]
  have h0 : c ≠ 0 := by
    intro h
    rw [h, normSq_zero] at hc
    grind
  exact attain G ω c δ hω hω2 hc h0

/-- Sotto la condizione aritmetica una porta razionale vale `F + 2δ`. -/
theorem realize (G : Matrix 2) (δ : Rat) (c : Gauss) (hp : 0 ≤ δ)
    (hδ : δ * δ = detNorm G) (hc : normSq c = frobenius G + 2 * δ) :
    ∃ W, Unitary (act W) ∧ visibilitySq W G = frobenius G + 2 * δ := by
  have hF := frobenius_nonneg G
  by_cases hd : det G = 0
  · have hz : δ = 0 := by
      unfold detNorm at hδ
      rw [hd, normSq_zero] at hδ
      rcases Rat.mul_eq_zero.mp hδ with h | h <;> exact h
    by_cases h0 : c = 0
    · refine ⟨identity, identity_unitary, ?_⟩
      have hF0 : frobenius G = 0 := by
        rw [h0, normSq_zero] at hc
        grind
      have hv : 0 ≤ visibilitySq identity G := normSq_nonneg _
      have := rank_one_upper G hd identity identity_unitary
      grind
    · have a := attain G 1 c 0 (by decide +kernel)
        (by rw [Gauss.one_mul, hd]; rfl) (by grind) h0
      exact ⟨_, a.1, by unfold visibilitySq; rw [a.2, hc]⟩
  · have a := optimal G δ c hd hp hδ hc
    exact ⟨_, a.1, by unfold visibilitySq; rw [a.2, hc]⟩

/-- Teorema C. Il limite `F + 2√D` è raggiunto da una porta razionale
esattamente quando `D` è un quadrato razionale `δ²` e `F + 2δ` è somma di
due quadrati razionali. -/
theorem criterion (G : Matrix 2) :
    (∃ W, Unitary (act W) ∧ frobenius G ≤ visibilitySq W G ∧
      (visibilitySq W G - frobenius G) * (visibilitySq W G - frobenius G) = 4 * detNorm G) ↔
    ∃ δ : Rat, 0 ≤ δ ∧ δ * δ = detNorm G ∧ ∃ c : Gauss, normSq c = frobenius G + 2 * δ := by
  constructor
  · rintro ⟨W, _, hF, hD⟩
    refine ⟨(visibilitySq W G - frobenius G) / 2, by grind, by grind, pair W G, ?_⟩
    unfold visibilitySq at *
    grind
  · rintro ⟨δ, hp, hδ, c, hc⟩
    obtain ⟨W, hW, hv⟩ := realize G δ c hp hδ hc
    exact ⟨W, hW, by grind, by rw [hv, ← hδ]; grind⟩

/-- Sotto la stessa condizione `F + 2δ` è il massimo, non solo un limite. -/
theorem maximum (G : Matrix 2) (δ : Rat) (c : Gauss) (hp : 0 ≤ δ)
    (hδ : δ * δ = detNorm G) (hc : normSq c = frobenius G + 2 * δ) :
    (∃ W, Unitary (act W) ∧ visibilitySq W G = frobenius G + 2 * δ) ∧
    ∀ U, Unitary (act U) → visibilitySq U G ≤ frobenius G + 2 * δ := by
  refine ⟨realize G δ c hp hδ hc, ?_⟩
  intro U hU
  rcases upper U G hU with h | h
  · grind
  · apply Classical.byContradiction
    intro hn
    have := Rat.mul_pos (show 0 < visibilitySq U G - frobenius G - 2 * δ by grind)
      (show 0 < visibilitySq U G - frobenius G + 2 * δ by grind)
    grind

/-! ### Rango uno -/

/-- Con determinante nullo il limite è `F`, raggiunto esattamente quando
`F` è somma di due quadrati razionali. -/
theorem rank_one (G : Matrix 2) (hd : det G = 0) :
    (∃ W, Unitary (act W) ∧ visibilitySq W G = frobenius G) ↔
    ∃ c : Gauss, normSq c = frobenius G := by
  have hD : detNorm G = 0 := by unfold detNorm; rw [hd, normSq_zero]
  constructor
  · rintro ⟨W, _, hv⟩
    exact ⟨pair W G, hv⟩
  · rintro ⟨c, hc⟩
    obtain ⟨W, hW, hv⟩ := realize G 0 c Rat.le_refl (by rw [hD]; decide +kernel) (by grind)
    exact ⟨W, hW, by grind⟩

/-! ### Rami -/

/-- La visibilità di due rami con due parole accessibili è quella della
loro matrice incrociata. -/
theorem branches_visibility {m : Nat} (u v : Fin m → Col 2) (W : Matrix 2) :
    visibilitySq W (cross (branches u v)) = normSq (signal u (act W ∘ v)) := by
  unfold visibilitySq
  rw [state_signal]

/-- Il criterio sui rami: `F`, `D` sono quelli della matrice incrociata. -/
theorem branches_criterion {m : Nat} (u v : Fin m → Col 2) :
    let G := cross (branches u v)
    (∃ W, Unitary (act W) ∧ frobenius G ≤ normSq (signal u (act W ∘ v)) ∧
      (normSq (signal u (act W ∘ v)) - frobenius G) *
        (normSq (signal u (act W ∘ v)) - frobenius G) = 4 * detNorm G) ↔
    ∃ δ : Rat, 0 ≤ δ ∧ δ * δ = detNorm G ∧ ∃ c : Gauss, normSq c = frobenius G + 2 * δ := by
  intro G
  rw [← criterion]
  simp only [G, branches_visibility]

theorem branches_upper {m : Nat} (u v : Fin m → Col 2) (W : Matrix 2)
    (h : Unitary (act W)) :
    let G := cross (branches u v)
    let q := normSq (signal u (act W ∘ v))
    q ≤ frobenius G ∨ (q - frobenius G) * (q - frobenius G) ≤ 4 * detNorm G := by
  intro G q
  have := upper W G h
  rw [branches_visibility] at this
  exact this

/-! ### Tre esempi -/

private theorem even_root (a : Int) (h : (a*a) % 2 = 0) : a = 2*(a/2) := by
  rw [Int.mul_emod] at h
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha with e|e <;> rw [e] at h <;> omega

private theorem descent (a b : Int) (hb : 0 < b) (h : a*a = 2*b*b) : False := by
  have ha := even_root a (by rw [h, Int.mul_assoc]; omega)
  have he : b*b = 2*((a/2)*(a/2)) := by rw [ha] at h; grind
  have h2 := even_root b (by rw [he]; omega)
  exact descent (a/2) (b/2) (by omega) (by rw [h2] at he; grind)
termination_by b.toNat
decreasing_by omega

private theorem irrational (r : Rat) : r*r ≠ 2 := by
  intro h
  have hp := Int.natCast_pos.mpr r.den_pos
  have hn : (↑(r.den : Int) : Rat) ≠ 0 := by
    intro e
    have := Rat.intCast_inj.mp (show (↑(r.den : Int) : Rat) = ↑(0:Int) from e)
    omega
  have e := r.num_divInt_den
  rw [Rat.divInt_eq_div] at e
  have hh : r * (↑(r.den : Int) : Rat) = ↑r.num := by
    exact (congrArg (fun x : Rat => x * (↑(r.den : Int) : Rat)) e.symm).trans
      (Rat.div_mul_cancel hn)
  apply descent r.num r.den hp
  apply Rat.intCast_inj.mp
  simp only [Rat.intCast_mul, Rat.intCast_ofNat, ← hh]
  grind

/-- La matrice incrociata di `Universe.VisibilityCut`: diagonale, con
entrate `(1 − i)/6` e `2/3`. -/
def cutMatrix : Matrix 2 := cross (branches VisibilityCut.u VisibilityCut.v)

theorem cut_invariants : frobenius cutMatrix = 1/2 ∧ detNorm cutMatrix = 2/81 := by
  decide +kernel

/-- `D = 2/81` non è un quadrato razionale: il limite `1/2 + 2√2/9` non è
raggiunto, come già dice `Universe.VisibilityCut.strict`. -/
theorem cut_not_attained (W : Matrix 2) (h : Unitary (act W)) :
    ¬(1/2 ≤ VisibilityCut.visibilitySq W ∧
      (VisibilityCut.visibilitySq W - 1/2) * (VisibilityCut.visibilitySq W - 1/2) = 8/81) := by
  rintro ⟨h1, h2⟩
  have e : VisibilityCut.visibilitySq W = visibilitySq W cutMatrix :=
    (branches_visibility _ _ W).symm
  obtain ⟨δ, _, hδ, _⟩ := (criterion cutMatrix).mp ⟨W, h, by
    rw [cut_invariants.1, ← e]; exact h1, by
    rw [cut_invariants.1, cut_invariants.2, ← e, h2]; decide +kernel⟩
  rw [cut_invariants.2] at hδ
  exact irrational (9 * δ) (by grind)

/-- La matrice incrociata di `Universe.VisibilityBounds.Example`:
diagonale, con entrate `12/25` e `12i/25`. -/
def exampleMatrix : Matrix 2 :=
  cross (branches VisibilityBounds.Example.u VisibilityBounds.Example.v)

theorem example_invariants :
    frobenius exampleMatrix = 288/625 ∧ detNorm exampleMatrix = (144/625) * (144/625) ∧
    normSq ⟨24/25, 0⟩ = frobenius exampleMatrix + 2 * (144/625) := by
  decide +kernel

/-- La porta del Teorema B con `ω = −i` e `c = 24/25` è `diag(1, −i)`,
e `F + 2δ = 576/625` è il massimo di `Universe.VisibilityBounds.Example.optimum`. -/
theorem example_attained :
    gate exampleMatrix (-Gauss.i) ⟨24/25, 0⟩ = VisibilityBounds.Example.gate ∧
    frobenius exampleMatrix + 2 * (144/625) = 576/625 ∧
    ∀ U, Unitary (act U) →
      normSq (signal VisibilityBounds.Example.u (act U ∘ VisibilityBounds.Example.v)) ≤
        576/625 := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · funext i j
    exact (show ∀ a b, gate exampleMatrix (-Gauss.i) ⟨24/25, 0⟩ a b =
      VisibilityBounds.Example.gate a b by decide +kernel) i j
  · intro U hU
    have m := (maximum exampleMatrix (144/625) ⟨24/25, 0⟩ (by decide +kernel)
      example_invariants.2.1.symm example_invariants.2.2).2 U hU
    rw [show frobenius exampleMatrix + 2 * (144/625) = 576/625 by decide +kernel] at m
    exact (branches_visibility _ _ U) ▸ m

/-- `D = (3/16)²` è un quadrato, ma `F + 2δ = 3/4` non è somma di due
quadrati razionali. -/
def obstructed : Matrix 2 := fun i j =>
  if i.val = 0 then (if j.val = 0 then ⟨1/4, 1/4⟩ else ⟨-1/4, 0⟩)
  else (if j.val = 0 then ⟨1/4, 0⟩ else ⟨1/4, -1/4⟩)

theorem obstructed_invariants :
    frobenius obstructed = 3/8 ∧ detNorm obstructed = (3/16) * (3/16) ∧
    frobenius obstructed + 2 * (3/16) = 3/4 := by
  decide +kernel

/-- L'ostruzione è solo aritmetica: nessuna porta razionale raggiunge `3/4`. -/
theorem obstructed_strict (W : Matrix 2) (h : Unitary (act W)) :
    visibilitySq W obstructed < 3/4 := by
  have ne : visibilitySq W obstructed ≠ 3/4 := AccessCeiling.no_three_quarters _ _
  have le : visibilitySq W obstructed ≤ 3/4 := by
    rcases upper W obstructed h with k | k
    · rw [obstructed_invariants.1] at k
      grind
    · rw [obstructed_invariants.1, obstructed_invariants.2.1] at k
      apply Classical.byContradiction
      intro hn
      have := Rat.mul_pos (show 0 < visibilitySq W obstructed - 3/8 - 3/8 by grind)
        (show 0 < visibilitySq W obstructed - 3/8 + 3/8 by grind)
      grind
  grind

end Universe.VisibilityOptimum
