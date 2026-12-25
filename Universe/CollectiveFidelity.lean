/-
Il certificato di `Universe.CollectiveTightness` e la fedeltà di una copia.

`joint_fidelity` usa il numero razionale
`f = (1 + Re(conj a · b) + λ (1 − |a|²)) / 2`. Qui si dimostra che `f` non
supera la fedeltà di `ρ_a` e `ρ_b`, senza radici.

La fedeltà è presa nella forma di Alberti: l'estremo inferiore di
`Tr(ρ_a S) · Tr(ρ_b S⁻¹)` sugli `S` definiti positivi. Per una matrice
`2 × 2` è `S⁻¹ = adj(S) / det(S)`, quindi si confronta
`f · det(S)` con `Tr(ρ_a S) · Tr(ρ_b adj(S))`.

* Ogni `S` razionale definito positivo dà `f det(S) ≤ Tr(ρ_a S) Tr(ρ_b adj S)`
  (`alberti_lower`): `f` è sotto la fedeltà.
* Sull'operatore del certificato `S = ρ_b + λ adj(ρ_a)` vale
  `Tr(ρ_a S) = f` e `Tr(ρ_b adj S) = det(S) + μ` (`alberti_cert`). Con `μ = 0`
  l'estremo è raggiunto e `f` è la fedeltà (`alberti_attained`).
* Tagli razionali di `√((1 − A)(1 − B))`. Se `r² ≥ (1 − A)(1 − B)` allora
  `f ≤ (1 + Re(conj a · b) + r) / 2` (`certificate_le_cut`). Se
  `r² ≤ (1 − A)(1 − B)` il numero `(1 + Re(conj a · b) + r) / 2` è un valore
  del certificato (`cut_certificate`) e sta sotto ogni valore di Alberti
  (`alberti_cut`). Se `r² ≥ (1 − A)(1 − B)` un `S` razionale definito positivo
  scende fino a `(1 + Re(conj a · b) + r) / 2` (`alberti_cut_upper`).

Quindi l'estremo inferiore sui razionali è
`(1 + Re(conj a · b) + √((1 − A)(1 − B))) / 2`, detto con i suoi tagli.
-/
import Universe.CollectiveTightness

namespace Universe.CollectiveFidelity

open Universe.Ring Universe.FiniteIdentifiability
open Universe.JointReaders (sq_nonneg le_of_sq)
open Universe.LocalRecovery (normSq normSq_nonneg)
open Universe.CollectiveMeasurements (half)
open Universe.CollectiveCopies
open Universe.CollectiveTightness

/-! ## Matrici hermitiane `2 × 2` -/

/-- `[[p, conj s], [s, q]]`. La sua aggiunta classica è `herm q p (−s)`. -/
def herm (p q : Rat) (s : Gauss) : M2
  | false, false => ⟨p, 0⟩
  | false, true => s.conj
  | true, false => s
  | true, true => ⟨q, 0⟩

/-- `Tr(A B)`. -/
def pair2 (A B : M2) : Gauss := sum2 fun s => sum2 fun t => A s t * B t s

/-- `⟨x, S x⟩` per `S = herm p q s`. -/
def hform (p q : Rat) (s : Gauss) (x : Bool → Gauss) : Rat :=
  p * normSq (x false) + q * normSq (x true) + 2 * ((x true).conj * (s * x false)).re

theorem hform_nonneg (p q : Rat) (s : Gauss) (hp : 0 < p) (hD : 0 ≤ p * q - normSq s)
    (x : Bool → Gauss) : 0 ≤ hform p q s x := by
  have a := normSq_nonneg (⟨p, 0⟩ * x false + s.conj * x true)
  have b := Rat.mul_nonneg hD (normSq_nonneg (x true))
  apply Rat.not_lt.mp
  intro lt
  have := Rat.mul_pos hp (show 0 < -hform p q s x by grind)
  simp [hform, normSq, Gauss.conj] at a b this
  grind

/-- `Tr(ρ_a S) = (p + q) / 2 + Re(conj a · s)`. -/
theorem pair_copy (a : Gauss) (p q : Rat) (s : Gauss) :
    (pair2 (copy a) (herm p q s)).re = (p + q) / 2 + (a.conj * s).re := by
  simp [pair2, sum2, copy, herm, half, Gauss.conj]
  grind

/-- `Tr(ρ_a S) > 0` per `S` definito positivo e `|a| ≤ 1`. -/
theorem pair_pos (a : Gauss) (ha : normSq a ≤ 1) (p q : Rat) (s : Gauss) (hp : 0 < p)
    (hD : 0 < p * q - normSq s) : 0 < (pair2 (copy a) (herm p q s)).re := by
  have x := normSq_nonneg (⟨p, 0⟩ + s.conj * a)
  have y := Rat.mul_nonneg (show 0 ≤ 1 - normSq a by grind) (normSq_nonneg s)
  rw [pair_copy]
  apply Rat.not_le.mp
  intro le
  have := Rat.mul_nonneg (show 0 ≤ p by grind) (show 0 ≤ -((p + q) / 2 + (a.conj * s).re) by grind)
  simp [normSq, Gauss.conj] at x y ha hD this
  grind

/-! ## Cauchy–Schwarz con `S` e `adj(S)` -/

/-- `z − t S x` per `y = (x, z)`. -/
def shift (p q : Rat) (s : Gauss) (t : Rat) (y : Bool → Bool → Gauss) : Bool → Gauss
  | false => y true false - ⟨t, 0⟩ * (⟨p, 0⟩ * y false false + s.conj * y false true)
  | true => y true true - ⟨t, 0⟩ * (s * y false false + ⟨q, 0⟩ * y false true)

/-- `⟨z − t S x, adj(S) (z − t S x)⟩` sviluppato: `adj(S) S = det(S)`. -/
theorem shift_form (p q : Rat) (s : Gauss) (t : Rat) (y : Bool → Bool → Gauss) :
    hform q p (-s) (shift p q s t y) =
      t * t * (p * q - normSq s) * hform p q s (y false) -
        2 * t * (p * q - normSq s) *
          (y true false * (y false false).conj + y true true * (y false true).conj).re +
        hform q p (-s) (y true) := by
  simp [hform, shift, normSq, Gauss.conj]
  grind

/-- Per due termini di Kraus `(x, z)` e ogni razionale `t`:
`t² det(S) Tr(R₀₀ S) − 2 t det(S) Re Tr(R₁₀) + Tr(R₁₁ adj S) ≥ 0`. -/
theorem kraus_alberti (c d : Rat) (y z : Bool → Bool → Gauss) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (p q : Rat) (s : Gauss) (hp : 0 < p) (hD : 0 < p * q - normSq s) (t : Rat) :
    0 ≤ t * t * (p * q - normSq s) * (pair2 (kraus c d y z false false) (herm p q s)).re -
      2 * t * (p * q - normSq s) * (tr2 (kraus c d y z true false)).re +
        (pair2 (kraus c d y z true true) (herm q p (-s))).re := by
  have e0 (c : Rat) (y : Bool → Bool → Gauss) (α : Bool) (p q : Rat) (s : Gauss) :
      (pair2 (kraus c 0 y y α α) (herm p q s)).re = c * hform p q s (y α) := by
    simp [pair2, sum2, kraus, herm, hform, normSq, Gauss.conj]
    grind
  have split (A : M2) : (pair2 (kraus c d y z false false) A).re =
      (pair2 (kraus c 0 y y false false) A).re + (pair2 (kraus d 0 z z false false) A).re := by
    simp [pair2, sum2, kraus]
    grind
  have split' (A : M2) : (pair2 (kraus c d y z true true) A).re =
      (pair2 (kraus c 0 y y true true) A).re + (pair2 (kraus d 0 z z true true) A).re := by
    simp [pair2, sum2, kraus]
    grind
  have tr : (tr2 (kraus c d y z true false)).re =
      c * (y true false * (y false false).conj + y true true * (y false true).conj).re +
        d * (z true false * (z false false).conj + z true true * (z false true).conj).re := by
    simp [tr2, kraus]
    grind
  have q0 : 0 < q := by
    apply Rat.not_le.mp
    intro le
    have := Rat.mul_nonneg (show 0 ≤ p by grind) (show 0 ≤ -q by grind)
    have := normSq_nonneg s
    grind
  have hD' : 0 ≤ q * p - normSq (-s) := by
    simp [normSq] at hD ⊢
    grind
  have n1 := Rat.mul_nonneg hc (hform_nonneg q p (-s) q0 hD' (shift p q s t y))
  have n2 := Rat.mul_nonneg hd (hform_nonneg q p (-s) q0 hD' (shift p q s t z))
  rw [shift_form] at n1 n2
  rw [split, split', tr, e0, e0, e0, e0]
  grind

/-! ## Il certificato sta sotto la fedeltà -/

/-- `Tr(ρ_a S) · Tr(ρ_b adj(S)) ≥ f · det(S)` per ogni `S = [[p, conj s], [s, q]]`
definito positivo: `f` non supera il funzionale di Alberti
`Tr(ρ_a S) · Tr(ρ_b S⁻¹)`, il cui estremo inferiore è la fedeltà. -/
theorem alberti_lower (a b : Gauss) (ha : normSq a ≤ 1) (hb : normSq b ≤ 1)
    (l : Rat) (l0 : 0 ≤ l) (hl : l * l * (1 - normSq a) ≤ 1 - normSq b)
    (p q : Rat) (s : Gauss) (hp : 0 < p) (hD : 0 < p * q - normSq s) :
    (1 - infidelity a b l) * (p * q - normSq s) ≤
      (pair2 (copy a) (herm p q s)).re * (pair2 (copy b) (herm q p (-s))).re := by
  have m0 : 0 ≤ slack a b l := by simp only [slack]; grind
  have q0 : 0 < q := by
    apply Rat.not_le.mp
    intro le
    have := Rat.mul_nonneg (show 0 ≤ p by grind) (show 0 ≤ -q by grind)
    have := normSq_nonneg s
    grind
  have hD' : 0 < q * p - normSq (-s) := by
    simp [normSq] at hD ⊢
    grind
  have u0 := pair_pos a ha p q s hp hD
  have v0 := pair_pos b hb q p (-s) q0 hD'
  have f0 := infidelity_le a b l ha hb l0
  have e (A : M2) (α : Bool) : (pair2 (cert a b l α α) A).re =
      (pair2 (kraus (1 / 2) ((1 - normSq a) / 2) (cvec1 a b l) (cvec2 a b l) α α) A).re +
        (pair2 (kraus (slack a b l / 2) (slack a b l * (1 - normSq a) / 2) (cvec3 a) cvec4
          α α) A).re := by
    simp [pair2, sum2, cert]
    grind
  have et : (tr2 (cert a b l true false)).re =
      (tr2 (kraus (1 / 2) ((1 - normSq a) / 2) (cvec1 a b l) (cvec2 a b l) true false)).re +
        (tr2 (kraus (slack a b l / 2) (slack a b l * (1 - normSq a) / 2) (cvec3 a) cvec4
          true false)).re := by
    simp [tr2, cert]
    grind
  have sc : (pair2 (fun s t => (⟨1 - infidelity a b l, 0⟩ : Gauss) * copy b s t)
      (herm q p (-s))).re = (1 - infidelity a b l) * (pair2 (copy b) (herm q p (-s))).re := by
    simp [pair2, sum2]
    grind
  have key (t : Rat) :
      0 ≤ t * t * (p * q - normSq s) * (pair2 (copy a) (herm p q s)).re -
        2 * t * (p * q - normSq s) * (1 - infidelity a b l) +
          (1 - infidelity a b l) * (pair2 (copy b) (herm q p (-s))).re := by
    have k1 := kraus_alberti (1 / 2) ((1 - normSq a) / 2) (cvec1 a b l) (cvec2 a b l)
      (by decide +kernel) (by grind) p q s hp hD t
    have k2 := kraus_alberti (slack a b l / 2) (slack a b l * (1 - normSq a) / 2) (cvec3 a)
      cvec4 (by grind) (by
        have := Rat.mul_nonneg m0 (show 0 ≤ 1 - normSq a by grind)
        grind) p q s hp hD t
    have a1 := e (herm p q s) false
    have a2 := e (herm q p (-s)) true
    rw [cert_ff] at a1
    rw [cert_tt, sc] at a2
    have a3 := (cert_tr a b l).1
    rw [a3] at et
    simp only [] at et
    rw [a1, a2, et]
    generalize (pair2 (kraus (1 / 2) ((1 - normSq a) / 2) (cvec1 a b l) (cvec2 a b l) false false)
      (herm p q s)).re = x1 at k1 ⊢
    generalize (tr2 (kraus (1 / 2) ((1 - normSq a) / 2) (cvec1 a b l) (cvec2 a b l) true
      false)).re = x2 at k1 ⊢
    generalize (pair2 (kraus (1 / 2) ((1 - normSq a) / 2) (cvec1 a b l) (cvec2 a b l) true true)
      (herm q p (-s))).re = x3 at k1 ⊢
    generalize (pair2 (kraus (slack a b l / 2) (slack a b l * (1 - normSq a) / 2) (cvec3 a) cvec4
      false false) (herm p q s)).re = y1 at k2 ⊢
    generalize (tr2 (kraus (slack a b l / 2) (slack a b l * (1 - normSq a) / 2) (cvec3 a) cvec4
      true false)).re = y2 at k2 ⊢
    generalize (pair2 (kraus (slack a b l / 2) (slack a b l * (1 - normSq a) / 2) (cvec3 a) cvec4
      true true) (herm q p (-s))).re = y3 at k2 ⊢
    generalize p * q - normSq s = D at k1 k2 ⊢
    clear a1 a2 a3 et e sc
    grind
  have f0 : 0 ≤ 1 - infidelity a b l := by grind
  generalize (pair2 (copy a) (herm p q s)).re = u at u0 key ⊢
  generalize (pair2 (copy b) (herm q p (-s))).re = v at v0 key ⊢
  generalize 1 - infidelity a b l = f at f0 key ⊢
  generalize p * q - normSq s = D at hD key ⊢
  have un : u ≠ 0 := by grind
  have tu : f / u * u = f := Rat.div_mul_cancel un
  have k := key (f / u)
  have k' : 0 ≤ f * (v - f / u * D) := by
    have : f / u * (f / u) * D * u = f / u * D * (f / u * u) := by grind
    rw [tu] at this
    grind
  rcases Rat.le_iff_lt_or_eq.mp f0 with pos | zero
  · have h : 0 ≤ v - f / u * D := by
      apply Rat.not_lt.mp
      intro lt
      have := Rat.mul_pos pos (show 0 < -(v - f / u * D) by grind)
      grind
    have := Rat.mul_nonneg (show 0 ≤ u by grind) h
    have e2 : u * (f / u * D) = f / u * u * D := by grind
    rw [tu] at e2
    grind
  · have := Rat.mul_nonneg (show 0 ≤ u by grind) (show 0 ≤ v by grind)
    rw [← zero]
    grind

/-- L'operatore del certificato `S = ρ_b + λ adj(ρ_a)` come matrice hermitiana:
elementi diagonali `(1 + λ) / 2`, fuori diagonale `(b − λ a) / 2`. -/
def certDiag (l : Rat) : Rat := (1 + l) / 2

def certOff (a b : Gauss) (l : Rat) : Gauss := half (b - ⟨l, 0⟩ * a)

/-- `det(S)` per l'operatore del certificato. -/
def certDet (a b : Gauss) (l : Rat) : Rat :=
  certDiag l * certDiag l - normSq (certOff a b l)

/-- Sul certificato `Tr(ρ_a S) = f` e `Tr(ρ_b adj S) = det(S) + μ`, senza ipotesi. -/
theorem alberti_cert (a b : Gauss) (l : Rat) :
    (pair2 (copy a) (herm (certDiag l) (certDiag l) (certOff a b l))).re =
        1 - infidelity a b l ∧
      (pair2 (copy b) (herm (certDiag l) (certDiag l) (-certOff a b l))).re =
        certDet a b l + slack a b l := by
  constructor <;>
    simp [pair2, sum2, copy, herm, half, certDiag, certOff, certDet, infidelity, slack, normSq,
      Gauss.conj] <;> grind

/-- `det(S) > 0` per il certificato quando `b` non è puro. -/
theorem certDet_pos (a b : Gauss) (ha : normSq a ≤ 1) (hb : normSq b < 1) (l : Rat)
    (l0 : 0 ≤ l) : 0 < certDet a b l := by
  have s := normSq_nonneg (a + b)
  have m1 := Rat.mul_nonneg (Rat.mul_nonneg l0 l0) (show 0 ≤ 1 - normSq a by grind)
  have m2 := Rat.mul_nonneg l0 (show 0 ≤ 2 + 2 * (a.conj * b).re by
    simp [normSq, Gauss.conj] at s ha hb ⊢
    grind)
  simp [certDet, certDiag, certOff, half, normSq, Gauss.conj] at s ha hb m1 m2 ⊢
  grind

/-- Con resto zero il funzionale di Alberti vale esattamente `f` sul
certificato: `f` è la fedeltà. -/
theorem alberti_attained (a b : Gauss) (l : Rat) (h : slack a b l = 0) :
    (pair2 (copy a) (herm (certDiag l) (certDiag l) (certOff a b l))).re *
        (pair2 (copy b) (herm (certDiag l) (certDiag l) (-certOff a b l))).re =
      (1 - infidelity a b l) * certDet a b l := by
  obtain ⟨u, v⟩ := alberti_cert a b l
  rw [u, v, h]
  grind

/-! ## Tagli razionali della radice -/

/-- `1 − f = (1 − Re(conj a · b) − r) / 2` per `r = λ (1 − |a|²)`. -/
theorem infidelity_cut (a b : Gauss) (l : Rat) :
    1 - infidelity a b l = (1 + (a.conj * b).re + l * (1 - normSq a)) / 2 := by
  simp only [infidelity]
  grind

/-- Il valore del certificato è sotto ogni taglio superiore: se
`r² ≥ (1 − A)(1 − B)` allora `f ≤ (1 + Re(conj a · b) + r) / 2`. -/
theorem certificate_le_cut (a b : Gauss) (ha : normSq a ≤ 1) (l : Rat)
    (hl : l * l * (1 - normSq a) ≤ 1 - normSq b) (r : Rat) (r0 : 0 ≤ r)
    (hr : (1 - normSq a) * (1 - normSq b) ≤ r * r) :
    1 - infidelity a b l ≤ (1 + (a.conj * b).re + r) / 2 := by
  have m := Rat.mul_le_mul_of_nonneg_right hl (show 0 ≤ 1 - normSq a by grind)
  have le : l * (1 - normSq a) ≤ r := le_of_sq r0 (by grind)
  rw [infidelity_cut]
  grind

/-- Con resto zero `λ (1 − A)` è la radice di `(1 − A)(1 − B)`. -/
theorem certificate_exact (a b : Gauss) (l : Rat) (h : slack a b l = 0) :
    l * (1 - normSq a) * (l * (1 - normSq a)) = (1 - normSq a) * (1 - normSq b) := by
  simp only [slack] at h
  grind

/-- Ogni taglio inferiore `r² ≤ (1 − A)(1 − B)` con `A < 1` è un valore del
certificato, con `λ = r / (1 − A)`. -/
theorem cut_certificate (a b : Gauss) (ha : normSq a < 1) (r : Rat) (r0 : 0 ≤ r)
    (hr : r * r ≤ (1 - normSq a) * (1 - normSq b)) :
    let l := r / (1 - normSq a)
    0 ≤ l ∧ l * l * (1 - normSq a) ≤ 1 - normSq b ∧
      1 - infidelity a b l = (1 + (a.conj * b).re + r) / 2 := by
  intro l
  have ne : 1 - normSq a ≠ 0 := by grind
  have c : l * (1 - normSq a) = r := Rat.div_mul_cancel ne
  have l0 : 0 ≤ l := by
    apply Rat.not_lt.mp
    intro lt
    have := Rat.mul_pos (show 0 < -l by grind) (show 0 < 1 - normSq a by grind)
    grind
  refine ⟨l0, ?_, ?_⟩
  · apply Rat.not_lt.mp
    intro lt
    have := Rat.mul_pos (show 0 < l * l * (1 - normSq a) - (1 - normSq b) by grind)
      (show 0 < 1 - normSq a by grind)
    have e : l * l * (1 - normSq a) * (1 - normSq a) =
        l * (1 - normSq a) * (l * (1 - normSq a)) := by grind
    rw [c] at e
    grind
  · rw [infidelity_cut, c]

/-- Ogni taglio inferiore della formula chiusa sta sotto il funzionale di
Alberti: per `r ≥ 0` con `r² ≤ (1 − A)(1 − B)` e `S` definito positivo,
`(1 + Re(conj a · b) + r) / 2 · det(S) ≤ Tr(ρ_a S) · Tr(ρ_b adj S)`. -/
theorem alberti_cut (a b : Gauss) (ha : normSq a ≤ 1) (hb : normSq b ≤ 1) (r : Rat)
    (r0 : 0 ≤ r) (hr : r * r ≤ (1 - normSq a) * (1 - normSq b))
    (p q : Rat) (s : Gauss) (hp : 0 < p) (hD : 0 < p * q - normSq s) :
    (1 + (a.conj * b).re + r) / 2 * (p * q - normSq s) ≤
      (pair2 (copy a) (herm p q s)).re * (pair2 (copy b) (herm q p (-s))).re := by
  rcases Rat.le_iff_lt_or_eq.mp ha with lt | eq
  · obtain ⟨l0, hl, e⟩ := cut_certificate a b lt r r0 hr
    rw [← e]
    exact alberti_lower a b ha hb _ l0 hl p q s hp hD
  · have z : r = 0 := by
      have : r * r ≤ 0 := by rw [eq] at hr; grind
      have := sq_nonneg r
      apply Rat.le_antisymm _ r0
      apply Rat.not_lt.mp
      intro lt
      have := Rat.mul_pos lt lt
      grind
    have h := alberti_lower a b ha hb 0 (by decide +kernel) (by grind) p q s hp hD
    rw [infidelity_cut] at h
    rw [z]
    grind

/-- Ogni taglio superiore è avvicinato: per `A, B < 1` e `r ≥ 0` con
`r² ≥ (1 − A)(1 − B)` l'operatore `S = ρ_b + λ adj(ρ_a)`, `λ = r / (1 − A)`, è
definito positivo e `Tr(ρ_a S) · Tr(ρ_b adj S) ≤ (1 + Re(conj a · b) + r) / 2 · det(S)`. -/
theorem alberti_cut_upper (a b : Gauss) (ha : normSq a < 1) (hb : normSq b < 1) (r : Rat)
    (r0 : 0 ≤ r) (hr : (1 - normSq a) * (1 - normSq b) ≤ r * r) :
    let l := r / (1 - normSq a)
    0 < certDiag l ∧ 0 < certDet a b l ∧
      (pair2 (copy a) (herm (certDiag l) (certDiag l) (certOff a b l))).re *
          (pair2 (copy b) (herm (certDiag l) (certDiag l) (-certOff a b l))).re ≤
        (1 + (a.conj * b).re + r) / 2 * certDet a b l := by
  intro l
  have ne : 1 - normSq a ≠ 0 := by grind
  have c : l * (1 - normSq a) = r := Rat.div_mul_cancel ne
  have l0 : 0 ≤ l := by
    apply Rat.not_lt.mp
    intro lt
    have := Rat.mul_pos (show 0 < -l by grind) (show 0 < 1 - normSq a by grind)
    grind
  have d0 := certDet_pos a b (by grind) hb l l0
  have mu : slack a b l ≤ 0 := by
    apply Rat.not_lt.mp
    intro lt
    have := Rat.mul_pos lt (show 0 < 1 - normSq a by grind)
    have e : l * l * (1 - normSq a) * (1 - normSq a) =
        l * (1 - normSq a) * (l * (1 - normSq a)) := by grind
    rw [c] at e
    simp only [slack] at this
    grind
  obtain ⟨u, v⟩ := alberti_cert a b l
  have f0 : 0 ≤ 1 - infidelity a b l := by
    have := infidelity_le a b l (by grind) (by grind) l0
    grind
  have fe := infidelity_cut a b l
  rw [c] at fe
  refine ⟨by simp only [certDiag]; grind, d0, ?_⟩
  rw [u, v, ← fe]
  have := Rat.mul_nonneg f0 (show 0 ≤ -slack a b l by grind)
  grind

/-- Punti di controllo. Per `a = 3/5`, `b = 0` e `λ = 5/4` il resto è zero:
`f = 9/10` è il valore di Alberti sul certificato. Per `a = 1/2`, `b = 1/3` la
radice `√(2/3)` non è razionale: `4/5 < √(2/3) < 5/6` dà
`59/60 ≤ F ≤ 1` per taglio, e `f` con `λ = 1` vale `23/24`. -/
theorem fidelity_points :
    slack ⟨3/5, 0⟩ 0 (5/4) = 0 ∧ 1 - infidelity ⟨3/5, 0⟩ 0 (5/4) = 9/10 ∧
      certDet ⟨3/5, 0⟩ 0 (5/4) = 9/8 ∧
      (pair2 (copy ⟨3/5, 0⟩) (herm (certDiag (5/4)) (certDiag (5/4))
        (certOff ⟨3/5, 0⟩ 0 (5/4)))).re = 9/10 ∧
      (pair2 (copy 0) (herm (certDiag (5/4)) (certDiag (5/4))
        (-certOff ⟨3/5, 0⟩ 0 (5/4)))).re = 9/8 ∧
      1 - infidelity ⟨1/2, 0⟩ ⟨1/3, 0⟩ 1 = 23/24 := by
  decide +kernel

end Universe.CollectiveFidelity
