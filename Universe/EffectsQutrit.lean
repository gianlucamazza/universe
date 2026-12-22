/-
Effetti razionali di un qutrit. Una matrice hermitiana 3×3 su `ℚ(i)` ha
nove coordinate razionali: tre sulla diagonale e, per ogni coppia `k < l`,
parte reale e immaginaria dell'elemento `(k, l)`. Un effetto soddisfa
`0 ≤ ⟨v, E v⟩ ≤ ⟨v, v⟩` su ogni vettore razionale `v`. L'additività è
richiesta solo se la somma rimane un effetto. Nove calibrazioni, su `I`,
`Π₀`, `Π₁` e sui sei proiettori `(e_k + e_l)/√2`, `(e_k + i e_l)/√2`,
determinano la risposta su ogni effetto (`linear`, `unique`). La risposta
è `Tr(ρ E)` con `ρ` letta dalle calibrazioni (`born`). Non servono né
continuità né positività. La positività della risposta equivale ai sette
minori principali di `ρ` non negativi (`state_iff`, `psd_iff`). Otto
calibrazioni non bastano (`eight_not_enough`).
-/
import Universe.Effects
import Universe.EffectsGeneral

namespace Universe.EffectsQutrit

/-- Matrice hermitiana 3×3: diagonale `d0, d1, d2`; l'elemento `(k, l)`
con `k < l` è `rkl + i·ikl`. -/
@[ext]
structure Herm where
  d0 : Rat
  d1 : Rat
  d2 : Rat
  r01 : Rat
  i01 : Rat
  r02 : Rat
  i02 : Rat
  r12 : Rat
  i12 : Rat

/-- Vettore di `ℚ(i)³`: la componente `k` è `xk + i·yk`. -/
@[ext]
structure Vec where
  x0 : Rat
  y0 : Rat
  x1 : Rat
  y1 : Rat
  x2 : Rat
  y2 : Rat

instance : Add Herm where
  add a b := ⟨a.d0 + b.d0, a.d1 + b.d1, a.d2 + b.d2, a.r01 + b.r01, a.i01 + b.i01,
    a.r02 + b.r02, a.i02 + b.i02, a.r12 + b.r12, a.i12 + b.i12⟩

@[simp] theorem add_d0 (a b : Herm) : (a + b).d0 = a.d0 + b.d0 := rfl
@[simp] theorem add_d1 (a b : Herm) : (a + b).d1 = a.d1 + b.d1 := rfl
@[simp] theorem add_d2 (a b : Herm) : (a + b).d2 = a.d2 + b.d2 := rfl
@[simp] theorem add_r01 (a b : Herm) : (a + b).r01 = a.r01 + b.r01 := rfl
@[simp] theorem add_i01 (a b : Herm) : (a + b).i01 = a.i01 + b.i01 := rfl
@[simp] theorem add_r02 (a b : Herm) : (a + b).r02 = a.r02 + b.r02 := rfl
@[simp] theorem add_i02 (a b : Herm) : (a + b).i02 = a.i02 + b.i02 := rfl
@[simp] theorem add_r12 (a b : Herm) : (a + b).r12 = a.r12 + b.r12 := rfl
@[simp] theorem add_i12 (a b : Herm) : (a + b).i12 = a.i12 + b.i12 := rfl

/-- Multiplo razionale. -/
def smul (s : Rat) (a : Herm) : Herm :=
  ⟨s * a.d0, s * a.d1, s * a.d2, s * a.r01, s * a.i01, s * a.r02, s * a.i02,
    s * a.r12, s * a.i12⟩

/-- La matrice nulla. -/
def zero : Herm := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- L'identità. -/
def unit : Herm := ⟨1, 1, 1, 0, 0, 0, 0, 0, 0⟩
/-- Il complemento `I − E`. -/
def compl (a : Herm) : Herm :=
  ⟨1 - a.d0, 1 - a.d1, 1 - a.d2, -a.r01, -a.i01, -a.r02, -a.i02, -a.r12, -a.i12⟩

/-- `⟨v, v⟩`. -/
def norm (v : Vec) : Rat :=
  v.x0 * v.x0 + v.y0 * v.y0 + v.x1 * v.x1 + v.y1 * v.y1 + v.x2 * v.x2 + v.y2 * v.y2

/-- La forma quadratica `⟨v, A v⟩`, che è reale perché `A` è hermitiana. -/
def quad (a : Herm) (v : Vec) : Rat :=
  a.d0 * (v.x0 * v.x0 + v.y0 * v.y0) + a.d1 * (v.x1 * v.x1 + v.y1 * v.y1)
    + a.d2 * (v.x2 * v.x2 + v.y2 * v.y2)
    + 2 * (a.r01 * (v.x0 * v.x1 + v.y0 * v.y1) - a.i01 * (v.x0 * v.y1 - v.y0 * v.x1))
    + 2 * (a.r02 * (v.x0 * v.x2 + v.y0 * v.y2) - a.i02 * (v.x0 * v.y2 - v.y0 * v.x2))
    + 2 * (a.r12 * (v.x1 * v.x2 + v.y1 * v.y2) - a.i12 * (v.x1 * v.y2 - v.y1 * v.x2))

/-- Semidefinita positiva sui vettori razionali. -/
def Psd (a : Herm) : Prop :=
  ∀ v, 0 ≤ quad a v

/-- `0 ≤ E ≤ I` sui vettori razionali. -/
def Valid (a : Herm) : Prop :=
  ∀ v, 0 ≤ quad a v ∧ quad a v ≤ norm v

/-- Additività solo sulle somme che restano effetti. -/
def Additive (f : Herm → Rat) : Prop :=
  ∀ a b, Valid a → Valid b → Valid (a + b) → f (a + b) = f a + f b

private theorem sq_nonneg (w : Rat) : 0 ≤ w * w := by
  rcases (Rat.le_total : (0 : Rat) ≤ w ∨ w ≤ 0) with s | s
  · exact Rat.mul_nonneg s s
  · have := Rat.mul_nonneg (show 0 ≤ -w by grind) (show 0 ≤ -w by grind)
    grind

private theorem le_of_sq_le {w m : Rat} (hm : 0 ≤ m) (h : w * w ≤ m * m) : w ≤ m := by
  apply Rat.not_lt.mp
  intro hlt
  have := Rat.mul_pos (show 0 < w - m by grind) (show 0 < w + m by grind)
  grind

private theorem nonneg_of_mul {p m : Rat} (hp : 0 < p) (h : 0 ≤ p * m) : 0 ≤ m := by
  apply Rat.not_lt.mp
  intro hlt
  have := Rat.mul_pos hp (show 0 < -m by grind)
  grind

private theorem pos_or_zero {p : Rat} (h : 0 ≤ p) : 0 < p ∨ p = 0 := by
  grind

private theorem sq_zero {r i : Rat} (h : r * r + i * i ≤ 0) : r = 0 ∧ i = 0 := by
  have hr := sq_nonneg r
  have hi := sq_nonneg i
  have er : r * r = 0 := by grind
  have ei : i * i = 0 := by grind
  exact ⟨(Rat.mul_eq_zero.mp er).elim id id, (Rat.mul_eq_zero.mp ei).elim id id⟩

private theorem off_zero {p q r i : Rat} (pz : p = 0) (h : r * r + i * i ≤ p * q) :
    r = 0 ∧ i = 0 := by
  subst pz
  rw [Rat.zero_mul] at h
  exact sq_zero h

theorem norm_nonneg (v : Vec) : 0 ≤ norm v := by
  have := sq_nonneg v.x0
  have := sq_nonneg v.y0
  have := sq_nonneg v.x1
  have := sq_nonneg v.y1
  have := sq_nonneg v.x2
  have := sq_nonneg v.y2
  simp only [norm]
  grind

theorem quad_add (a b : Herm) (v : Vec) : quad (a + b) v = quad a v + quad b v := by
  simp only [quad, add_d0, add_d1, add_d2, add_r01, add_i01, add_r02, add_i02, add_r12,
    add_i12]
  grind

theorem quad_smul (s : Rat) (a : Herm) (v : Vec) : quad (smul s a) v = s * quad a v := by
  simp only [quad, smul]
  grind

theorem quad_unit (v : Vec) : quad unit v = norm v := by
  simp only [quad, unit, norm]
  grind

theorem quad_zero (v : Vec) : quad zero v = 0 := by
  simp only [quad, zero]
  grind

theorem quad_compl (a : Herm) (v : Vec) : quad (compl a) v = norm v - quad a v := by
  simp only [quad, compl, norm]
  grind

theorem unit_valid : Valid unit := by
  intro v
  have := norm_nonneg v
  rw [quad_unit]
  grind

theorem zero_valid : Valid zero := by
  intro v
  have := norm_nonneg v
  rw [quad_zero]
  grind

/-- Il complemento di un effetto è un effetto. -/
theorem compl_valid {a : Herm} (ha : Valid a) : Valid (compl a) := by
  intro v
  have := ha v
  rw [quad_compl]
  grind

/-- Un multiplo `s E` con `0 ≤ s ≤ 1` è ancora un effetto. -/
theorem smul_valid {a : Herm} (ha : Valid a) {s : Rat} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Valid (smul s a) := by
  intro v
  obtain ⟨q0, q1⟩ := ha v
  have n := norm_nonneg v
  have a1 := Rat.mul_nonneg h0 q0
  have a2 := Rat.mul_nonneg h0 (show 0 ≤ norm v - quad a v by grind)
  have a3 := Rat.mul_nonneg (show 0 ≤ 1 - s by grind) n
  rw [quad_smul]
  grind

/-- Omogeneità razionale: segue dalla sola additività. -/
theorem homogeneous {f : Herm → Rat} (h : Additive f) {a : Herm} (ha : Valid a)
    {s : Rat} (h0 : 0 ≤ s) (h1 : s ≤ 1) : f (smul s a) = s * f a := by
  have add : Effects.Additive (fun x => f (smul x a)) := by
    intro x y hx hy hxy
    have e : smul (x + y) a = smul x a + smul y a := by
      ext <;> simp [smul] <;> grind
    show f (smul (x + y) a) = f (smul x a) + f (smul y a)
    rw [e]
    exact h _ _ (smul_valid ha hx.1 hx.2) (smul_valid ha hy.1 hy.2)
      (e ▸ smul_valid ha hxy.1 hxy.2)
  have r := Effects.ray add s ⟨h0, h1⟩
  have one : smul 1 a = a := by ext <;> simp [smul]
  simpa [one] using r

/-- Il complemento: `f(I − E) = f(I) − f(E)`. -/
theorem compl_value {f : Herm → Rat} (h : Additive f) {a : Herm} (ha : Valid a) :
    f (compl a) = f unit - f a := by
  have e : a + compl a = unit := by
    ext <;> simp [compl, unit] <;> grind
  have s := h a (compl a) ha (compl_valid ha) (e ▸ unit_valid)
  rw [e] at s
  grind

/-- Combinazione `Σ c E` di una lista di coppie peso-effetto. -/
def comb : List (Rat × Herm) → Herm
  | [] => zero
  | p :: l => smul p.1 p.2 + comb l

/-- Somma dei pesi. -/
def total : List (Rat × Herm) → Rat
  | [] => 0
  | p :: l => p.1 + total l

/-- `Σ c f(E)`. -/
def value (f : Herm → Rat) : List (Rat × Herm) → Rat
  | [] => 0
  | p :: l => p.1 * f p.2 + value f l

/-- Pesi non negativi su effetti. -/
def Good : List (Rat × Herm) → Prop
  | [] => True
  | p :: l => 0 ≤ p.1 ∧ Valid p.2 ∧ Good l

private theorem comb_bound : ∀ l : List (Rat × Herm), Good l →
    0 ≤ total l ∧ ∀ v, 0 ≤ quad (comb l) v ∧ quad (comb l) v ≤ total l * norm v
  | [], _ => by
    refine ⟨Rat.le_refl, fun v => ?_⟩
    simp only [comb, total, quad_zero]
    grind
  | p :: l, hg => by
    obtain ⟨hc, hv, hl⟩ := hg
    obtain ⟨t0, ih⟩ := comb_bound l hl
    refine ⟨by simp only [total]; grind, fun v => ?_⟩
    obtain ⟨q0, q1⟩ := hv v
    obtain ⟨c0, c1⟩ := ih v
    have a1 := Rat.mul_nonneg hc q0
    have a2 := Rat.mul_nonneg hc (show 0 ≤ norm v - quad p.2 v by grind)
    simp only [comb, total, quad_add, quad_smul]
    grind

/-- Una combinazione con pesi non negativi di somma al più uno è un effetto. -/
theorem comb_valid {l : List (Rat × Herm)} (hg : Good l) (ht : total l ≤ 1) :
    Valid (comb l) := by
  intro v
  obtain ⟨t0, b⟩ := comb_bound l hg
  obtain ⟨c0, c1⟩ := b v
  have := Rat.mul_nonneg (show 0 ≤ 1 - total l by grind) (norm_nonneg v)
  grind

/-- Su tali combinazioni la risposta è la combinazione dei valori. -/
theorem comb_value {f : Herm → Rat} (h : Additive f) (l : List (Rat × Herm)) :
    Good l → total l ≤ 1 → f (comb l) = value f l := by
  induction l with
  | nil =>
    intro _ _
    have e : zero + zero = zero := by ext <;> simp [zero] <;> grind
    have z := h zero zero zero_valid zero_valid (e.symm ▸ zero_valid)
    rw [e] at z
    simp only [comb, value]
    grind
  | cons p l ih =>
    intro hg ht
    have hg' := hg
    obtain ⟨hc, hv, hl⟩ := hg'
    obtain ⟨t0, _⟩ := comb_bound l hl
    have tl : total l ≤ 1 := by
      simp only [total] at ht
      grind
    have c1 : p.1 ≤ 1 := by
      simp only [total] at ht
      grind
    have vs := comb_valid hg ht
    simp only [comb] at vs
    have s := h (smul p.1 p.2) (comb l) (smul_valid hv hc c1) (comb_valid hl tl) vs
    simp only [comb, value]
    rw [s, homogeneous h hv hc c1, ih hl tl]

/-- `Π₀ = diag(1, 0, 0)`. -/
def p0 : Herm := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- `Π₁ = diag(0, 1, 0)`. -/
def p1 : Herm := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩
/-- `Π₀ + Π₁ = diag(1, 1, 0)`. -/
def p01 : Herm := ⟨1, 1, 0, 0, 0, 0, 0, 0, 0⟩
/-- Proiettore su `(e₀ + e₁)/√2`. -/
def x01 : Herm := ⟨1 / 2, 1 / 2, 0, 1 / 2, 0, 0, 0, 0, 0⟩
/-- Proiettore su `(e₀ + i e₁)/√2`: elemento `(0, 1)` uguale a `−i/2`. -/
def y01 : Herm := ⟨1 / 2, 1 / 2, 0, 0, -(1 / 2), 0, 0, 0, 0⟩
/-- Proiettore su `(e₀ + e₂)/√2`. -/
def x02 : Herm := ⟨1 / 2, 0, 1 / 2, 0, 0, 1 / 2, 0, 0, 0⟩
/-- Proiettore su `(e₀ + i e₂)/√2`. -/
def y02 : Herm := ⟨1 / 2, 0, 1 / 2, 0, 0, 0, -(1 / 2), 0, 0⟩
/-- Proiettore su `(e₁ + e₂)/√2`. -/
def x12 : Herm := ⟨0, 1 / 2, 1 / 2, 0, 0, 0, 0, 1 / 2, 0⟩
/-- Proiettore su `(e₁ + i e₂)/√2`. -/
def y12 : Herm := ⟨0, 1 / 2, 1 / 2, 0, 0, 0, 0, 0, -(1 / 2)⟩

theorem p0_valid : Valid p0 := by
  intro v
  have := sq_nonneg v.x0
  have := sq_nonneg v.y0
  have := sq_nonneg v.x1
  have := sq_nonneg v.y1
  have := sq_nonneg v.x2
  have := sq_nonneg v.y2
  simp only [quad, p0, norm]
  grind

theorem p1_valid : Valid p1 := by
  intro v
  have := sq_nonneg v.x0
  have := sq_nonneg v.y0
  have := sq_nonneg v.x1
  have := sq_nonneg v.y1
  have := sq_nonneg v.x2
  have := sq_nonneg v.y2
  simp only [quad, p1, norm]
  grind

theorem p01_valid : Valid p01 := by
  intro v
  have := sq_nonneg v.x0
  have := sq_nonneg v.y0
  have := sq_nonneg v.x1
  have := sq_nonneg v.y1
  have := sq_nonneg v.x2
  have := sq_nonneg v.y2
  simp only [quad, p01, norm]
  grind

theorem x01_valid : Valid x01 := by
  intro v
  have := sq_nonneg (v.x0 + v.x1)
  have := sq_nonneg (v.y0 + v.y1)
  have := sq_nonneg (v.x0 - v.x1)
  have := sq_nonneg (v.y0 - v.y1)
  have := sq_nonneg v.x2
  have := sq_nonneg v.y2
  simp only [quad, x01, norm]
  grind

theorem y01_valid : Valid y01 := by
  intro v
  have := sq_nonneg (v.x0 + v.y1)
  have := sq_nonneg (v.y0 - v.x1)
  have := sq_nonneg (v.x0 - v.y1)
  have := sq_nonneg (v.y0 + v.x1)
  have := sq_nonneg v.x2
  have := sq_nonneg v.y2
  simp only [quad, y01, norm]
  grind

theorem x02_valid : Valid x02 := by
  intro v
  have := sq_nonneg (v.x0 + v.x2)
  have := sq_nonneg (v.y0 + v.y2)
  have := sq_nonneg (v.x0 - v.x2)
  have := sq_nonneg (v.y0 - v.y2)
  have := sq_nonneg v.x1
  have := sq_nonneg v.y1
  simp only [quad, x02, norm]
  grind

theorem y02_valid : Valid y02 := by
  intro v
  have := sq_nonneg (v.x0 + v.y2)
  have := sq_nonneg (v.y0 - v.x2)
  have := sq_nonneg (v.x0 - v.y2)
  have := sq_nonneg (v.y0 + v.x2)
  have := sq_nonneg v.x1
  have := sq_nonneg v.y1
  simp only [quad, y02, norm]
  grind

theorem x12_valid : Valid x12 := by
  intro v
  have := sq_nonneg (v.x1 + v.x2)
  have := sq_nonneg (v.y1 + v.y2)
  have := sq_nonneg (v.x1 - v.x2)
  have := sq_nonneg (v.y1 - v.y2)
  have := sq_nonneg v.x0
  have := sq_nonneg v.y0
  simp only [quad, x12, norm]
  grind

theorem y12_valid : Valid y12 := by
  intro v
  have := sq_nonneg (v.x1 + v.y2)
  have := sq_nonneg (v.y1 - v.x2)
  have := sq_nonneg (v.x1 - v.y2)
  have := sq_nonneg (v.y1 + v.x2)
  have := sq_nonneg v.x0
  have := sq_nonneg v.y0
  simp only [quad, y12, norm]
  grind

/-- Le coordinate di un effetto sono limitate: diagonale in `[0, 1]`, parti
reali e immaginarie fuori diagonale in `[−1/2, 1/2]`. -/
theorem bounds {a : Herm} (ha : Valid a) :
    (0 ≤ a.d0 ∧ a.d0 ≤ 1) ∧ (0 ≤ a.d1 ∧ a.d1 ≤ 1) ∧ (0 ≤ a.d2 ∧ a.d2 ≤ 1) ∧
      (-(1 / 2) ≤ a.r01 ∧ a.r01 ≤ 1 / 2) ∧ (-(1 / 2) ≤ a.i01 ∧ a.i01 ≤ 1 / 2) ∧
      (-(1 / 2) ≤ a.r02 ∧ a.r02 ≤ 1 / 2) ∧ (-(1 / 2) ≤ a.i02 ∧ a.i02 ≤ 1 / 2) ∧
      (-(1 / 2) ≤ a.r12 ∧ a.r12 ≤ 1 / 2) ∧ (-(1 / 2) ≤ a.i12 ∧ a.i12 ≤ 1 / 2) := by
  have e0 := ha ⟨1, 0, 0, 0, 0, 0⟩
  have e1 := ha ⟨0, 0, 1, 0, 0, 0⟩
  have e2 := ha ⟨0, 0, 0, 0, 1, 0⟩
  have a1 := ha ⟨1, 0, 1, 0, 0, 0⟩
  have a2 := ha ⟨1, 0, -1, 0, 0, 0⟩
  have a3 := ha ⟨1, 0, 0, 1, 0, 0⟩
  have a4 := ha ⟨1, 0, 0, -1, 0, 0⟩
  have b1 := ha ⟨1, 0, 0, 0, 1, 0⟩
  have b2 := ha ⟨1, 0, 0, 0, -1, 0⟩
  have b3 := ha ⟨1, 0, 0, 0, 0, 1⟩
  have b4 := ha ⟨1, 0, 0, 0, 0, -1⟩
  have c1 := ha ⟨0, 0, 1, 0, 1, 0⟩
  have c2 := ha ⟨0, 0, 1, 0, -1, 0⟩
  have c3 := ha ⟨0, 0, 1, 0, 0, 1⟩
  have c4 := ha ⟨0, 0, 1, 0, 0, -1⟩
  simp only [quad, norm] at e0 e1 e2 a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩⟩ <;> grind

/-- La risposta è lineare nelle nove coordinate, con coefficienti letti
dalle nove calibrazioni. Non si usano positività né normalizzazione. -/
theorem linear {f : Herm → Rat} (h : Additive f) (a : Herm) (ha : Valid a) :
    f a = a.d0 * f p0 + a.d1 * f p1 + a.d2 * (f unit - f p0 - f p1)
      + a.r01 * (2 * f x01 - f p0 - f p1) - a.i01 * (2 * f y01 - f p0 - f p1)
      + a.r02 * (2 * f x02 - f unit + f p1) - a.i02 * (2 * f y02 - f unit + f p1)
      + a.r12 * (2 * f x12 - f unit + f p0) - a.i12 * (2 * f y12 - f unit + f p0) := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ :=
    bounds ha
  let left : List (Rat × Herm) := [(1 / 32, a), (7 / 32, unit)]
  let right : List (Rat × Herm) :=
    [((a.d0 + a.r12 - a.i12 + 1) / 32, p0), ((a.d1 + a.r02 - a.i02 + 1) / 32, p1),
      ((a.d2 + a.r01 - a.i01 + 1) / 32, compl p01),
      ((1 + a.r01) / 32, x01), ((1 - a.r01) / 32, compl x01),
      ((1 - a.i01) / 32, y01), ((1 + a.i01) / 32, compl y01),
      ((1 + a.r02) / 32, x02), ((1 - a.r02) / 32, compl x02),
      ((1 - a.i02) / 32, y02), ((1 + a.i02) / 32, compl y02),
      ((1 + a.r12) / 32, x12), ((1 - a.r12) / 32, compl x12),
      ((1 - a.i12) / 32, y12), ((1 + a.i12) / 32, compl y12)]
  have gl : Good left :=
    ⟨show (0 : Rat) ≤ 1 / 32 by decide +kernel, ha,
      show (0 : Rat) ≤ 7 / 32 by decide +kernel, unit_valid, trivial⟩
  have tl : total left ≤ 1 := by
    simp only [left, total]
    decide +kernel
  have gr : Good right :=
    ⟨by grind, p0_valid, by grind, p1_valid, by grind, compl_valid p01_valid,
      by grind, x01_valid, by grind, compl_valid x01_valid,
      by grind, y01_valid, by grind, compl_valid y01_valid,
      by grind, x02_valid, by grind, compl_valid x02_valid,
      by grind, y02_valid, by grind, compl_valid y02_valid,
      by grind, x12_valid, by grind, compl_valid x12_valid,
      by grind, y12_valid, by grind, compl_valid y12_valid, trivial⟩
  have tr : total right ≤ 1 := by
    simp only [right, total]
    grind
  have e : comb left = comb right := by
    ext <;> simp [left, right, comb, smul, compl, zero, unit, p0, p1, p01, x01, y01, x02,
      y02, x12, y12] <;> grind
  have vl := comb_value h left gl tl
  have vr := comb_value h right gr tr
  rw [e, vr] at vl
  simp only [left, right, value] at vl
  have s01 : f p01 = f p0 + f p1 := by
    have e : p0 + p1 = p01 := by ext <;> simp [p0, p1, p01] <;> grind
    have s := h p0 p1 p0_valid p1_valid (e ▸ p01_valid)
    rw [e] at s
    exact s
  rw [compl_value h p01_valid, compl_value h x01_valid, compl_value h y01_valid,
    compl_value h x02_valid, compl_value h y02_valid, compl_value h x12_valid,
    compl_value h y12_valid, s01] at vl
  grind

/-- Unicità: due risposte additive che coincidono sulle nove calibrazioni
coincidono su ogni effetto. -/
theorem unique {f g : Herm → Rat} (hf : Additive f) (hg : Additive g)
    (h1 : f unit = g unit) (h2 : f p0 = g p0) (h3 : f p1 = g p1)
    (h4 : f x01 = g x01) (h5 : f y01 = g y01) (h6 : f x02 = g x02)
    (h7 : f y02 = g y02) (h8 : f x12 = g x12) (h9 : f y12 = g y12)
    (a : Herm) (ha : Valid a) : f a = g a := by
  rw [linear hf a ha, linear hg a ha, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- `Tr(ρ E)` nelle nove coordinate. -/
def tr (rho a : Herm) : Rat :=
  rho.d0 * a.d0 + rho.d1 * a.d1 + rho.d2 * a.d2
    + 2 * (rho.r01 * a.r01 + rho.i01 * a.i01) + 2 * (rho.r02 * a.r02 + rho.i02 * a.i02)
    + 2 * (rho.r12 * a.r12 + rho.i12 * a.i12)

/-- La matrice `ρ` letta dalle nove calibrazioni. -/
def density (f : Herm → Rat) : Herm :=
  ⟨f p0, f p1, f unit - f p0 - f p1,
    f x01 - (f p0 + f p1) / 2, (f p0 + f p1) / 2 - f y01,
    f x02 - (f unit - f p1) / 2, (f unit - f p1) / 2 - f y02,
    f x12 - (f unit - f p0) / 2, (f unit - f p0) / 2 - f y12⟩

/-- La traccia di `ρ` è la risposta sull'identità. -/
theorem density_trace (f : Herm → Rat) :
    (density f).d0 + (density f).d1 + (density f).d2 = f unit := by
  simp only [density]
  grind

/-- Regola di Born sugli effetti razionali del qutrit: una risposta additiva
è `Tr(ρ E)`, con `ρ` letta dalle calibrazioni. -/
theorem born {f : Herm → Rat} (h : Additive f) (a : Herm) (ha : Valid a) :
    f a = tr (density f) a := by
  rw [linear h a ha]
  simp only [tr, density]
  grind

theorem tr_additive (rho : Herm) : Additive (tr rho) := by
  intro a b _ _ _
  simp only [tr, add_d0, add_d1, add_d2, add_r01, add_i01, add_r02, add_i02, add_r12,
    add_i12]
  grind

theorem tr_unit (rho : Herm) : tr rho unit = rho.d0 + rho.d1 + rho.d2 := by
  simp only [tr, unit]
  grind

theorem tr_smul (rho : Herm) (s : Rat) (a : Herm) : tr rho (smul s a) = s * tr rho a := by
  simp only [tr, smul]
  grind

/-- Le calibrazioni di `Tr(ρ ·)` restituiscono `ρ`: i nove dati sono liberi. -/
theorem density_tr (rho : Herm) : density (tr rho) = rho := by
  ext <;> simp [density, tr, unit, p0, p1, x01, y01, x02, y02, x12, y12] <;> grind

/-- Il proiettore non normalizzato `|v⟩⟨v|`. -/
def proj (v : Vec) : Herm :=
  ⟨v.x0 * v.x0 + v.y0 * v.y0, v.x1 * v.x1 + v.y1 * v.y1, v.x2 * v.x2 + v.y2 * v.y2,
    v.x0 * v.x1 + v.y0 * v.y1, v.y0 * v.x1 - v.x0 * v.y1,
    v.x0 * v.x2 + v.y0 * v.y2, v.y0 * v.x2 - v.x0 * v.y2,
    v.x1 * v.x2 + v.y1 * v.y2, v.y1 * v.x2 - v.x1 * v.y2⟩

/-- `Tr(ρ |v⟩⟨v|) = ⟨v, ρ v⟩`. -/
theorem tr_proj (rho : Herm) (v : Vec) : tr rho (proj v) = quad rho v := by
  simp only [tr, proj, quad]
  grind

/-- `⟨w, |v⟩⟨v| w⟩ = |⟨v, w⟩|²`. -/
theorem quad_proj (v w : Vec) :
    quad (proj v) w
      = (v.x0 * w.x0 + v.y0 * w.y0 + v.x1 * w.x1 + v.y1 * w.y1 + v.x2 * w.x2 + v.y2 * w.y2)
          * (v.x0 * w.x0 + v.y0 * w.y0 + v.x1 * w.x1 + v.y1 * w.y1 + v.x2 * w.x2
            + v.y2 * w.y2)
        + (v.x0 * w.y0 - v.y0 * w.x0 + v.x1 * w.y1 - v.y1 * w.x1 + v.x2 * w.y2
            - v.y2 * w.x2)
          * (v.x0 * w.y0 - v.y0 * w.x0 + v.x1 * w.y1 - v.y1 * w.x1 + v.x2 * w.y2
            - v.y2 * w.x2) := by
  simp only [quad, proj]
  grind

/-- Cauchy–Schwarz su `ℚ(i)³`, con l'identità di Lagrange. -/
theorem cauchy (v w : Vec) : quad (proj v) w ≤ norm v * norm w := by
  have s1 := sq_nonneg (v.x0 * w.x1 - v.y0 * w.y1 - v.x1 * w.x0 + v.y1 * w.y0)
  have s2 := sq_nonneg (v.x0 * w.y1 + v.y0 * w.x1 - v.x1 * w.y0 - v.y1 * w.x0)
  have s3 := sq_nonneg (v.x0 * w.x2 - v.y0 * w.y2 - v.x2 * w.x0 + v.y2 * w.y0)
  have s4 := sq_nonneg (v.x0 * w.y2 + v.y0 * w.x2 - v.x2 * w.y0 - v.y2 * w.x0)
  have s5 := sq_nonneg (v.x1 * w.x2 - v.y1 * w.y2 - v.x2 * w.x1 + v.y2 * w.y1)
  have s6 := sq_nonneg (v.x1 * w.y2 + v.y1 * w.x2 - v.x2 * w.y1 - v.y2 * w.x1)
  simp only [quad, proj, norm]
  grind

/-- `|v⟩⟨v| / (1 + ⟨v, v⟩)` è un effetto per ogni vettore razionale: non
serve normalizzare, quindi non servono radici. -/
theorem ray_valid (v : Vec) : Valid (smul (1 + norm v)⁻¹ (proj v)) := by
  intro w
  have n := norm_nonneg v
  have nw := norm_nonneg w
  generalize hu : (1 + norm v)⁻¹ = u
  have spos : (0 : Rat) < 1 + norm v := by grind
  have upos : 0 < u := hu ▸ Rat.inv_pos.mpr spos
  have hus : (1 + norm v) * u = 1 := hu ▸ Rat.mul_inv_cancel _ (Rat.ne_of_gt spos)
  have c := cauchy v w
  have q0 : 0 ≤ quad (proj v) w := by
    rw [quad_proj]
    have := sq_nonneg (v.x0 * w.x0 + v.y0 * w.y0 + v.x1 * w.x1 + v.y1 * w.y1 + v.x2 * w.x2
      + v.y2 * w.y2)
    have := sq_nonneg (v.x0 * w.y0 - v.y0 * w.x0 + v.x1 * w.y1 - v.y1 * w.x1 + v.x2 * w.y2
      - v.y2 * w.x2)
    grind
  rw [quad_smul]
  generalize quad (proj v) w = q at c q0 ⊢
  generalize norm v = m at *
  generalize norm w = k at *
  have a1 := Rat.mul_nonneg (Rat.le_of_lt upos) q0
  have a2 := Rat.mul_nonneg (Rat.le_of_lt upos) (show 0 ≤ m * k - q by grind)
  have a3 := Rat.mul_nonneg (Rat.le_of_lt upos) nw
  constructor
  · exact a1
  · have e : u * (m * k) = k - u * k := by
      have := congrArg (fun t => t * k) hus
      grind
    grind

/-- La forma hermitiana 2×2 `[[p, r + i·i], [r − i·i, q]]` su un vettore. -/
def form (p q r i x1 y1 x2 y2 : Rat) : Rat :=
  p * (x1 * x1 + y1 * y1) + q * (x2 * x2 + y2 * y2)
    + 2 * (r * (x1 * x2 + y1 * y2) - i * (x1 * y2 - y1 * x2))

/-- Una forma 2×2 non negativa ha diagonale e determinante non negativi. -/
theorem form_minors {p q r i : Rat} (h : ∀ x1 y1 x2 y2, 0 ≤ form p q r i x1 y1 x2 y2) :
    0 ≤ p ∧ 0 ≤ q ∧ r * r + i * i ≤ p * q := by
  have hp := h 1 0 0 0
  have hq := h 0 0 1 0
  have h1 := h (-r) (-i) p 0
  have h2 := h q 0 (-r) i
  have h3 := h 1 0 (-r) i
  simp only [form] at hp hq h1 h2 h3
  have p0 : 0 ≤ p := by grind
  have q0 : 0 ≤ q := by grind
  refine ⟨p0, q0, ?_⟩
  have rr := sq_nonneg r
  have ii := sq_nonneg i
  rcases pos_or_zero p0 with pp | pz
  · have := nonneg_of_mul pp (m := p * q - (r * r + i * i)) (by grind)
    grind
  · rcases pos_or_zero q0 with qq | qz
    · have := nonneg_of_mul qq (m := p * q - (r * r + i * i)) (by grind)
      grind
    · subst pz qz
      grind

/-- Viceversa: diagonale e determinante non negativi danno una forma non
negativa. -/
theorem form_nonneg {p q r i : Rat} (p0 : 0 ≤ p) (q0 : 0 ≤ q) (d : r * r + i * i ≤ p * q)
    (x1 y1 x2 y2 : Rat) : 0 ≤ form p q r i x1 y1 x2 y2 := by
  have s2 := sq_nonneg x2
  have t2 := sq_nonneg y2
  rcases pos_or_zero p0 with pp | pz
  · apply nonneg_of_mul pp
    have a1 := sq_nonneg (p * x1 + r * x2 - i * y2)
    have a2 := sq_nonneg (p * y1 + r * y2 + i * x2)
    have a3 := Rat.mul_nonneg (show 0 ≤ p * q - (r * r + i * i) by grind)
      (show 0 ≤ x2 * x2 + y2 * y2 by grind)
    simp only [form]
    grind
  · subst pz
    obtain ⟨hr, hi⟩ := sq_zero (r := r) (i := i) (by grind)
    subst hr hi
    have := Rat.mul_nonneg q0 (show 0 ≤ x2 * x2 + y2 * y2 by grind)
    simp only [form]
    grind

/-- `Tr(S B) ≥ 0` per due matrici 2×2 semidefinite positive. -/
theorem form_trace {p q r i b1 b2 br bi : Rat} (p0 : 0 ≤ p) (q0 : 0 ≤ q)
    (d : r * r + i * i ≤ p * q) (c1 : 0 ≤ b1) (c2 : 0 ≤ b2)
    (e : br * br + bi * bi ≤ b1 * b2) :
    0 ≤ p * b1 + q * b2 + 2 * (r * br + i * bi) := by
  have k := sq_nonneg (r * bi - i * br)
  have rr := sq_nonneg r
  have ii := sq_nonneg i
  have m1 := Rat.mul_nonneg (show 0 ≤ p * q - (r * r + i * i) by grind)
    (show 0 ≤ br * br + bi * bi by
      have := sq_nonneg br
      have := sq_nonneg bi
      grind)
  have m2 := Rat.mul_nonneg (Rat.mul_nonneg p0 q0)
    (show 0 ≤ b1 * b2 - (br * br + bi * bi) by grind)
  have m3 := sq_nonneg (p * b1 - q * b2)
  have m4 := Rat.mul_nonneg p0 c1
  have m5 := Rat.mul_nonneg q0 c2
  have b := le_of_sq_le (w := -(2 * (r * br + i * bi))) (m := p * b1 + q * b2) (by grind)
    (by grind)
  grind

/-- Il determinante. -/
def det (a : Herm) : Rat :=
  a.d0 * a.d1 * a.d2
    + 2 * ((a.r01 * a.r12 - a.i01 * a.i12) * a.r02 + (a.r01 * a.i12 + a.i01 * a.r12) * a.i02)
    - a.d0 * (a.r12 * a.r12 + a.i12 * a.i12) - a.d1 * (a.r02 * a.r02 + a.i02 * a.i02)
    - a.d2 * (a.r01 * a.r01 + a.i01 * a.i01)

/-- I sette minori principali sono non negativi: tre elementi diagonali,
tre minori 2×2 e il determinante. Nessuna radice. -/
def Pos (a : Herm) : Prop :=
  0 ≤ a.d0 ∧ 0 ≤ a.d1 ∧ 0 ≤ a.d2 ∧
    a.r01 * a.r01 + a.i01 * a.i01 ≤ a.d0 * a.d1 ∧
    a.r02 * a.r02 + a.i02 * a.i02 ≤ a.d0 * a.d2 ∧
    a.r12 * a.r12 + a.i12 * a.i12 ≤ a.d1 * a.d2 ∧
    0 ≤ det a

private theorem quad01 (a : Herm) (x1 y1 x2 y2 : Rat) :
    quad a ⟨x1, y1, x2, y2, 0, 0⟩ = form a.d0 a.d1 a.r01 a.i01 x1 y1 x2 y2 := by
  simp only [quad, form]
  grind

private theorem quad02 (a : Herm) (x1 y1 x2 y2 : Rat) :
    quad a ⟨x1, y1, 0, 0, x2, y2⟩ = form a.d0 a.d2 a.r02 a.i02 x1 y1 x2 y2 := by
  simp only [quad, form]
  grind

private theorem quad12 (a : Herm) (x1 y1 x2 y2 : Rat) :
    quad a ⟨0, 0, x1, y1, x2, y2⟩ = form a.d1 a.d2 a.r12 a.i12 x1 y1 x2 y2 := by
  simp only [quad, form]
  grind

/-- I sei minori di ordine uno e due di una matrice semidefinita positiva. -/
theorem psd_minors {a : Herm} (h : Psd a) :
    0 ≤ a.d0 ∧ 0 ≤ a.d1 ∧ 0 ≤ a.d2 ∧
      a.r01 * a.r01 + a.i01 * a.i01 ≤ a.d0 * a.d1 ∧
      a.r02 * a.r02 + a.i02 * a.i02 ≤ a.d0 * a.d2 ∧
      a.r12 * a.r12 + a.i12 * a.i12 ≤ a.d1 * a.d2 := by
  obtain ⟨h0, h1, m01⟩ := form_minors (fun x1 y1 x2 y2 => quad01 a x1 y1 x2 y2 ▸ h _)
  obtain ⟨_, h2, m02⟩ := form_minors (fun x1 y1 x2 y2 => quad02 a x1 y1 x2 y2 ▸ h _)
  obtain ⟨_, _, m12⟩ := form_minors (fun x1 y1 x2 y2 => quad12 a x1 y1 x2 y2 ▸ h _)
  exact ⟨h0, h1, h2, m01, m02, m12⟩

/-- Complemento di Schur rispetto a `d0`: `d0 ⟨v, A v⟩` è un modulo quadro
più la forma 2×2 di `S = d0 A₁₂ − a a*`. -/
private theorem schur (a : Herm) (v : Vec) :
    a.d0 * quad a v
      = (a.d0 * v.x0 + (a.r01 * v.x1 - a.i01 * v.y1) + (a.r02 * v.x2 - a.i02 * v.y2))
          * (a.d0 * v.x0 + (a.r01 * v.x1 - a.i01 * v.y1) + (a.r02 * v.x2 - a.i02 * v.y2))
        + (a.d0 * v.y0 + (a.r01 * v.y1 + a.i01 * v.x1) + (a.r02 * v.y2 + a.i02 * v.x2))
          * (a.d0 * v.y0 + (a.r01 * v.y1 + a.i01 * v.x1) + (a.r02 * v.y2 + a.i02 * v.x2))
        + form (a.d0 * a.d1 - (a.r01 * a.r01 + a.i01 * a.i01))
            (a.d0 * a.d2 - (a.r02 * a.r02 + a.i02 * a.i02))
            (a.d0 * a.r12 - (a.r01 * a.r02 + a.i01 * a.i02))
            (a.d0 * a.i12 - (a.r01 * a.i02 - a.i01 * a.r02)) v.x1 v.y1 v.x2 v.y2 := by
  simp only [quad, form]
  grind

/-- Il determinante del complemento di Schur è `d0 · det`. -/
private theorem schur_det (a : Herm) :
    (a.d0 * a.d1 - (a.r01 * a.r01 + a.i01 * a.i01))
        * (a.d0 * a.d2 - (a.r02 * a.r02 + a.i02 * a.i02))
      - ((a.d0 * a.r12 - (a.r01 * a.r02 + a.i01 * a.i02))
          * (a.d0 * a.r12 - (a.r01 * a.r02 + a.i01 * a.i02))
        + (a.d0 * a.i12 - (a.r01 * a.i02 - a.i01 * a.r02))
          * (a.d0 * a.i12 - (a.r01 * a.i02 - a.i01 * a.r02)))
      = a.d0 * det a := by
  simp only [det]
  grind

/-- Una matrice semidefinita positiva ha i sette minori principali non
negativi. -/
theorem psd_pos {a : Herm} (h : Psd a) : Pos a := by
  obtain ⟨h0, h1, h2, m01, m02, m12⟩ := psd_minors h
  refine ⟨h0, h1, h2, m01, m02, m12, ?_⟩
  rcases pos_or_zero h0 with pp | pz
  · generalize hu : a.d0⁻¹ = u
    have hus : a.d0 * u = 1 := hu ▸ Rat.mul_inv_cancel _ (Rat.ne_of_gt pp)
    have s : ∀ x1 y1 x2 y2, 0 ≤ form (a.d0 * a.d1 - (a.r01 * a.r01 + a.i01 * a.i01))
        (a.d0 * a.d2 - (a.r02 * a.r02 + a.i02 * a.i02))
        (a.d0 * a.r12 - (a.r01 * a.r02 + a.i01 * a.i02))
        (a.d0 * a.i12 - (a.r01 * a.i02 - a.i01 * a.r02)) x1 y1 x2 y2 := by
      intro x1 y1 x2 y2
      have q := Rat.mul_nonneg h0 (h ⟨-(u * ((a.r01 * x1 - a.i01 * y1) + (a.r02 * x2 - a.i02 * y2))),
        -(u * ((a.r01 * y1 + a.i01 * x1) + (a.r02 * y2 + a.i02 * x2))), x1, y1, x2, y2⟩)
      rw [schur] at q
      have e1 : ∀ t : Rat, a.d0 * -(u * t) + t = 0 := by
        intro t
        have := congrArg (fun w => w * t) hus
        grind
      have z1 := e1 ((a.r01 * x1 - a.i01 * y1) + (a.r02 * x2 - a.i02 * y2))
      have z2 := e1 ((a.r01 * y1 + a.i01 * x1) + (a.r02 * y2 + a.i02 * x2))
      simp only [Rat.add_assoc] at q z1 z2
      rw [z1, z2] at q
      grind
    obtain ⟨_, _, d⟩ := form_minors s
    have e := schur_det a
    exact nonneg_of_mul pp (by grind)
  · have z1 := off_zero pz m01
    have z2 := off_zero pz m02
    simp only [det, pz, z1.1, z1.2, z2.1, z2.2]
    grind

/-- Viceversa: sette minori principali non negativi danno una matrice
semidefinita positiva. -/
theorem pos_psd {a : Herm} (h : Pos a) : Psd a := by
  obtain ⟨h0, h1, h2, m01, m02, m12, hd⟩ := h
  intro v
  rcases pos_or_zero h0 with pp | pz
  · apply nonneg_of_mul pp
    rw [schur]
    have e := schur_det a
    have dd := Rat.mul_nonneg h0 hd
    have f := form_nonneg (p := a.d0 * a.d1 - (a.r01 * a.r01 + a.i01 * a.i01))
      (q := a.d0 * a.d2 - (a.r02 * a.r02 + a.i02 * a.i02))
      (r := a.d0 * a.r12 - (a.r01 * a.r02 + a.i01 * a.i02))
      (i := a.d0 * a.i12 - (a.r01 * a.i02 - a.i01 * a.r02)) (by grind) (by grind) (by grind)
      v.x1 v.y1 v.x2 v.y2
    have s1 := sq_nonneg
      (a.d0 * v.x0 + (a.r01 * v.x1 - a.i01 * v.y1) + (a.r02 * v.x2 - a.i02 * v.y2))
    have s2 := sq_nonneg
      (a.d0 * v.y0 + (a.r01 * v.y1 + a.i01 * v.x1) + (a.r02 * v.y2 + a.i02 * v.x2))
    grind
  · have z1 := off_zero pz m01
    have z2 := off_zero pz m02
    have f := form_nonneg h1 h2 m12 v.x1 v.y1 v.x2 v.y2
    simp only [form] at f
    simp only [quad, pz, z1.1, z1.2, z2.1, z2.2]
    grind

/-- Criterio senza radici: semidefinita positiva sui vettori razionali se e
solo se i sette minori principali sono non negativi. -/
theorem psd_iff (a : Herm) : Psd a ↔ Pos a :=
  ⟨psd_pos, pos_psd⟩

/-- `Tr(ρ E) ≥ 0` se `ρ` ha i minori non negativi ed `E` è semidefinita
positiva. È la decomposizione `d0 ρ = |w⟩⟨w| + S` con `w` la prima colonna. -/
theorem tr_nonneg {rho a : Herm} (h : Pos rho) (ha : Psd a) : 0 ≤ tr rho a := by
  obtain ⟨h0, h1, h2, m01, m02, m12, hd⟩ := h
  obtain ⟨a0, a1, a2, _, _, n12⟩ := psd_minors ha
  rcases pos_or_zero h0 with pp | pz
  · apply nonneg_of_mul pp
    have w := ha ⟨rho.d0, 0, rho.r01, -rho.i01, rho.r02, -rho.i02⟩
    have e := schur_det rho
    have dd := Rat.mul_nonneg h0 hd
    have t := form_trace (p := rho.d0 * rho.d1 - (rho.r01 * rho.r01 + rho.i01 * rho.i01))
      (q := rho.d0 * rho.d2 - (rho.r02 * rho.r02 + rho.i02 * rho.i02))
      (r := rho.d0 * rho.r12 - (rho.r01 * rho.r02 + rho.i01 * rho.i02))
      (i := rho.d0 * rho.i12 - (rho.r01 * rho.i02 - rho.i01 * rho.r02))
      (by grind) (by grind) (by grind) a1 a2 n12
    simp only [quad] at w
    simp only [tr]
    grind
  · have z1 := off_zero pz m01
    have z2 := off_zero pz m02
    have t := form_trace h1 h2 m12 a1 a2 n12
    simp only [tr, pz, z1.1, z1.2, z2.1, z2.2]
    grind

/-- Un effetto è semidefinito positivo. -/
theorem valid_psd {a : Herm} (ha : Valid a) : Psd a :=
  fun v => (ha v).1

/-- Un effetto è esattamente una matrice con i minori di `E` e di `I − E`
non negativi. -/
theorem valid_iff (a : Herm) : Valid a ↔ Pos a ∧ Pos (compl a) := by
  constructor
  · intro ha
    exact ⟨psd_pos (valid_psd ha), psd_pos (valid_psd (compl_valid ha))⟩
  · intro ⟨h1, h2⟩ v
    have q1 := pos_psd h1 v
    have q2 := pos_psd h2 v
    rw [quad_compl] at q2
    grind

/-- Positività: la risposta `Tr(ρ ·)` è non negativa su ogni effetto se e
solo se i sette minori principali di `ρ` sono non negativi. -/
theorem state_iff (rho : Herm) : (∀ a, Valid a → 0 ≤ tr rho a) ↔ Pos rho := by
  constructor
  · intro pos
    apply psd_pos
    intro v
    have n := norm_nonneg v
    have spos : (0 : Rat) < 1 + norm v := by grind
    have upos : 0 < (1 + norm v)⁻¹ := Rat.inv_pos.mpr spos
    have q := pos _ (ray_valid v)
    rw [tr_smul, tr_proj] at q
    exact nonneg_of_mul upos q
  · intro h a ha
    exact tr_nonneg h (valid_psd ha)

/-- Una risposta additiva e non negativa ha `ρ` con i minori non negativi. -/
theorem density_pos {f : Herm → Rat} (h : Additive f) (pos : ∀ a, Valid a → 0 ≤ f a) :
    Pos (density f) :=
  (state_iff (density f)).mp fun a ha => born h a ha ▸ pos a ha

/-- Ogni `ρ` razionale di traccia uno con i minori non negativi è
realizzata: i nove dati sono liberi quanto lo consente la positività. -/
theorem realized {rho : Herm} (h : Pos rho) (norm : rho.d0 + rho.d1 + rho.d2 = 1) :
    ∃ f : Herm → Rat, Additive f ∧ f unit = 1 ∧ (∀ a, Valid a → 0 ≤ f a) ∧
      density f = rho :=
  ⟨tr rho, tr_additive rho, by rw [tr_unit, norm], (state_iff rho).mpr h, density_tr rho⟩

/-- Lo stato massimamente misto `I/3`. -/
def mixed : Herm := ⟨1 / 3, 1 / 3, 1 / 3, 0, 0, 0, 0, 0, 0⟩
/-- `I/3` con l'elemento `(1, 2)` uguale a `i/3`. -/
def tilted : Herm := ⟨1 / 3, 1 / 3, 1 / 3, 0, 0, 0, 0, 0, 1 / 3⟩

/-- Otto calibrazioni non bastano: due risposte additive, normalizzate e non
negative coincidono su `I`, `Π₀`, `Π₁` e su cinque dei sei proiettori, e
differiscono sul sesto. -/
theorem eight_not_enough :
    ∃ f g : Herm → Rat, Additive f ∧ Additive g ∧ f unit = 1 ∧ g unit = 1 ∧
      (∀ a, Valid a → 0 ≤ f a ∧ 0 ≤ g a) ∧
      f p0 = g p0 ∧ f p1 = g p1 ∧ f x01 = g x01 ∧ f y01 = g y01 ∧ f x02 = g x02 ∧
      f y02 = g y02 ∧ f x12 = g x12 ∧ f y12 ≠ g y12 := by
  have pm : Pos mixed := by
    simp only [Pos, det, mixed]
    decide +kernel
  have pt : Pos tilted := by
    simp only [Pos, det, tilted]
    decide +kernel
  refine ⟨tr mixed, tr tilted, tr_additive _, tr_additive _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · simp only [tr, mixed, unit]
    decide +kernel
  · simp only [tr, tilted, unit]
    decide +kernel
  · intro a ha
    exact ⟨tr_nonneg pm (valid_psd ha), tr_nonneg pt (valid_psd ha)⟩
  all_goals
    simp only [tr, mixed, tilted, p0, p1, x01, y01, x02, y02, x12, y12]
    decide +kernel

/-- Lo stato puro del vettore `(1, 2i, 2)/3`. -/
def sample : Herm := ⟨1 / 9, 4 / 9, 4 / 9, 0, -(2 / 9), 2 / 9, 0, 0, 4 / 9⟩

/-- È il proiettore su quel vettore. -/
theorem sample_proj : sample = proj ⟨1 / 3, 0, 0, 2 / 3, 2 / 3, 0⟩ := by
  ext <;> simp only [sample, proj] <;> decide +kernel

/-- Le nove calibrazioni dello stato campione. -/
theorem sample_calibrations :
    tr sample unit = 1 ∧ tr sample p0 = 1 / 9 ∧ tr sample p1 = 4 / 9 ∧
      tr sample x01 = 5 / 18 ∧ tr sample y01 = 1 / 2 ∧ tr sample x02 = 1 / 2 ∧
      tr sample y02 = 5 / 18 ∧ tr sample x12 = 4 / 9 ∧ tr sample y12 = 0 := by
  simp only [tr, sample, unit, p0, p1, x01, y01, x02, y02, x12, y12]
  decide +kernel

/-- L'effetto `|w⟩⟨w|` con `w = (1, 1, 1)/3`: tutte le coordinate reali
valgono `1/9`. -/
def flat : Herm := ⟨1 / 9, 1 / 9, 1 / 9, 1 / 9, 0, 1 / 9, 0, 1 / 9, 0⟩

theorem flat_valid : Valid flat := by
  rw [valid_iff]
  simp only [Pos, det, compl, flat]
  decide +kernel

/-- Punto di regressione: ogni risposta additiva con quelle nove
calibrazioni vale `13/81` su `flat`. -/
theorem reference_point {f : Herm → Rat} (h : Additive f)
    (h1 : f unit = 1) (h2 : f p0 = 1 / 9) (h3 : f p1 = 4 / 9)
    (h4 : f x01 = 5 / 18) (h5 : f y01 = 1 / 2) (h6 : f x02 = 1 / 2)
    (h7 : f y02 = 5 / 18) (h8 : f x12 = 4 / 9) (h9 : f y12 = 0) :
    f flat = 13 / 81 ∧ density f = sample := by
  constructor
  · rw [linear h flat flat_valid, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    simp only [flat]
    decide +kernel
  · ext <;> simp only [density, sample, h1, h2, h3, h4, h5, h6, h7, h8, h9] <;>
      decide +kernel

/-- Un effetto del qubit, immerso nel blocco `{0, 1}`. -/
def embed (a : EffectsGeneral.Herm) : Herm :=
  ⟨a.p, a.q, 0, a.re, a.im, 0, 0, 0, 0⟩

/-- La condizione con i determinanti di `Universe.EffectsGeneral.Valid` è
la positività dell'operatore sui vettori razionali. -/
theorem embed_valid (a : EffectsGeneral.Herm) :
    Valid (embed a) ↔ EffectsGeneral.Valid a := by
  have e1 : ∀ v : Vec, quad (embed a) v = form a.p a.q a.re a.im v.x0 v.y0 v.x1 v.y1 := by
    intro v
    simp only [quad, embed, form]
    grind
  have e2 : ∀ v : Vec, norm v - quad (embed a) v
      = form (1 - a.p) (1 - a.q) (-a.re) (-a.im) v.x0 v.y0 v.x1 v.y1
        + (v.x2 * v.x2 + v.y2 * v.y2) := by
    intro v
    simp only [quad, embed, form, norm]
    grind
  constructor
  · intro h
    obtain ⟨p0, q0, d0⟩ := form_minors (p := a.p) (q := a.q) (r := a.re) (i := a.im)
      (fun x1 y1 x2 y2 => by
        have := (h ⟨x1, y1, x2, y2, 0, 0⟩).1
        rwa [e1] at this)
    obtain ⟨p1, q1, d1⟩ := form_minors (p := 1 - a.p) (q := 1 - a.q) (r := -a.re)
      (i := -a.im) (fun x1 y1 x2 y2 => by
        have := (h ⟨x1, y1, x2, y2, 0, 0⟩).2
        have e := e2 ⟨x1, y1, x2, y2, 0, 0⟩
        grind)
    refine ⟨p0, ?_, q0, ?_, ?_, ?_⟩ <;> grind
  · intro ⟨p0, p1, q0, q1, d0, d1⟩ v
    have f1 := form_nonneg p0 q0 d0 v.x0 v.y0 v.x1 v.y1
    have f2 := form_nonneg (p := 1 - a.p) (q := 1 - a.q) (r := -a.re) (i := -a.im)
      (by grind) (by grind) (by grind) v.x0 v.y0 v.x1 v.y1
    have := sq_nonneg v.x2
    have := sq_nonneg v.y2
    have e := e2 v
    rw [e1]
    grind

/-- Una risposta additiva sul qutrit, ristretta al blocco, è una risposta
additiva sul qubit: le quattro calibrazioni del qubit sono `Π₀ + Π₁`, `Π₀`
e i due proiettori della coppia `(0, 1)`. -/
theorem restrict_qubit {f : Herm → Rat} (h : Additive f) :
    EffectsGeneral.Additive (fun a => f (embed a)) ∧
      embed EffectsGeneral.unit = p01 ∧ embed EffectsGeneral.up = p0 ∧
      embed EffectsGeneral.xPlus = x01 ∧ embed EffectsGeneral.yPlus = y01 := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro a b ha hb hab
  have e : embed (a + b) = embed a + embed b := by
    ext <;> simp [embed] <;> grind
  show f (embed (a + b)) = f (embed a) + f (embed b)
  rw [e]
  exact h _ _ ((embed_valid a).mpr ha) ((embed_valid b).mpr hb)
    (e ▸ (embed_valid (a + b)).mpr hab)

end Universe.EffectsQutrit
