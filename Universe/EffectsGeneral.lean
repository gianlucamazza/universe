/-
Effetti razionali di un qubit, anche non diagonali. Un effetto è una
matrice hermitiana `[[p, c], [conj c, q]]` su `ℚ(i)` con `0 ≤ E ≤ I`.
L'additività è richiesta solo se la somma rimane un effetto. Quattro
calibrazioni, su `I`, `Π₀`, `(I + X)/2` e `(I + Y)/2`, determinano la
risposta su ogni effetto (`linear`, `unique`). Non servono né continuità
né positività: gli scalari sono razionali. Con positività e
normalizzazione i dati di calibrazione sono esattamente i vettori di
Bloch razionali di norma al più uno (`bloch_ball`, `realized`).
-/
import Universe.Effects
import Universe.Ring

namespace Universe.EffectsGeneral

open Universe.Ring (Gauss)

/-- La matrice hermitiana `[[p, re + i·im], [re − i·im, q]]`. -/
@[ext]
structure Herm where
  p : Rat
  q : Rat
  re : Rat
  im : Rat

instance : Add Herm where
  add a b := ⟨a.p + b.p, a.q + b.q, a.re + b.re, a.im + b.im⟩

@[simp] theorem add_p (a b : Herm) : (a + b).p = a.p + b.p := rfl
@[simp] theorem add_q (a b : Herm) : (a + b).q = a.q + b.q := rfl
@[simp] theorem add_re (a b : Herm) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : Herm) : (a + b).im = a.im + b.im := rfl

/-- Multiplo razionale. -/
def smul (s : Rat) (a : Herm) : Herm :=
  ⟨s * a.p, s * a.q, s * a.re, s * a.im⟩

/-- L'elemento fuori diagonale come razionale di Gauss. -/
def offDiag (a : Herm) : Gauss :=
  ⟨a.re, a.im⟩

/-- `0 ≤ E ≤ I`: diagonale in `[0, 1]`, determinanti di `E` e di `I − E`
non negativi. -/
def Valid (a : Herm) : Prop :=
  0 ≤ a.p ∧ a.p ≤ 1 ∧ 0 ≤ a.q ∧ a.q ≤ 1 ∧
    a.re * a.re + a.im * a.im ≤ a.p * a.q ∧
    a.re * a.re + a.im * a.im ≤ (1 - a.p) * (1 - a.q)

/-- La stessa condizione con il modulo quadro di `ℚ(i)`. -/
theorem valid_iff_normSq (a : Herm) :
    Valid a ↔ 0 ≤ a.p ∧ a.p ≤ 1 ∧ 0 ≤ a.q ∧ a.q ≤ 1 ∧
      Gauss.normSq (offDiag a) ≤ a.p * a.q ∧
      Gauss.normSq (offDiag a) ≤ (1 - a.p) * (1 - a.q) :=
  Iff.rfl

/-- Additività solo sulle somme che restano effetti. -/
def Additive (f : Herm → Rat) : Prop :=
  ∀ a b, Valid a → Valid b → Valid (a + b) → f (a + b) = f a + f b

/-- L'identità. -/
def unit : Herm := ⟨1, 1, 0, 0⟩
/-- `Π₀ = diag(1, 0)`. -/
def up : Herm := ⟨1, 0, 0, 0⟩
/-- `(I + X)/2`. -/
def xPlus : Herm := ⟨1 / 2, 1 / 2, 1 / 2, 0⟩
/-- `(I + Y)/2`: fuori diagonale `−i/2`. -/
def yPlus : Herm := ⟨1 / 2, 1 / 2, 0, -(1 / 2)⟩

theorem unit_valid : Valid unit := by
  unfold Valid unit
  decide +kernel
theorem up_valid : Valid up := by
  unfold Valid up
  decide +kernel
theorem xPlus_valid : Valid xPlus := by
  unfold Valid xPlus
  decide +kernel
theorem yPlus_valid : Valid yPlus := by
  unfold Valid yPlus
  decide +kernel

private theorem le_of_sq_le {w m : Rat} (hm : 0 ≤ m) (h : w * w ≤ m * m) : w ≤ m := by
  apply Rat.not_lt.mp
  intro hlt
  have := Rat.mul_pos (show 0 < w - m by grind) (show 0 < w + m by grind)
  grind

private theorem sq_nonneg (w : Rat) : 0 ≤ w * w := by
  rcases (Rat.le_total : (0 : Rat) ≤ w ∨ w ≤ 0) with s | s
  · exact Rat.mul_nonneg s s
  · have := Rat.mul_nonneg (show 0 ≤ -w by grind) (show 0 ≤ -w by grind)
    grind

/-- Un multiplo `s E` con `0 ≤ s ≤ 1` è ancora un effetto. -/
theorem smul_valid {a : Herm} (ha : Valid a) {s : Rat} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Valid (smul s a) := by
  obtain ⟨p0, p1, q0, q1, d0, d1⟩ := ha
  have ss := Rat.mul_nonneg h0 h0
  have a1 := Rat.mul_nonneg h0 p0
  have a2 := Rat.mul_nonneg h0 q0
  have a3 := Rat.mul_nonneg (show 0 ≤ 1 - s by grind) p0
  have a4 := Rat.mul_nonneg (show 0 ≤ 1 - s by grind) q0
  have a5 := Rat.mul_nonneg ss (show 0 ≤ a.p * a.q - (a.re * a.re + a.im * a.im) by grind)
  have a6 := Rat.mul_nonneg ss
    (show 0 ≤ (1 - a.p) * (1 - a.q) - (a.re * a.re + a.im * a.im) by grind)
  have a7 := Rat.mul_nonneg (show 0 ≤ 1 - s by grind) (show 0 ≤ 1 - s by grind)
  have a8 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 1 - s by grind) h0)
    (show 0 ≤ 1 - a.p by grind)
  have a9 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 1 - s by grind) h0)
    (show 0 ≤ 1 - a.q by grind)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [smul] <;> grind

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

/-- Gli effetti diagonali ricadono in `Universe.Effects`. -/
theorem restrict_diagonal {f : Herm → Rat} (h : Additive f) :
    Effects.EffectAdditive (fun x y => f ⟨x, y, 0, 0⟩) := by
  intro x y u v hx hy hu hv hxu hyv
  have valid : ∀ s t : Rat, Effects.Valid s → Effects.Valid t → Valid ⟨s, t, 0, 0⟩ := by
    intro s t hs ht
    have := Rat.mul_nonneg hs.1 ht.1
    have := Rat.mul_nonneg (show 0 ≤ 1 - s by grind [Effects.Valid])
      (show 0 ≤ 1 - t by grind [Effects.Valid])
    refine ⟨hs.1, hs.2, ht.1, ht.2, ?_, ?_⟩ <;> grind
  have e : (⟨x, y, 0, 0⟩ : Herm) + ⟨u, v, 0, 0⟩ = ⟨x + u, y + v, 0, 0⟩ := by
    ext <;> simp <;> grind
  have s := h ⟨x, y, 0, 0⟩ ⟨u, v, 0, 0⟩ (valid x y hx hy) (valid u v hu hv)
    (e ▸ valid _ _ hxu hyv)
  rw [e] at s
  exact s

/-- Il caso diagonale, come in `Universe.Effects.diagonal`. -/
theorem diagonal {f : Herm → Rat} (h : Additive f) (x y : Rat)
    (hx : Effects.Valid x) (hy : Effects.Valid y) :
    f ⟨x, y, 0, 0⟩ = x * f up + y * (f unit - f up) := by
  have d := Effects.diagonal _ (restrict_diagonal h) x y hx hy
  have down : Valid ⟨0, 1, 0, 0⟩ := by
    unfold Valid
    decide +kernel
  have s := h up ⟨0, 1, 0, 0⟩ up_valid down (by
    unfold Valid up
    decide +kernel)
  have e : up + ⟨0, 1, 0, 0⟩ = unit := by
    ext <;> simp [up, unit] <;> grind
  rw [e] at s
  simp only [up] at d s ⊢
  grind

/-- Si stacca la parte lungo `X`: costa `re · (2 f((I+X)/2) − f(I))`. -/
theorem peel {f : Herm → Rat} (h : Additive f) (a : Herm) (ha : Valid a) :
    f a = f ⟨a.p, a.q, 0, a.im⟩ + a.re * (2 * f xPlus - f unit) := by
  have ha' := ha
  obtain ⟨p0, p1, q0, q1, d0, d1⟩ := ha'
  have rr := sq_nonneg a.re
  have ii := sq_nonneg a.im
  have pq := Rat.mul_nonneg p0 q0
  have pq1 := Rat.mul_nonneg p0 (show 0 ≤ 1 - a.q by grind)
  have hb : Valid ⟨a.p, a.q, 0, a.im⟩ := by
    refine ⟨p0, p1, q0, q1, ?_, ?_⟩ <;> grind
  have quarter : (0 : Rat) ≤ 1 / 4 ∧ (1 : Rat) / 4 ≤ 1 := by decide +kernel
  have fa := homogeneous h ha quarter.1 quarter.2
  have fb := homogeneous h hb quarter.1 quarter.2
  -- `t = |re|` sta in `[0, 1]`; `r` è il fuori diagonale reale della somma.
  have key : ∀ t r : Rat, 0 ≤ t → t * t = a.re * a.re → 16 * (r * r) ≤ a.re * a.re →
      t ≤ 1 ∧ Valid ⟨(a.p + t) / 4, (a.q + t) / 4, r, a.im / 4⟩ := by
    intro t r t0 tt hr
    have t1 : t ≤ 1 := le_of_sq_le (by decide +kernel) (by grind)
    have tp := Rat.mul_nonneg t0 p0
    have tq := Rat.mul_nonneg t0 q0
    have c5 := Rat.mul_nonneg (show 0 ≤ 2 - a.p - t by grind) (show 0 ≤ 2 - a.q - t by grind)
    refine ⟨t1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  rcases (Rat.le_total : (0 : Rat) ≤ a.re ∨ a.re ≤ 0) with s | s
  · obtain ⟨t1, v⟩ := key a.re (a.re / 4) s rfl (by grind)
    have e1 : smul (1 / 4) a + smul (a.re / 4) unit
        = ⟨(a.p + a.re) / 4, (a.q + a.re) / 4, a.re / 4, a.im / 4⟩ := by
      ext <;> simp [smul, unit] <;> grind
    have e2 : smul (1 / 4) ⟨a.p, a.q, 0, a.im⟩ + smul (a.re / 2) xPlus
        = ⟨(a.p + a.re) / 4, (a.q + a.re) / 4, a.re / 4, a.im / 4⟩ := by
      ext <;> simp [smul, xPlus] <;> grind
    have l := h _ _ (smul_valid ha quarter.1 quarter.2)
      (smul_valid unit_valid (show 0 ≤ a.re / 4 by grind) (by grind)) (e1 ▸ v)
    have r := h _ _ (smul_valid hb quarter.1 quarter.2)
      (smul_valid xPlus_valid (show 0 ≤ a.re / 2 by grind) (by grind)) (e2 ▸ v)
    have u1 := homogeneous h unit_valid (show 0 ≤ a.re / 4 by grind) (by grind)
    have u2 := homogeneous h xPlus_valid (show 0 ≤ a.re / 2 by grind) (by grind)
    rw [e1] at l
    rw [e2] at r
    grind
  · obtain ⟨t1, v⟩ := key (-a.re) 0 (by grind) (by grind) (by grind)
    have e1 : smul (1 / 4) a + smul (-a.re / 2) xPlus
        = ⟨(a.p + -a.re) / 4, (a.q + -a.re) / 4, 0, a.im / 4⟩ := by
      ext <;> simp [smul, xPlus] <;> grind
    have e2 : smul (1 / 4) ⟨a.p, a.q, 0, a.im⟩ + smul (-a.re / 4) unit
        = ⟨(a.p + -a.re) / 4, (a.q + -a.re) / 4, 0, a.im / 4⟩ := by
      ext <;> simp [smul, unit] <;> grind
    have l := h _ _ (smul_valid ha quarter.1 quarter.2)
      (smul_valid xPlus_valid (show 0 ≤ -a.re / 2 by grind) (by grind)) (e1 ▸ v)
    have r := h _ _ (smul_valid hb quarter.1 quarter.2)
      (smul_valid unit_valid (show 0 ≤ -a.re / 4 by grind) (by grind)) (e2 ▸ v)
    have u1 := homogeneous h unit_valid (show 0 ≤ -a.re / 4 by grind) (by grind)
    have u2 := homogeneous h xPlus_valid (show 0 ≤ -a.re / 2 by grind) (by grind)
    rw [e1] at l
    rw [e2] at r
    grind

/-- La rotazione che porta `X` in `Y`: conserva effetti e somme. -/
private def turn (a : Herm) : Herm := ⟨a.p, a.q, a.im, -a.re⟩

private theorem turn_valid {a : Herm} (ha : Valid a) : Valid (turn a) := by
  obtain ⟨p0, p1, q0, q1, d0, d1⟩ := ha
  refine ⟨p0, p1, q0, q1, ?_, ?_⟩ <;> simp only [turn] <;> grind

private theorem turn_additive {f : Herm → Rat} (h : Additive f) :
    Additive (fun a => f (turn a)) := by
  intro a b ha hb hab
  have e : turn (a + b) = turn a + turn b := by
    ext <;> simp [turn] <;> grind
  show f (turn (a + b)) = f (turn a) + f (turn b)
  rw [e]
  exact h _ _ (turn_valid ha) (turn_valid hb) (e ▸ turn_valid hab)

/-- La risposta è lineare nelle quattro coordinate, con coefficienti letti
dalle quattro calibrazioni. Non si usano positività né normalizzazione. -/
theorem linear {f : Herm → Rat} (h : Additive f) (a : Herm) (ha : Valid a) :
    f a = a.p * f up + a.q * (f unit - f up)
      + a.re * (2 * f xPlus - f unit) - a.im * (2 * f yPlus - f unit) := by
  have ha' := ha
  obtain ⟨p0, p1, q0, q1, d0, d1⟩ := ha'
  have x := peel h a ha
  have rr := sq_nonneg a.re
  have c : Valid ⟨a.p, a.q, -a.im, 0⟩ := by
    refine ⟨p0, p1, q0, q1, ?_, ?_⟩ <;> grind
  have y := peel (turn_additive h) ⟨a.p, a.q, -a.im, 0⟩ c
  have d := diagonal h a.p a.q ⟨p0, p1⟩ ⟨q0, q1⟩
  have ex : turn xPlus = yPlus := by
    ext <;> simp [turn, xPlus, yPlus]
  have eu : turn unit = unit := by
    ext <;> simp [turn, unit]
  simp only [turn, Rat.neg_neg, Rat.neg_zero] at y
  have ex' : f ⟨xPlus.p, xPlus.q, xPlus.im, -xPlus.re⟩ = f yPlus := by
    rw [← ex, turn]
  have eu' : f ⟨unit.p, unit.q, unit.im, -unit.re⟩ = f unit := by
    conv => rhs; rw [← eu, turn]
  grind

/-- Unicità: due risposte additive che coincidono sulle quattro
calibrazioni coincidono su ogni effetto. -/
theorem unique {f g : Herm → Rat} (hf : Additive f) (hg : Additive g)
    (h1 : f unit = g unit) (h2 : f up = g up)
    (h3 : f xPlus = g xPlus) (h4 : f yPlus = g yPlus)
    (a : Herm) (ha : Valid a) : f a = g a := by
  rw [linear hf a ha, linear hg a ha, h1, h2, h3, h4]

/-- `Tr(ρ E)` con `ρ = (I + x X + y Y + z Z)/2`. -/
def response (x y z : Rat) (a : Herm) : Rat :=
  (a.p + a.q + z * (a.p - a.q)) / 2 + x * a.re - y * a.im

theorem response_additive (x y z : Rat) : Additive (response x y z) := by
  intro a b _ _ _
  simp only [response, add_p, add_q, add_re, add_im]
  grind

theorem response_unit (x y z : Rat) : response x y z unit = 1 := by
  simp [response, unit]
  grind

/-- Le calibrazioni della risposta sono il vettore di Bloch. -/
theorem response_calibrations (x y z : Rat) :
    2 * response x y z xPlus - 1 = x ∧ 2 * response x y z yPlus - 1 = y ∧
      2 * response x y z up - 1 = z := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [response, xPlus, yPlus, up] <;> grind

/-- Regola di Born sugli effetti razionali: una risposta additiva e
normalizzata è `Tr(ρ E)`, con il vettore di Bloch dato dalle calibrazioni. -/
theorem born {f : Herm → Rat} (h : Additive f) (norm : f unit = 1)
    (a : Herm) (ha : Valid a) :
    f a = response (2 * f xPlus - 1) (2 * f yPlus - 1) (2 * f up - 1) a := by
  rw [linear h a ha, norm, response]
  grind

/-- Positività: una risposta additiva, normalizzata e non negativa ha il
vettore di Bloch nella palla unitaria. -/
theorem bloch_ball {f : Herm → Rat} (h : Additive f) (norm : f unit = 1)
    (pos : ∀ a, Valid a → 0 ≤ f a) :
    (2 * f xPlus - 1) * (2 * f xPlus - 1) + (2 * f yPlus - 1) * (2 * f yPlus - 1)
      + (2 * f up - 1) * (2 * f up - 1) ≤ 1 := by
  generalize hx : 2 * f xPlus - 1 = x
  generalize hy : 2 * f yPlus - 1 = y
  generalize hz : 2 * f up - 1 = z
  have x2 := sq_nonneg x
  have y2 := sq_nonneg y
  have z2 := sq_nonneg z
  generalize hn : x * x + y * y + z * z = n
  have spos : (0 : Rat) < 1 + n := by grind
  generalize hu : (1 + n)⁻¹ = u
  have upos : 0 < u := hu ▸ Rat.inv_pos.mpr spos
  have hus : (1 + n) * u = 1 := hu ▸ Rat.mul_inv_cancel _ (Rat.ne_of_gt spos)
  have hk : u * u * n = u - u * u := by
    have := congrArg (fun w => u * w) hus
    grind
  have hk' : u * u * (x * x) + u * u * (y * y) + u * u * (z * z) = u - u * u := by
    rw [← hk, ← hn]
    grind
  have hn' : u * (x * x) + u * (y * y) + u * (z * z) = u * n := by
    rw [← hn]
    grind
  have uu := sq_nonneg u
  have uz2 := Rat.mul_nonneg uu z2
  have half := sq_nonneg (u - 1 / 2)
  have ux := Rat.mul_nonneg uu x2
  have uy := Rat.mul_nonneg uu y2
  have uz : u * z ≤ 1 / 2 ∧ -(u * z) ≤ 1 / 2 := by
    constructor
    · exact le_of_sq_le (by decide +kernel) (by grind)
    · exact le_of_sq_le (by decide +kernel) (by grind)
  have valid : Valid ⟨1 / 2 - u * z, 1 / 2 + u * z, -(u * x), u * y⟩ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  have value := born h norm _ valid
  have nonneg := pos _ valid
  rw [value, hx, hy, hz] at nonneg
  simp only [response] at nonneg
  have un : u * n ≤ 1 / 2 := by grind
  have small := Rat.mul_nonneg (Rat.le_of_lt upos) (show 0 ≤ n by grind)
  apply Rat.not_lt.mp
  intro big
  have := Rat.mul_pos (show 0 < n - 1 by grind) upos
  grind

private theorem cauchy (x y z d r i : Rat) (h : x * x + y * y + z * z ≤ 1) :
    (z * d + x * r - y * i) * (z * d + x * r - y * i) ≤ d * d + r * r + i * i := by
  have s1 := sq_nonneg (x * i + y * r)
  have s2 := sq_nonneg (z * r - x * d)
  have s3 := sq_nonneg (z * i + y * d)
  have s4 := Rat.mul_nonneg (show 0 ≤ 1 - (x * x + y * y + z * z) by grind)
    (show 0 ≤ d * d + r * r + i * i by
      have := sq_nonneg d
      have := sq_nonneg r
      have := sq_nonneg i
      grind)
  grind

/-- Viceversa: ogni vettore di Bloch razionale nella palla unitaria dà una
risposta non negativa su ogni effetto. -/
theorem response_nonneg {x y z : Rat} (ball : x * x + y * y + z * z ≤ 1)
    (a : Herm) (ha : Valid a) : 0 ≤ response x y z a := by
  obtain ⟨p0, p1, q0, q1, d0, d1⟩ := ha
  have c := cauchy x y z ((a.p - a.q) / 2) a.re a.im ball
  have b := le_of_sq_le (w := -(z * ((a.p - a.q) / 2) + x * a.re - y * a.im))
    (m := (a.p + a.q) / 2) (by grind) (by grind)
  simp only [response]
  grind

/-- I dati di calibrazione ammessi sono esattamente la palla di Bloch. -/
theorem state_iff (x y z : Rat) :
    (∀ a, Valid a → 0 ≤ response x y z a) ↔ x * x + y * y + z * z ≤ 1 := by
  constructor
  · intro pos
    have b := bloch_ball (response_additive x y z) (response_unit x y z) pos
    obtain ⟨cx, cy, cz⟩ := response_calibrations x y z
    rw [cx, cy, cz] at b
    exact b
  · intro ball a ha
    exact response_nonneg ball a ha

/-- Ogni punto della palla di Bloch razionale è realizzato: le quattro
calibrazioni sono libere quanto lo consente la positività. -/
theorem realized {x y z : Rat} (ball : x * x + y * y + z * z ≤ 1) :
    ∃ f : Herm → Rat, Additive f ∧ f unit = 1 ∧ (∀ a, Valid a → 0 ≤ f a) ∧
      2 * f xPlus - 1 = x ∧ 2 * f yPlus - 1 = y ∧ 2 * f up - 1 = z :=
  ⟨response x y z, response_additive x y z, response_unit x y z,
    response_nonneg ball, response_calibrations x y z⟩

/-- Tre calibrazioni non bastano: due risposte additive, normalizzate e non
negative coincidono su `I`, `Π₀` e `(I + X)/2` e differiscono su `(I + Y)/2`. -/
theorem three_not_enough :
    ∃ f g : Herm → Rat, Additive f ∧ Additive g ∧ f unit = 1 ∧ g unit = 1 ∧
      (∀ a, Valid a → 0 ≤ f a ∧ 0 ≤ g a) ∧
      f up = g up ∧ f xPlus = g xPlus ∧ f yPlus ≠ g yPlus := by
  refine ⟨response 0 0 0, response 0 1 0, response_additive _ _ _, response_additive _ _ _,
    response_unit _ _ _, response_unit _ _ _, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact ⟨response_nonneg (by decide +kernel) a ha, response_nonneg (by decide +kernel) a ha⟩
  · simp only [response, up]
    decide +kernel
  · simp only [response, xPlus]
    decide +kernel
  · simp only [response, yPlus]
    decide +kernel

end Universe.EffectsGeneral
