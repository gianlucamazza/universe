/-
Guadagno ignoto: uno schema a due stadi, con rischio razionale esatto.

Il guadagno è reale, `a = V z` con `|z| = 1`. Il primo stadio usa `n`
prove per asse e ne ricava una stima razionale del guadagno, `ĝ`: una
regola qualunque sugli esiti, mai nulla. Il secondo stadio usa `m` prove
fresche per asse e restituisce `ẑ = â₂ / ĝ`. Nessuno dei due stadi usa il
guadagno vero.

`shifted_risk`: scostamento e varianza. Per ogni bersaglio `b`,
`m E|â − b|² = (2 − |a|²) + m |a − b|²`.

`two_stage_risk`: il rischio esatto dello schema,
`m E|ẑ − z|² = E₁[((2 − V²) + m (V − ĝ)²) / ĝ²]`. È razionale per ogni
regola razionale. Il primo termine è il rischio a guadagno noto con `ĝ` al
posto di `V`; il secondo è l'errore sul guadagno e non scende con `m`.

`two_stage_bound` e `two_stage_tail`: con una soglia `r₀ ≤ ĝ`,
`r₀² m E|ẑ − z|² ≤ (2 − V²) + m E₁(V − ĝ)²`, e la coda di Markov.

Guadagno nullo. `zero_gain_floor`: con `V = 0` il rischio è almeno 1 per
ogni fase e ogni regola: lo schema non impara nulla, come deve.

Moduli diversi. `fixed_gain_risk`: con una regola costante `g` il rischio
è `((2 − V²)/m + (V − g)²) / g²`: a `g = V` è il rischio a guadagno noto
(`calibrated_risk`), altrimenti ha un pavimento `(V − g)²/g²` che nessun
numero di copie toglie (`wrong_gain_floor`).

Ostruzione. La regola naturale `ĝ = |â₁|` non è razionale
(`Universe.AdaptiveGain.direction_irrational`). `largest` è una regola
razionale grossolana, il massimo fra la soglia e le due componenti;
`largest_point` ne dà il rischio esatto in un punto.
-/
import Universe.AdaptiveGain

namespace Universe.TwoStageGain

open Universe.Ring Universe.JointReaders Universe.FiniteIdentifiability
open Universe.ReaderIndependence (pairs sum_pairs)
open Universe.PhaseEstimator (outcomes joint)
open Universe.UnknownGain (amplitude amplitude_unbiased amplitude_second joint_total
  joint_nonneg)
open Universe.LocalRecovery (normSq normSq_nonneg)

/-- Le coppie di parole di esiti di uno stadio. -/
def words (n : Nat) : List (List Bool × List Bool) := pairs (outcomes n) (outcomes n)

/-- `E|â − b|²` con `m` prove per asse, per un bersaglio `b` qualunque. -/
def shifted (a b : Gauss) (m : Nat) : Rat :=
  sum (words m) fun o => joint a.re a.im m o * normSq (amplitude m o - b)

/-- **Scostamento e varianza.** `m E|â − b|² = (2 − |a|²) + m |a − b|²`. -/
theorem shifted_risk (a b : Gauss) (m : Nat) (hm : (m : Rat) ≠ 0) :
    (m : Rat) * shifted a b m = (2 - normSq a) + m * normSq (a - b) := by
  have s := amplitude_second a m hm
  obtain ⟨ur, ui⟩ := amplitude_unbiased a m hm
  have t := joint_total a.re a.im m
  unfold shifted words
  rw [sum_congr _ _ (fun o => joint a.re a.im m o * normSq (amplitude m o) +
      (-2 * b.re) * (joint a.re a.im m o * (amplitude m o).re) +
      (-2 * b.im) * (joint a.re a.im m o * (amplitude m o).im) +
      normSq b * joint a.re a.im m o) (by
        intro o _
        simp only [normSq, Gauss.re_sub, Gauss.im_sub]
        grind),
    sum_add, sum_add, sum_add, sum_mul, sum_mul, sum_mul, ur, ui, t]
  generalize sum (pairs (outcomes m) (outcomes m))
    (fun o => joint a.re a.im m o * normSq (amplitude m o)) = S at s ⊢
  simp only [normSq, Gauss.re_sub, Gauss.im_sub] at s ⊢
  grind

/-! Il secondo stadio, con una stima `g` del guadagno. -/

/-- La stima della fase: la media complessa divisa per la stima del
guadagno. -/
def phase (g : Rat) (m : Nat) (o : List Bool × List Bool) : Gauss :=
  ⟨g⁻¹ * (amplitude m o).re, g⁻¹ * (amplitude m o).im⟩

/-- La coerenza `V z`. -/
def coherence (V : Rat) (z : Gauss) : Gauss := ⟨V * z.re, V * z.im⟩

/-- `E|â₂/g − z|²` a `g` fissato. -/
def second (V g : Rat) (z : Gauss) (m : Nat) : Rat :=
  sum (words m) fun o =>
    joint (coherence V z).re (coherence V z).im m o * normSq (phase g m o - z)

/-- Il rischio del secondo stadio a `g` fissato:
`m E|â₂/g − z|² = ((2 − V²) + m (V − g)²) / g²`. -/
theorem second_risk (V g : Rat) (z : Gauss) (hz : normSq z = 1) (m : Nat)
    (hm : (m : Rat) ≠ 0) (hg : g ≠ 0) :
    (m : Rat) * second V g z m = g⁻¹ * g⁻¹ * ((2 - V * V) + m * ((V - g) * (V - g))) := by
  have hi : g⁻¹ * g = 1 := Rat.inv_mul_cancel _ hg
  have h := shifted_risk (coherence V z) (coherence g z) m hm
  have e : second V g z m = g⁻¹ * g⁻¹ * shifted (coherence V z) (coherence g z) m := by
    unfold second shifted
    rw [← sum_mul]
    refine sum_congr _ _ _ fun o _ => ?_
    generalize joint (coherence V z).re (coherence V z).im m o = P
    simp only [normSq, phase, coherence, Gauss.re_sub, Gauss.im_sub]
    generalize amplitude m o = A
    generalize g⁻¹ = t at hi ⊢
    grind
  have n1 : normSq (coherence V z) = V * V := by
    simp only [normSq, coherence] at hz ⊢
    grind
  have n2 : normSq (coherence V z - coherence g z) = (V - g) * (V - g) := by
    simp only [normSq, coherence, Gauss.re_sub, Gauss.im_sub] at hz ⊢
    grind
  rw [n1, n2] at h
  rw [e, ← h]
  grind

/-- A guadagno noto, `g = V`, è il rischio di
`Universe.PhaseEstimator.phase_risk`: `m V² E|ẑ − z|² = 2 − V²`. -/
theorem calibrated_risk (V : Rat) (z : Gauss) (hz : normSq z = 1) (m : Nat)
    (hm : (m : Rat) ≠ 0) (hV : V ≠ 0) :
    (m : Rat) * (V * V) * second V V z m = 2 - V * V := by
  have h := second_risk V V z hz m hm hV
  have hi : V⁻¹ * V = 1 := Rat.inv_mul_cancel _ hV
  generalize V⁻¹ = t at hi h
  grind

/-- **Moduli diversi.** Una stima sbagliata del guadagno lascia un
pavimento che nessun numero di copie toglie: `(V − g)² ≤ g² E|ẑ − z|²`. -/
theorem wrong_gain_floor (V g : Rat) (z : Gauss) (hz : normSq z = 1) (hV : V * V ≤ 1) (m : Nat)
    (hm : (m : Rat) ≠ 0) (hg : g ≠ 0) :
    (V - g) * (V - g) ≤ g * g * second V g z m := by
  have h := second_risk V g z hz m hm hg
  have hi : g⁻¹ * g = 1 := Rat.inv_mul_cancel _ hg
  have mpos : 0 < (m : Rat) := by
    have : (0 : Rat) ≤ (m : Rat) := Rat.natCast_nonneg
    grind
  have k : (m : Rat) * (g * g * second V g z m) = (2 - V * V) + m * ((V - g) * (V - g)) := by
    generalize g⁻¹ = t at hi h
    grind
  have l : (m : Rat) * ((V - g) * (V - g)) ≤ m * (g * g * second V g z m) := by grind
  exact Rat.le_of_mul_le_mul_left l mpos

/-! Lo schema a due stadi. -/

/-- Il rischio dello schema: il primo stadio, `n` prove per asse, sceglie
`ĝ`; il secondo, `m` prove per asse, restituisce `â₂ / ĝ`. -/
def risk (V : Rat) (z : Gauss) (rule : List Bool × List Bool → Rat) (n m : Nat) : Rat :=
  sum (words n) fun o =>
    joint (coherence V z).re (coherence V z).im n o * second V (rule o) z m

/-- **Rischio esatto dello schema a due stadi.**
`m E|ẑ − z|² = E₁[((2 − V²) + m (V − ĝ)²) / ĝ²]`, per ogni regola
razionale mai nulla. -/
theorem two_stage_risk (V : Rat) (z : Gauss) (hz : normSq z = 1)
    (rule : List Bool × List Bool → Rat) (n m : Nat) (hm : (m : Rat) ≠ 0)
    (hr : ∀ o ∈ words n, rule o ≠ 0) :
    (m : Rat) * risk V z rule n m =
      sum (words n) fun o => joint (coherence V z).re (coherence V z).im n o *
        ((rule o)⁻¹ * (rule o)⁻¹ * ((2 - V * V) + m * ((V - rule o) * (V - rule o)))) := by
  unfold risk
  rw [← sum_mul]
  refine sum_congr _ _ _ fun o ho => ?_
  rw [← second_risk V (rule o) z hz m hm (hr o ho)]
  grind

/-- L'errore quadratico medio della stima del guadagno nel primo stadio. -/
def gainError (V : Rat) (z : Gauss) (rule : List Bool × List Bool → Rat) (n : Nat) : Rat :=
  sum (words n) fun o =>
    joint (coherence V z).re (coherence V z).im n o * ((V - rule o) * (V - rule o))

private theorem coherence_norm (V : Rat) (z : Gauss) (hz : normSq z = 1) (hV : V * V ≤ 1) :
    normSq (coherence V z) ≤ 1 := by
  simp only [normSq, coherence] at hz ⊢
  have e : V * z.re * (V * z.re) + V * z.im * (V * z.im) =
      V * V * (z.re * z.re + z.im * z.im) := by grind
  rw [e, hz]
  grind

private theorem inv_sq_le (r0 g : Rat) (h0 : 0 < r0) (h : r0 ≤ g) :
    r0 * r0 * (g⁻¹ * g⁻¹) ≤ 1 := by
  have gpos : 0 < g := by grind
  have hi : g⁻¹ * g = 1 := Rat.inv_mul_cancel _ (by grind)
  have ipos : 0 < g⁻¹ := Rat.inv_pos.mpr gpos
  have a : r0 * g⁻¹ ≤ 1 := by
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt ipos)
    grind
  have b : 0 ≤ r0 * g⁻¹ := Rat.mul_nonneg (Rat.le_of_lt h0) (Rat.le_of_lt ipos)
  have c := Rat.mul_le_mul_of_nonneg_left a b
  grind

/-- **Limite con una soglia sul guadagno stimato.** Se `r₀ ≤ ĝ` con
`r₀ > 0`, allora `r₀² m E|ẑ − z|² ≤ (2 − V²) + m E₁(V − ĝ)²`. -/
theorem two_stage_bound (V : Rat) (z : Gauss) (hz : normSq z = 1) (hV : V * V ≤ 1)
    (rule : List Bool × List Bool → Rat) (r0 : Rat) (h0 : 0 < r0) (n m : Nat)
    (hm : (m : Rat) ≠ 0) (hr : ∀ o ∈ words n, r0 ≤ rule o) :
    r0 * r0 * ((m : Rat) * risk V z rule n m) ≤ (2 - V * V) + m * gainError V z rule n := by
  have t := joint_total (coherence V z).re (coherence V z).im n
  rw [two_stage_risk V z hz rule n m hm fun o ho => by have := hr o ho; grind]
  have e : (sum (words n) fun o => joint (coherence V z).re (coherence V z).im n o *
        ((2 - V * V) + m * ((V - rule o) * (V - rule o)))) =
      (2 - V * V) + m * gainError V z rule n := by
    unfold gainError words
    rw [sum_congr _ (fun o => joint (coherence V z).re (coherence V z).im n o *
        ((2 - V * V) + m * ((V - rule o) * (V - rule o))))
      (fun o => (2 - V * V) * joint (coherence V z).re (coherence V z).im n o +
        m * (joint (coherence V z).re (coherence V z).im n o * ((V - rule o) * (V - rule o))))
      (fun o _ => by grind), sum_add, sum_mul, sum_mul, t]
    grind
  rw [← e, ← sum_mul]
  refine sum_le _ _ _ fun o ho => ?_
  have p := joint_nonneg (coherence V z) (coherence_norm V z hz hV) n o
  have i := inv_sq_le r0 (rule o) h0 (hr o ho)
  have q : 0 ≤ (2 - V * V) + m * ((V - rule o) * (V - rule o)) := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg : (0 : Rat) ≤ (m : Rat)) (sq_nonneg (V - rule o))
    grind
  generalize (rule o)⁻¹ = u at i ⊢
  generalize (2 - V * V) + m * ((V - rule o) * (V - rule o)) = Q at q ⊢
  generalize joint (coherence V z).re (coherence V z).im n o = P at p ⊢
  have k := Rat.mul_le_mul_of_nonneg_right i (Rat.mul_nonneg p q)
  grind

/-- La probabilità che l'errore quadratico della fase superi `δ²`. -/
def tail (V : Rat) (z : Gauss) (rule : List Bool × List Bool → Rat) (n m : Nat) (δ2 : Rat) : Rat :=
  sum (words n) fun o =>
    joint (coherence V z).re (coherence V z).im n o * sum (words m) fun o' =>
      if δ2 ≤ normSq (phase (rule o) m o' - z) then
        joint (coherence V z).re (coherence V z).im m o' else 0

/-- Markov sullo schema: `δ² P(|ẑ − z|² ≥ δ²) ≤ E|ẑ − z|²`. -/
theorem tail_risk (V : Rat) (z : Gauss) (hz : normSq z = 1) (hV : V * V ≤ 1)
    (rule : List Bool × List Bool → Rat) (n m : Nat) (δ2 : Rat) :
    δ2 * tail V z rule n m δ2 ≤ risk V z rule n m := by
  have c := coherence_norm V z hz hV
  unfold tail risk
  rw [← sum_mul]
  refine sum_le _ _ _ fun o _ => ?_
  have p := joint_nonneg (coherence V z) c n o
  have inner : δ2 * (sum (words m) fun o' =>
      if δ2 ≤ normSq (phase (rule o) m o' - z) then
        joint (coherence V z).re (coherence V z).im m o' else 0) ≤ second V (rule o) z m := by
    unfold second
    rw [← sum_mul]
    refine sum_le _ _ _ fun o' _ => ?_
    have p' := joint_nonneg (coherence V z) c m o'
    split
    · rename_i hδ
      have := Rat.mul_le_mul_of_nonneg_right hδ p'
      grind
    · have := Rat.mul_nonneg p' (normSq_nonneg (phase (rule o) m o' - z))
      grind
  have k := Rat.mul_le_mul_of_nonneg_left inner p
  grind

/-- **Coda dello schema a due stadi.** Con `r₀ ≤ ĝ`,
`r₀² m δ² P(|ẑ − z|² ≥ δ²) ≤ (2 − V²) + m E₁(V − ĝ)²`. -/
theorem two_stage_tail (V : Rat) (z : Gauss) (hz : normSq z = 1) (hV : V * V ≤ 1)
    (rule : List Bool × List Bool → Rat) (r0 : Rat) (h0 : 0 < r0) (n m : Nat)
    (hm : (m : Rat) ≠ 0) (hr : ∀ o ∈ words n, r0 ≤ rule o) (δ2 : Rat) :
    r0 * r0 * ((m : Rat) * (δ2 * tail V z rule n m δ2)) ≤
      (2 - V * V) + m * gainError V z rule n := by
  have b := two_stage_bound V z hz hV rule r0 h0 n m hm hr
  have t := tail_risk V z hz hV rule n m δ2
  have k := Rat.mul_le_mul_of_nonneg_left t
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt h0) (Rat.le_of_lt h0))
      (Rat.natCast_nonneg : (0 : Rat) ≤ (m : Rat)))
  grind

/-! Guadagno nullo e regole costanti. -/

/-- **Guadagno nullo.** Con `V = 0` il rischio è almeno 1 per ogni fase e
ogni regola mai nulla: quanto restituire sempre zero. -/
theorem zero_gain_floor (z : Gauss) (hz : normSq z = 1) (rule : List Bool × List Bool → Rat)
    (n m : Nat) (hm : (m : Rat) ≠ 0) (hr : ∀ o ∈ words n, rule o ≠ 0) :
    1 ≤ risk 0 z rule n m := by
  have t := joint_total (coherence 0 z).re (coherence 0 z).im n
  have h := two_stage_risk 0 z hz rule n m hm hr
  have c : normSq (coherence 0 z) ≤ 1 := coherence_norm 0 z hz (by decide +kernel)
  have mpos : 0 < (m : Rat) := by
    have : (0 : Rat) ≤ (m : Rat) := Rat.natCast_nonneg
    grind
  have low : (m : Rat) * 1 ≤ m * risk 0 z rule n m := by
    have e1 : (m : Rat) * 1 =
        sum (words n) fun o => m * joint (coherence 0 z).re (coherence 0 z).im n o := by
      rw [sum_mul]
      unfold words
      rw [t]
    rw [h, e1]
    refine sum_le _ _ _ fun o ho => ?_
    have p := joint_nonneg (coherence 0 z) c n o
    have hi : (rule o)⁻¹ * rule o = 1 := Rat.inv_mul_cancel _ (hr o ho)
    generalize (rule o)⁻¹ = u at hi ⊢
    have e : u * u * (2 - 0 * 0 + m * ((0 - rule o) * (0 - rule o))) = 2 * (u * u) + m := by
      have : u * u * (rule o * rule o) = 1 := by grind
      grind
    rw [e]
    have := Rat.mul_nonneg p (sq_nonneg u)
    grind
  exact Rat.le_of_mul_le_mul_left low mpos

/-- **Regola costante.** Se il primo stadio restituisce sempre `g`, il
rischio dello schema è quello del secondo stadio. -/
theorem fixed_gain_risk (V g : Rat) (z : Gauss) (n m : Nat) :
    risk V z (fun _ => g) n m = second V g z m := by
  have t := joint_total (coherence V z).re (coherence V z).im n
  unfold risk words
  rw [sum_congr _ _ (fun o => second V g z m * joint (coherence V z).re (coherence V z).im n o)
    (fun o _ => Rat.mul_comm _ _), sum_mul, t, Rat.mul_one]

/-- Punto di controllo, moduli diversi: guadagno vero `3/5`, creduto `1`.
Il rischio è `41/(25 m) + 4/25`: il pavimento `4/25` resta per ogni `m`. -/
theorem wrong_gain_point (m : Nat) (hm : (m : Rat) ≠ 0) :
    (m : Rat) * second (3/5) 1 1 m = 41/25 + m * (4/25) := by
  rw [second_risk (3/5) 1 1 (by decide +kernel) m hm (by decide +kernel)]
  have e : (1 : Rat)⁻¹ = 1 := by decide +kernel
  rw [e]
  grind

/-! Una regola razionale. -/

/-- Valore assoluto razionale. -/
def absR (x : Rat) : Rat := if 0 ≤ x then x else -x

/-- Una regola razionale grossolana: il massimo fra la soglia `r₀` e i
moduli delle due componenti della stima. Sta fra `V/√2` e `V` quando la
stima è esatta: non è una stima consistente di `V`. -/
def largest (r0 : Rat) (n : Nat) (o : List Bool × List Bool) : Rat :=
  let x := absR (amplitude n o).re
  let y := absR (amplitude n o).im
  let t := if x ≤ y then y else x
  if t ≤ r0 then r0 else t

theorem largest_floor (r0 : Rat) (n : Nat) (o : List Bool × List Bool) : r0 ≤ largest r0 n o := by
  unfold largest
  simp only
  split <;> grind

/-- Punto di controllo dello schema: `a = 3/5`, soglia `1/2`, due prove
per asse nel primo stadio. Il rischio esatto con `m` prove per asse nel
secondo stadio è `m E|ẑ − z|² = 1517/625 + m · 88/625`. -/
theorem largest_point (m : Nat) (hm : (m : Rat) ≠ 0) :
    (m : Rat) * risk (3/5) 1 (largest (1/2) 2) 2 m = 1517/625 + m * (88/625) := by
  rw [two_stage_risk (3/5) 1 (by decide +kernel) _ 2 m hm fun o _ => by
    have := largest_floor (1/2) 2 o
    grind]
  have A : (sum (words 2) fun o => joint (coherence (3/5) 1).re (coherence (3/5) 1).im 2 o *
      ((largest (1/2) 2 o)⁻¹ * (largest (1/2) 2 o)⁻¹)) = 37/25 := by decide +kernel
  have B : (sum (words 2) fun o => joint (coherence (3/5) 1).re (coherence (3/5) 1).im 2 o *
      ((largest (1/2) 2 o)⁻¹ * (largest (1/2) 2 o)⁻¹ *
        ((3/5 - largest (1/2) 2 o) * (3/5 - largest (1/2) 2 o)))) = 88/625 := by decide +kernel
  rw [sum_congr _ _ (fun o => (2 - 3/5 * (3/5)) *
      (joint (coherence (3/5) 1).re (coherence (3/5) 1).im 2 o *
        ((largest (1/2) 2 o)⁻¹ * (largest (1/2) 2 o)⁻¹)) +
      m * (joint (coherence (3/5) 1).re (coherence (3/5) 1).im 2 o *
        ((largest (1/2) 2 o)⁻¹ * (largest (1/2) 2 o)⁻¹ *
          ((3/5 - largest (1/2) 2 o) * (3/5 - largest (1/2) 2 o))))) (fun o _ => by grind),
    sum_add, sum_mul, sum_mul, A, B]
  grind

end Universe.TwoStageGain
