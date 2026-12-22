/-
Guadagno ignoto: che cosa si impara dalle quadrature senza calibrazione.

Dopo il recupero il sistema ha coerenza `a = g z`. Una quadratura di
direzione `c` ha media `Re(conj(c) a)`: le leggi degli esiti dipendono da
guadagno e fase solo attraverso il prodotto `a`. Una direzione sola non
fissa né la fase né la visibilità. X e Y insieme fissano `a`. Con `n` prove
per asse la media complessa `â` è non distorta e ha rischio esatto
`(2 − |a|²)/n`; `|â|²` sovrastima `|a|²` di quella stessa quantità. Il limite
necessario con costante 4 vale fra coerenze di uguale modulo e cade quando
il modulo può cambiare.
-/
import Universe.PhaseEstimator
import Universe.AdaptivePhase

namespace Universe.UnknownGain

open Universe.Ring Universe.JointReaders
open Universe.ReaderIndependence hiding outcomes
open Universe.FiniteIdentifiability
open Universe.PhaseEstimator
open Universe.AdaptivePhase (risk adaptive_samples)
open Universe.LocalRecovery (normSq normSq_nonneg normSq_eq_zero normSq_mul)

/-! La coerenza è tutto ciò che le quadrature vedono. -/

/-- Media della quadratura di direzione `c` su un sistema di coerenza `a`. -/
def quadrature (c a : Gauss) : Rat := (c.conj * a).re

/-- La media dipende da guadagno e fase solo attraverso il prodotto. -/
theorem quadrature_mean (c g z : Gauss) : mean c g z = quadrature c (g * z) := rfl

theorem quadrature_x (a : Gauss) : quadrature 1 a = a.re := by
  simp [quadrature, Gauss.conj]; grind

theorem quadrature_y (a : Gauss) : quadrature Gauss.i a = a.im := by
  simp [quadrature, Gauss.conj]; grind

/-- Cambiare insieme guadagno e fase con un'unità `u` non cambia la coerenza,
quindi nessuna legge. Un guadagno complesso ignoto nasconde la fase. -/
theorem gauge (g z u : Gauss) (hu : normSq u = 1) : (g * u.conj) * (u * z) = g * z := by
  simp only [normSq] at hu
  have e : u.im * u.im = 1 - u.re * u.re := by grind
  ext <;> simp [Gauss.conj] <;> grind

/-- Stesso modulo del guadagno, fasi opposte, stessa coerenza. -/
theorem gauge_witness :
    let g : Gauss := ⟨3/5, 0⟩
    let g' : Gauss := ⟨-3/5, 0⟩
    normSq g = normSq g' ∧ (1 : Gauss) ≠ -1 ∧ g * 1 = g' * -1 := by
  decide +kernel

/-- Con guadagno reale positivo il prodotto restituisce guadagno e fase. -/
theorem positive_gain (r s : Rat) (z w : Gauss) (hr : 0 < r) (hs : 0 < s)
    (hz : normSq z = 1) (hw : normSq w = 1)
    (h : (⟨r, 0⟩ : Gauss) * z = ⟨s, 0⟩ * w) : r = s ∧ z = w := by
  have h1 := congrArg Gauss.re h
  have h2 := congrArg Gauss.im h
  simp only [Gauss.re_mul, Gauss.im_mul] at h1 h2
  have h1 : r * z.re = s * w.re := by grind
  have h2 : r * z.im = s * w.im := by grind
  have e1 : r * z.re * (r * z.re) + r * z.im * (r * z.im) = r * r * normSq z := by
    simp only [normSq]; grind
  have e2 : s * w.re * (s * w.re) + s * w.im * (s * w.im) = s * s * normSq w := by
    simp only [normSq]; grind
  rw [h1, h2, e2, hz, hw] at e1
  have f : (s - r) * (s + r) = 0 := by grind
  have rs : r = s := by
    rcases Rat.mul_eq_zero.mp f with k | k <;> grind
  subst rs
  have r0 : r ≠ 0 := by grind
  have k1 : r * (z.re - w.re) = 0 := by grind
  have k2 : r * (z.im - w.im) = 0 := by grind
  refine ⟨rfl, Gauss.ext ?_ ?_⟩
  · rcases Rat.mul_eq_zero.mp k1 with k | k <;> grind
  · rcases Rat.mul_eq_zero.mp k2 with k | k <;> grind

/-! Una direzione sola. -/

/-- La componente della coerenza ortogonale alla direzione misurata non
entra nella media. -/
theorem hidden_component (c a : Gauss) (t : Rat) :
    quadrature c (a + c * ⟨0, t⟩) = quadrature c a := by
  simp [quadrature, Gauss.conj]; grind

/-- Quella componente cambia però il modulo: la visibilità resta libera. -/
theorem hidden_modulus (c : Quadrature) (a : Gauss) (t : Rat) :
    normSq (a + c.1 * ⟨0, t⟩) = normSq a + t * (t + 2 * (c.1.conj * a).im) := by
  obtain ⟨c, hc⟩ := c
  simp only [normSq] at hc
  have e : c.im * c.im = 1 - c.re * c.re := by grind
  have k : normSq (a + c * ⟨0, t⟩) = normSq a + t * t * (c.re * c.re + c.im * c.im) +
      2 * t * (c.re * a.im - c.im * a.re) := by
    simp [normSq]; grind
  rw [k, e]
  simp [Gauss.conj]
  grind

/-- Con una sola direzione, per ogni numero di prove la legge degli esiti
è la stessa lungo tutta la retta delle coerenze `a + i t c`. -/
theorem one_direction_law (c a : Gauss) (t : Rat) (n : Nat) (o : List Bool) :
    axisLaw (quadrature c (a + c * ⟨0, t⟩)) n o = axisLaw (quadrature c a) n o := by
  rw [hidden_component]

/-- Due coppie con guadagno reale positivo, visibilità `3/5` e `1`, fasi
diverse, e la stessa legge di X per ogni numero di prove. -/
theorem one_direction_witness :
    let g : Gauss := ⟨3/5, 0⟩
    let z : Gauss := 1
    let g' : Gauss := 1
    let z' : Gauss := ⟨3/5, 4/5⟩
    normSq z = 1 ∧ normSq z' = 1 ∧ normSq g = 9/25 ∧ normSq g' = 1 ∧ z ≠ z' ∧
      ∀ n o, axisLaw (mean 1 g z) n o = axisLaw (mean 1 g' z') n o := by
  intro g z g' z'
  have e : mean 1 g z = mean 1 g' z' := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, fun n o => by rw [e]⟩

/-! Due direzioni. -/

theorem coin_injective {a b : Rat} (h : coin a = coin b) : a = b := by
  have k := congrFun h true
  simp [coin] at k
  grind

/-- Le medie di X e Y sono le due componenti della coerenza. -/
theorem reconstruct (a : Gauss) : a = ⟨quadrature 1 a, quadrature Gauss.i a⟩ := by
  rw [quadrature_x, quadrature_y]

/-- Le leggi a una prova di X e di Y determinano la coerenza. -/
theorem two_directions (a b : Gauss) (hx : coin (quadrature 1 a) = coin (quadrature 1 b))
    (hy : coin (quadrature Gauss.i a) = coin (quadrature Gauss.i b)) : a = b := by
  have h1 := coin_injective hx
  have h2 := coin_injective hy
  rw [quadrature_x, quadrature_x] at h1
  rw [quadrature_y, quadrature_y] at h2
  exact Gauss.ext h1 h2

/-- La visibilità quadratica è la somma dei quadrati delle due medie. -/
theorem visibility_from_means (a : Gauss) :
    normSq a = quadrature 1 a * quadrature 1 a + quadrature Gauss.i a * quadrature Gauss.i a := by
  rw [quadrature_x, quadrature_y]; rfl

/-! Stima della coerenza: `n` prove di X e `n` di Y. -/

/-- La media complessa delle due quadrature. Non usa il guadagno. -/
def amplitude (n : Nat) (o : List Bool × List Bool) : Gauss :=
  ⟨score o.1 / n, score o.2 / n⟩

/-- Lo stimatore calibrato di `Universe.PhaseEstimator` è la stessa media
divisa per il guadagno. -/
theorem estimate_eq (g : Gauss) (n : Nat) (o : List Bool × List Bool) :
    estimate g n o = amplitude n o * g.conj * ⟨(normSq g)⁻¹, 0⟩ := by
  simp only [estimate, amplitude, Rat.div_def, Rat.inv_mul_rev]
  ext <;> simp [Gauss.conj] <;> grind

theorem axis_first (a : Rat) (n : Nat) :
    sum (outcomes n) (fun o => axisLaw a n o * centered a n o) = 0 := by
  have h := (moments (fun _ : Unit => a) (List.replicate n ())).2.1
  simpa [List.length_replicate, sum_const, centered, outcomes, axisLaw] using h

private theorem left (a b : Rat) (n : Nat) (F : List Bool → Rat) :
    sum (pairs (outcomes n) (outcomes n)) (fun o => joint a b n o * F o.1) =
      sum (outcomes n) (fun x => axisLaw a n x * F x) := by
  have e := sum_product (outcomes n) (outcomes n) (fun x => axisLaw a n x * F x) (axisLaw b n)
  rw [axis_total, Rat.mul_one] at e
  rw [← e, sum_pairs]
  apply sum_congr; intro x _
  apply sum_congr; intro y _
  simp only [joint]; grind

private theorem right (a b : Rat) (n : Nat) (F : List Bool → Rat) :
    sum (pairs (outcomes n) (outcomes n)) (fun o => joint a b n o * F o.2) =
      sum (outcomes n) (fun y => axisLaw b n y * F y) := by
  have e := sum_product (outcomes n) (outcomes n) (axisLaw a n) (fun y => axisLaw b n y * F y)
  rw [axis_total, Rat.one_mul] at e
  rw [← e, sum_pairs]
  apply sum_congr; intro x _
  apply sum_congr; intro y _
  simp only [joint]; grind

theorem joint_total (a b : Rat) (n : Nat) :
    sum (pairs (outcomes n) (outcomes n)) (joint a b n) = 1 := by
  have h := left a b n (fun _ => 1)
  simp only [Rat.mul_one] at h
  rw [h]
  exact axis_total a n

theorem joint_nonneg (a : Gauss) (ha : normSq a ≤ 1) (n : Nat) (o : List Bool × List Bool) :
    0 ≤ joint a.re a.im n o := by
  simp only [normSq] at ha
  have hr : a.re * a.re ≤ 1 := by have := sq_nonneg a.im; grind
  have hi : a.im * a.im ≤ 1 := by have := sq_nonneg a.re; grind
  exact Rat.mul_nonneg (run_nonneg _ (fun _ o => coin_nonneg hr o) _ _)
    (run_nonneg _ (fun _ o => coin_nonneg hi o) _ _)

private theorem scale (N i X r : Rat) (h : N * i = 1) : N * (X * i - r) = X - N * r := by
  have e : N * (X * i - r) = X * (N * i) - N * r := by grind
  rw [e, h]; grind

private theorem scale_error (a : Gauss) (n : Nat) (o : List Bool × List Bool)
    (hn : (n : Rat) ≠ 0) :
    ((n : Rat) * n) * normSq (amplitude n o - a) = signalError a.re a.im n o := by
  have hi := Rat.mul_inv_cancel _ hn
  simp only [normSq, amplitude, Gauss.re_sub, Gauss.im_sub, signalError, centered, Rat.div_def]
  have s1 := scale n (n : Rat)⁻¹ (score o.1) a.re hi
  have s2 := scale n (n : Rat)⁻¹ (score o.2) a.im hi
  rw [← s1, ← s2]
  grind

/-- La stima è non distorta, componente per componente. -/
theorem amplitude_unbiased (a : Gauss) (n : Nat) (hn : (n : Rat) ≠ 0) :
    sum (pairs (outcomes n) (outcomes n))
        (fun o => joint a.re a.im n o * (amplitude n o).re) = a.re ∧
      sum (pairs (outcomes n) (outcomes n))
        (fun o => joint a.re a.im n o * (amplitude n o).im) = a.im := by
  have hi := Rat.mul_inv_cancel _ hn
  have t := joint_total a.re a.im n
  have l := left a.re a.im n (centered a.re n)
  have r := right a.re a.im n (centered a.im n)
  rw [axis_first] at l r
  constructor
  · rw [sum_congr _ _ (fun o => (n : Rat)⁻¹ * (joint a.re a.im n o * centered a.re n o.1) +
        a.re * joint a.re a.im n o) (by
          intro o _
          have s := scale n (n : Rat)⁻¹ (score o.1) a.re hi
          simp only [amplitude, centered, Rat.div_def]
          have k : score o.1 * (n : Rat)⁻¹ =
              (n : Rat)⁻¹ * ((n : Rat) * (score o.1 * (n : Rat)⁻¹ - a.re)) +
                a.re * ((n : Rat) * (n : Rat)⁻¹) := by grind
          rw [k, s, hi]; grind),
      sum_add, sum_mul, sum_mul, l, t]
    grind
  · rw [sum_congr _ _ (fun o => (n : Rat)⁻¹ * (joint a.re a.im n o * centered a.im n o.2) +
        a.im * joint a.re a.im n o) (by
          intro o _
          have s := scale n (n : Rat)⁻¹ (score o.2) a.im hi
          simp only [amplitude, centered, Rat.div_def]
          have k : score o.2 * (n : Rat)⁻¹ =
              (n : Rat)⁻¹ * ((n : Rat) * (score o.2 * (n : Rat)⁻¹ - a.im)) +
                a.im * ((n : Rat) * (n : Rat)⁻¹) := by grind
          rw [k, s, hi]; grind),
      sum_add, sum_mul, sum_mul, r, t]
    grind

/-- Rischio quadratico della stima della coerenza `a` con `n` prove per asse. -/
def amplitudeRisk (a : Gauss) (n : Nat) : Rat :=
  sum (pairs (outcomes n) (outcomes n))
    (fun o => joint a.re a.im n o * normSq (amplitude n o - a))

private theorem cancel (N R S : Rat) (hN : N ≠ 0) (h : N * N * R = N * S) : N * R = S := by
  have k : N * (N * R - S) = 0 := by grind
  rcases Rat.mul_eq_zero.mp k with k | k <;> grind

/-- Rischio esatto senza divisioni: `n E|â − a|² = 2 − |a|²`. -/
theorem amplitude_risk_scaled (a : Gauss) (n : Nat) (hn : (n : Rat) ≠ 0) :
    (n : Rat) * amplitudeRisk a n = 2 - normSq a := by
  apply cancel n _ _ hn
  unfold amplitudeRisk
  rw [← sum_mul]
  have h := joint_second a.re a.im n
  change _ = (n : Rat) * (2 - normSq a) at h
  rw [← h]
  apply sum_congr
  intro o _
  rw [← scale_error a n o hn]
  grind

/-- Rischio esatto della stima a guadagno ignoto: `E|â − a|² = (2 − |a|²)/n`. -/
theorem amplitude_risk (a : Gauss) (n : Nat) (hn : (n : Rat) ≠ 0) :
    amplitudeRisk a n = (2 - normSq a) / n := by
  have h := amplitude_risk_scaled a n hn
  have hi := Rat.mul_inv_cancel _ hn
  rw [Rat.div_def, ← h]
  have e : (n : Rat) * amplitudeRisk a n * (n : Rat)⁻¹ =
      (n : Rat) * (n : Rat)⁻¹ * amplitudeRisk a n := by grind
  rw [e, hi, Rat.one_mul]

/-- Il rischio della fase a guadagno noto è il rischio della coerenza diviso
per `|g|²`: stessi dati, nessun fattore in più. -/
theorem phase_risk_relation (g z : Gauss) (n : Nat) (hg : normSq g ≠ 0)
    (hn : (n : Rat) ≠ 0) (hz : normSq z = 1) :
    normSq g * sum (pairs (outcomes n) (outcomes n)) (fun o =>
      joint (g * z).re (g * z).im n o * normSq (estimate g n o - z)) =
      amplitudeRisk (g * z) n := by
  have p := phase_risk_scaled g z n hg hn hz
  have q := amplitude_risk_scaled (g * z) n hn
  rw [normSq_mul, hz, Rat.mul_one] at q
  change (n : Rat) * n * normSq g * sum _ (fun o =>
    joint (g * z).re (g * z).im n o * normSq (estimate g n o - z)) = _ at p
  rw [← q] at p
  generalize sum _ (fun o =>
    joint (g * z).re (g * z).im n o * normSq (estimate g n o - z)) = S at p ⊢
  generalize amplitudeRisk (g * z) n = R at p ⊢
  have k : (n : Rat) * ((n : Rat) * (normSq g * S - R)) = 0 := by grind
  rcases Rat.mul_eq_zero.mp k with k | k
  · exact absurd k hn
  · rcases Rat.mul_eq_zero.mp k with k | k
    · exact absurd k hn
    · grind

/-- Markov sull'errore quadratico della coerenza, senza divisioni. -/
theorem amplitude_tail (a : Gauss) (ha : normSq a ≤ 1) (n : Nat) (hn : (n : Rat) ≠ 0)
    (δ2 : Rat) :
    (n : Rat) * δ2 * sum (pairs (outcomes n) (outcomes n)) (fun o =>
      if δ2 ≤ normSq (amplitude n o - a) then joint a.re a.im n o else 0) ≤
      2 - normSq a := by
  rw [← amplitude_risk_scaled a n hn]
  have bound : δ2 * sum (pairs (outcomes n) (outcomes n)) (fun o =>
        if δ2 ≤ normSq (amplitude n o - a) then joint a.re a.im n o else 0) ≤
      amplitudeRisk a n := by
    rw [← sum_mul]
    apply sum_le
    intro o _
    have p0 := joint_nonneg a ha n o
    split
    · rename_i hδ
      have := Rat.mul_le_mul_of_nonneg_right hδ p0
      grind
    · have := Rat.mul_nonneg p0 (normSq_nonneg (amplitude n o - a))
      grind
  have := Rat.mul_le_mul_of_nonneg_left bound (show 0 ≤ (n : Rat) from Rat.natCast_nonneg)
  grind

/-- Dall'errore sulla coerenza all'errore sulla direzione. Se la stima è
`s u` con `u` unitario e la coerenza è `V z`, allora
`V² |u − z|² ≤ 4 |s u − V z|²`. -/
theorem direction_error (s V : Rat) (u z : Gauss) (hs : 0 ≤ s) (hV : 0 ≤ V)
    (hu : normSq u = 1) (hz : normSq z = 1) :
    V * V * normSq (u - z) ≤ 4 * normSq ((⟨s, 0⟩ : Gauss) * u - ⟨V, 0⟩ * z) := by
  obtain ⟨c, ec⟩ : ∃ c : Rat, c = u.re * z.re + u.im * z.im := ⟨_, rfl⟩
  have p := normSq_nonneg (u + z)
  have m := normSq_nonneg (u - z)
  simp only [normSq, Gauss.re_add, Gauss.im_add, Gauss.re_sub, Gauss.im_sub, Gauss.re_mul,
    Gauss.im_mul] at p m hu hz ⊢
  have c1 : 0 ≤ 1 - c := by grind
  have c2 : 0 ≤ 1 + c := by grind
  have e1 : (u.re - z.re) * (u.re - z.re) + (u.im - z.im) * (u.im - z.im) = 2 - 2 * c := by
    grind
  have e2 : (s * u.re - 0 * u.im - (V * z.re - 0 * z.im)) *
      (s * u.re - 0 * u.im - (V * z.re - 0 * z.im)) +
      (s * u.im + 0 * u.re - (V * z.im + 0 * z.re)) *
      (s * u.im + 0 * u.re - (V * z.im + 0 * z.re)) =
      s * s * (u.re * u.re + u.im * u.im) + V * V * (z.re * z.re + z.im * z.im) -
        2 * s * V * c := by
    rw [ec]; grind
  rw [e1, e2, hu, hz]
  have n1 := Rat.mul_nonneg c2 (sq_nonneg (s - V))
  have n2 := Rat.mul_nonneg c1 (Rat.mul_nonneg hs (show 0 ≤ 2 * s + 4 * V by grind))
  grind

/-! La visibilità. -/

private theorem expand (a : Gauss) (n : Nat) (o : List Bool × List Bool)
    (hn : (n : Rat) ≠ 0) :
    ((n : Rat) * n) * normSq (amplitude n o) =
      signalError a.re a.im n o +
        2 * n * (a.re * centered a.re n o.1) + 2 * n * (a.im * centered a.im n o.2) +
        (n : Rat) * n * normSq a := by
  have h := scale_error a n o hn
  rw [← h]
  simp only [normSq, Gauss.re_sub, Gauss.im_sub, centered]
  have hi := Rat.mul_inv_cancel _ hn
  have x : score o.1 = (n : Rat) * (amplitude n o).re := by
    simp only [amplitude, Rat.div_def]
    have : (n : Rat) * (score o.1 * (n : Rat)⁻¹) = score o.1 * ((n : Rat) * (n : Rat)⁻¹) := by
      grind
    rw [this, hi, Rat.mul_one]
  have y : score o.2 = (n : Rat) * (amplitude n o).im := by
    simp only [amplitude, Rat.div_def]
    have : (n : Rat) * (score o.2 * (n : Rat)⁻¹) = score o.2 * ((n : Rat) * (n : Rat)⁻¹) := by
      grind
    rw [this, hi, Rat.mul_one]
  rw [x, y]
  grind

/-- `|â|²` sovrastima la visibilità quadratica: `n E|â|² = n |a|² + (2 − |a|²)`. -/
theorem amplitude_second (a : Gauss) (n : Nat) (hn : (n : Rat) ≠ 0) :
    (n : Rat) * sum (pairs (outcomes n) (outcomes n))
        (fun o => joint a.re a.im n o * normSq (amplitude n o)) =
      n * normSq a + (2 - normSq a) := by
  apply cancel n _ _ hn
  rw [← sum_mul]
  have t := joint_total a.re a.im n
  have l := left a.re a.im n (centered a.re n)
  have r := right a.re a.im n (centered a.im n)
  rw [axis_first] at l r
  have s := joint_second a.re a.im n
  rw [sum_congr _ _ (fun o => joint a.re a.im n o * signalError a.re a.im n o +
      2 * n * a.re * (joint a.re a.im n o * centered a.re n o.1) +
      2 * n * a.im * (joint a.re a.im n o * centered a.im n o.2) +
      (n : Rat) * n * normSq a * joint a.re a.im n o) (by
        intro o _
        have e := expand a n o hn
        have k : (n : Rat) * n * (joint a.re a.im n o * normSq (amplitude n o)) =
            joint a.re a.im n o * ((n : Rat) * n * normSq (amplitude n o)) := by grind
        rw [k, e]
        grind),
    sum_add, sum_add, sum_add, sum_mul, sum_mul, sum_mul, s, l, r, t]
  change _ = (n : Rat) * (n * normSq a + (2 - normSq a))
  have e : a.re * a.re + a.im * a.im = normSq a := rfl
  rw [e]
  grind

/-- Stimatore corretto di `|a|²`, definito per `n ≥ 2`. Può essere negativo. -/
def visibility (n : Nat) (o : List Bool × List Bool) : Rat :=
  ((n : Rat) * normSq (amplitude n o) - 2) / ((n : Rat) - 1)

/-- La correzione toglie la distorsione: `E[(n |â|² − 2)/(n − 1)] = |a|²`. -/
theorem visibility_unbiased (a : Gauss) (n : Nat) (hn : (n : Rat) ≠ 0) (h1 : (n : Rat) ≠ 1) :
    sum (pairs (outcomes n) (outcomes n))
      (fun o => joint a.re a.im n o * visibility n o) = normSq a := by
  have d : (n : Rat) - 1 ≠ 0 := by grind
  have hi := Rat.mul_inv_cancel _ d
  have t := joint_total a.re a.im n
  have s := amplitude_second a n hn
  rw [sum_congr _ _ (fun o => ((n : Rat) - 1)⁻¹ *
        ((n : Rat) * (joint a.re a.im n o * normSq (amplitude n o))) +
      (-2 * ((n : Rat) - 1)⁻¹) * joint a.re a.im n o) (by
        intro o _; simp only [visibility, Rat.div_def]; grind),
    sum_add, sum_mul, sum_mul, sum_mul, s, t]
  have e : ((n : Rat) - 1)⁻¹ * ((n : Rat) * normSq a + (2 - normSq a)) +
      -2 * ((n : Rat) - 1)⁻¹ * 1 = (((n : Rat) - 1) * ((n : Rat) - 1)⁻¹) * normSq a := by grind
  rw [e, hi, Rat.one_mul]

/-- Con una prova per asse `|â|² = 2` per ogni esito. È questa
statistica, non l'intera legge, a essere costante. -/
theorem one_copy_blind :
    ∀ o ∈ pairs (outcomes 1) (outcomes 1), normSq (amplitude 1 o) = 2 := by
  decide +kernel

/-- The full observations can distinguish unequal visibilities even
when the squared amplitude statistic is constant. -/
theorem one_copy_law_witness :
    joint (3/5) 0 1 ([true], [true]) = 2/5 ∧
      joint 1 0 1 ([true], [true]) = 1/2 ∧
      normSq (⟨3/5, 0⟩ : Gauss) = 9/25 ∧ normSq (1 : Gauss) = 1 := by
  decide +kernel

/-- Zero amplitude occurs with positive probability, so a phase
estimator based on its direction needs a convention at zero. -/
theorem zero_amplitude_witness :
    amplitude 2 ([false, true], [true, false]) = 0 ∧
      joint (3/5) 0 2 ([false, true], [true, false]) = 1/25 := by
  decide +kernel

/-! Decidere fra due coerenze. -/

/-- Errore pesato di una strategia adattiva fra due coerenze qualunque,
anche di modulo diverso. -/
def test (choose : List Bool → Quadrature) (a b : Gauss) :
    (List Bool → Bool) → Nat → List Bool → Rat → Rat → Rat :=
  risk choose 1 a b

theorem risk_eq_test (choose : List Bool → Quadrature) (g z w : Gauss)
    (guess : List Bool → Bool) (n : Nat) (hist : List Bool) (p q : Rat) :
    risk choose g z w guess n hist p q = test choose (g * z) (g * w) guess n hist p q := by
  have m (c x : Gauss) : mean c 1 x = quadrature c x := by
    simp only [mean, quadrature, Gauss.one_mul]
  induction n generalizing hist p q with
  | zero => rfl
  | succ n ih =>
    simp only [test, risk] at ih ⊢
    rw [ih, ih, m, m, quadrature_mean, quadrature_mean]

/-- Due coerenze di uguale modulo non nullo differiscono per una fase. -/
theorem equal_modulus (a b : Gauss) (h : normSq a = normSq b) (h0 : normSq a ≠ 0) :
    ∃ w : Gauss, normSq w = 1 ∧ a * w = b := by
  have hi := Rat.mul_inv_cancel _ h0
  refine ⟨b * a.conj * ⟨(normSq a)⁻¹, 0⟩, ?_, ?_⟩
  · rw [normSq_mul, normSq_mul, ← h]
    have c : normSq a.conj = normSq a := by simp [normSq, Gauss.conj]; grind
    have i : normSq (⟨(normSq a)⁻¹, 0⟩ : Gauss) = (normSq a)⁻¹ * (normSq a)⁻¹ := by
      simp [normSq]; grind
    rw [c, i]
    calc
      _ = (normSq a * (normSq a)⁻¹) * (normSq a * (normSq a)⁻¹) := by grind
      _ = 1 := by rw [hi]; grind
  · have e : a * (b * a.conj * ⟨(normSq a)⁻¹, 0⟩) =
        b * ⟨normSq a * (normSq a)⁻¹, 0⟩ := by
      ext <;> simp [Gauss.conj, normSq] <;> grind
    rw [e, hi]
    exact Gauss.mul_one b

/-- Il limite necessario con costante 4 non richiede di conoscere il
guadagno, purché le due coerenze abbiano lo stesso modulo. -/
theorem equal_modulus_samples (choose : List Bool → Quadrature) (a b : Gauss)
    (h : normSq a = normSq b) (h1 : normSq a ≤ 1) (guess : List Bool → Bool) (n : Nat) :
    let W := test choose a b guess n [] 1 1
    4 * ((1 - W) * (1 - W)) ≤ n * normSq (a - b) := by
  intro W
  by_cases h0 : normSq a = 0
  · have ea := normSq_eq_zero h0
    have eb := normSq_eq_zero (h ▸ h0 : normSq b = 0)
    have s := adaptive_samples choose 0 1 1 0 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) guess n
    rw [risk_eq_test, Gauss.zero_mul] at s
    change 4 * ((1 - test choose 0 0 guess n [] 1 1) * (1 - test choose 0 0 guess n [] 1 1)) ≤ _
      at s
    have z : W = test choose 0 0 guess n [] 1 1 := by simp only [W, ea, eb]
    rw [z, ea, eb]
    have e : normSq ((0 : Gauss) - 0) = 0 := by decide +kernel
    rw [e]
    grind
  · obtain ⟨w, hw, e⟩ := equal_modulus a b h h0
    have s := adaptive_samples choose a 1 w (normSq a) Rat.le_refl h1 (by decide +kernel) hw
      guess n
    rw [risk_eq_test, Gauss.mul_one, e] at s
    have d : normSq a * normSq (1 - w) = normSq (a - b) := by
      rw [← normSq_mul, ← e]
      congr 1
      ext <;> simp <;> grind
    rw [d] at s
    exact s

/-- Se il modulo può cambiare il limite con costante 4 è falso: fra `a = 1`
e `a' = 3/5`, due prove di X danno `W = 16/25`. -/
theorem modulus_counterexample :
    let c : Quadrature := ⟨1, by decide +kernel⟩
    let a : Gauss := 1
    let b : Gauss := ⟨3/5, 0⟩
    let W := test (fun _ => c) a b (fun h => h != [true, true]) 2 [] 1 1
    W = 16/25 ∧ 2 * normSq (a - b) < 4 * ((1 - W) * (1 - W)) := by
  decide +kernel

theorem quadrature_sq (c : Quadrature) (a : Gauss) :
    quadrature c.1 a * quadrature c.1 a ≤ normSq a := by
  obtain ⟨c, hc⟩ := c
  have e : normSq (c.conj * a) = normSq a := by
    rw [normSq_mul]
    have : normSq c.conj = normSq c := by simp [normSq, Gauss.conj]; grind
    rw [this, hc, Rat.one_mul]
  rw [← e]
  have := sq_nonneg (c.conj * a).im
  simp only [quadrature, normSq]
  grind

theorem quadrature_sub (c a b : Gauss) :
    quadrature c a - quadrature c b = quadrature c (a - b) := by
  simp [quadrature]; grind

/-- Limite necessario senza ipotesi sul guadagno, per direzioni fissate in
anticipo: se `T < 1` maggiora entrambe le visibilità quadratiche, allora
`2 (1 − T) (1 − W)² ≤ n |a − a'|²`. -/
theorem amplitude_samples (a b : Gauss) (T : Rat) (ha : normSq a ≤ T) (hb : normSq b ≤ T)
    (hT : T < 1) (cs : List Quadrature) (guess : List Bool → Bool) :
    let P := fun c : Quadrature => coin (quadrature c.1 a)
    let Q := fun c : Quadrature => coin (quadrature c.1 b)
    let W := sum (words [false, true] cs.length) fun o =>
      if guess o then run P cs o else run Q cs o
    2 * (1 - T) * ((1 - W) * (1 - W)) ≤ cs.length * normSq (a - b) := by
  intro P Q W
  obtain ⟨D, eD⟩ : ∃ D : Rat, D = normSq (a - b) := ⟨_, rfl⟩
  have D0 : 0 ≤ D := eD ▸ normSq_nonneg (a - b)
  have t0 : 4 * (1 - T) ≠ 0 := by grind
  have hi := Rat.mul_inv_cancel _ t0
  have i0 : 0 < (4 * (1 - T))⁻¹ := Rat.inv_pos.mpr (by grind)
  obtain ⟨κ0, eκ⟩ : ∃ k : Rat, k = D * (4 * (1 - T))⁻¹ := ⟨_, rfl⟩
  have κ00 : 0 ≤ κ0 := eκ ▸ Rat.mul_nonneg D0 (Rat.le_of_lt i0)
  have back : κ0 * (4 * (1 - T)) = D := by
    rw [eκ]
    have : D * (4 * (1 - T))⁻¹ * (4 * (1 - T)) = D * (4 * (1 - T) * (4 * (1 - T))⁻¹) := by
      grind
    rw [this, hi, Rat.mul_one]
  let κ : Rat := if κ0 ≤ 1 then κ0 else 1
  have κle : κ ≤ κ0 := by simp only [κ]; split <;> grind
  have κ0' : 0 ≤ κ := by simp only [κ]; split <;> grind
  have κ1 : κ ≤ 1 := by simp only [κ]; split <;> grind
  have ma (c : Quadrature) : quadrature c.1 a * quadrature c.1 a ≤ T :=
    Rat.le_trans (quadrature_sq c a) ha
  have mb (c : Quadrature) : quadrature c.1 b * quadrature c.1 b ≤ T :=
    Rat.le_trans (quadrature_sq c b) hb
  have one (c : Quadrature) :
      Lower [false, true] (P c) (Q c) (1 - κ) := by
    have A := ma c
    have B := mb c
    have d := quadrature_sq c (a - b)
    rw [← quadrature_sub, ← eD] at d
    have sA := sq_nonneg (quadrature c.1 a - quadrature c.1 b)
    apply coin_lower _ _ κ (by grind) (by grind) κ0'
    generalize quadrature c.1 a = x at A d sA ⊢
    generalize quadrature c.1 b = y at B d sA ⊢
    simp only [κ]
    split
    · have low : 4 * (1 - T) ≤ 4 - (x + y) * (x + y) := by grind
      have := Rat.mul_le_mul_of_nonneg_left low κ00
      grind
    · grind
  have s := samples [false, true] P Q (fun c => coin_nonneg (by have := ma c; grind))
    (fun c => coin_nonneg (by have := mb c; grind)) cs (fun c _ => coin_total _)
    (fun c _ => coin_total _) (fun _ => κ) (fun c _ => ⟨κ0', κ1, one c⟩) guess
  rw [sum_const] at s
  change (1 - W) * (1 - W) ≤ _ at s
  rw [← eD]
  have n0 : (0 : Rat) ≤ cs.length := Rat.natCast_nonneg
  have k := Rat.mul_le_mul_of_nonneg_left κle n0
  have big := Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans s (show 2 * ((cs.length : Rat) * κ) ≤ 2 * ((cs.length : Rat) * κ0) by grind))
    (show 0 ≤ 2 * (1 - T) by grind)
  have e : 2 * (1 - T) * (2 * ((cs.length : Rat) * κ0)) =
      (cs.length : Rat) * (κ0 * (4 * (1 - T))) := by grind
  rw [e, back] at big
  exact big

/-! Punti di regressione, calcolati per enumerazione. -/

/-- `a = 3/5`: rischio `41/25` con una prova per asse, `41/50` con due. -/
theorem regression_real :
    amplitudeRisk ⟨3/5, 0⟩ 1 = 41/25 ∧ amplitudeRisk ⟨3/5, 0⟩ 2 = 41/50 := by
  decide +kernel

/-- `a = (3/5)(3 + 4i)/5`: stesso modulo, stesso rischio. -/
theorem regression_complex :
    (⟨3/5, 0⟩ : Gauss) * ⟨3/5, 4/5⟩ = ⟨9/25, 12/25⟩ ∧
      amplitudeRisk ⟨9/25, 12/25⟩ 1 = 41/25 ∧ amplitudeRisk ⟨9/25, 12/25⟩ 2 = 41/50 := by
  decide +kernel

/-- `a = 3/5`, due prove per asse: `E|â|² = 59/50` e lo stimatore corretto
ha media `9/25`. -/
theorem regression_visibility :
    sum (pairs (outcomes 2) (outcomes 2))
        (fun o => joint (3/5) 0 2 o * normSq (amplitude 2 o)) = 59/50 ∧
      sum (pairs (outcomes 2) (outcomes 2))
        (fun o => joint (3/5) 0 2 o * visibility 2 o) = 9/25 := by
  decide +kernel

end Universe.UnknownGain
