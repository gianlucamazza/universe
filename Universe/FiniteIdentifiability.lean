/-
Campioni finiti: quante prove servono per distinguere due fasi.

Dopo il recupero il sistema ha guadagno `g`. Una quadratura di direzione
`c`, con `|c| = 1`, dà esiti `±1` di media `Re(conj(c) g z)`. Con `n` prove
indipendenti, qualunque regola di decisione fra due fasi `z` e `w` ha
squilibrio `1 − 2ε` limitato da `n |g|² |z − w|²`. Le radici sono sostituite
dalla media armonica, razionale, al prezzo di un fattore due nella costante.
-/
import Universe.ObserverContribution

namespace Universe.FiniteIdentifiability

open Universe.Ring Universe.JointReaders Universe.ReaderIndependence
open Universe.ObserverContribution (fuse)
open Universe.LocalRecovery (normSq normSq_nonneg)

variable {X ι : Type}

theorem sum_add {α : Type} (s : List α) (f g : α → Rat) :
    sum s (fun i => f i + g i) = sum s f + sum s g := by
  induction s with
  | nil => exact (Rat.zero_add _).symm
  | cons i s ih => rw [sum_cons, sum_cons, sum_cons, ih]; grind

theorem sum_const {α : Type} (s : List α) (k : Rat) : sum s (fun _ => k) = s.length * k := by
  induction s with
  | nil => simp [sum]
  | cons i s ih => rw [sum_cons, ih, List.length_cons, Rat.natCast_add]; grind

/-! Una decisione fra due leggi. -/

/-- `W` è la somma dei due errori, il doppio dell'errore a prior uguali.
Ogni minorante `s` di `Σ √(P Q)` limita lo squilibrio `1 − W`. -/
theorem testing (xs : List X) (P Q : X → Rat) (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (nP : sum xs P = 1) (nQ : sum xs Q = 1) (s : Rat) (s0 : 0 ≤ s) (hs : Lower xs P Q s)
    (guess : X → Bool) :
    let W := sum xs fun x => if guess x then P x else Q x
    (1 - W) * (1 - W) + s * s ≤ 1 := by
  intro W
  obtain ⟨r, hr, h⟩ := hs
  let w := fun x => if guess x then P x else Q x
  let c := fun x => if guess x then Q x else P x
  have e : sum xs (fun x => w x + c x) = sum xs fun x => P x + Q x :=
    sum_congr _ _ _ fun x _ => by simp only [w, c]; split <;> grind
  rw [sum_add, sum_add, nP, nQ] at e
  have f := fuse xs w c r (fun x => by simp only [w]; split <;> simp [hP, hQ])
    (fun x => by simp only [c]; split <;> simp [hP, hQ])
    (fun x hx => by have := (hr x hx).2; simp only [w, c]; split <;> grind)
  have n := sum_nonneg xs r fun x hx => (hr x hx).1
  have h1 := Rat.mul_le_mul_of_nonneg_left h s0
  have h2 := Rat.mul_le_mul_of_nonneg_right h n
  change (1 - sum xs w) * (1 - sum xs w) + s * s ≤ 1
  have eC : sum xs c = 2 - sum xs w := by grind
  rw [eC] at f
  generalize sum xs w = A at f
  generalize sum xs r = R at f h1 h2
  grind

/-! Prove indipendenti. -/

/-- Legge congiunta di una lista di prove indipendenti, una per indice. -/
def run (f : ι → X → Rat) : List ι → List X → Rat
  | [], [] => 1
  | i :: is, x :: w => f i x * run f is w
  | _, _ => 0

theorem run_nonneg (f : ι → X → Rat) (h : ∀ i x, 0 ≤ f i x) (is : List ι) (w : List X) :
    0 ≤ run f is w := by
  induction is generalizing w with
  | nil => cases w <;> simp only [run] <;> decide +kernel
  | cons i is ih =>
    cases w with
    | nil => simp only [run]; decide +kernel
    | cons x w => exact Rat.mul_nonneg (h i x) (ih w)

theorem run_total (xs : List X) (f : ι → X → Rat) (is : List ι)
    (h : ∀ i ∈ is, sum xs (f i) = 1) : sum (words xs is.length) (run f is) = 1 := by
  induction is with
  | nil => exact (show (1 + 0 : Rat) = 1 by decide +kernel)
  | cons i is ih =>
    change sum (xs.flatMap _) (run f (i :: is)) = 1
    rw [sum_flatMap, sum_congr xs _ (fun x => sum (words xs is.length) fun w => f i x * run f is w)
      fun x _ => sum_map (words xs is.length) (x :: ·) (run f (i :: is)), sum_product,
      h i (List.mem_cons_self ..), ih fun j hj => h j (List.mem_cons_of_mem _ hj)]
    decide +kernel

/-- I minoranti si moltiplicano lungo le prove. -/
theorem lower_run (xs : List X) (P Q : ι → X → Rat) (hP : ∀ i x, 0 ≤ P i x)
    (hQ : ∀ i x, 0 ≤ Q i x) (is : List ι) (s : ι → Rat)
    (h : ∀ i ∈ is, 0 ≤ s i ∧ Lower xs (P i) (Q i) (s i)) :
    Lower (words xs is.length) (run P is) (run Q is) (is.foldr (fun i a => s i * a) 1) := by
  induction is with
  | nil =>
    refine ⟨fun _ => 1, ?_, (show (1 : Rat) ≤ 1 + 0 by decide +kernel)⟩
    intro w hw
    rw [List.mem_singleton.mp hw]
    exact (show (0 : Rat) ≤ 1 ∧ (1 * 1 : Rat) ≤ 1 * 1 by decide +kernel)
  | cons i is ih =>
    obtain ⟨s0, a, ha, h1⟩ := h i (List.mem_cons_self ..)
    obtain ⟨b, hb, h2⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    let c : List X → Rat := fun w => match w with | [] => 0 | x :: w => a x * b w
    refine ⟨c, ?_, ?_⟩
    · intro w hw
      obtain ⟨x, hx, hw⟩ := List.mem_flatMap.mp hw
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
      refine ⟨Rat.mul_nonneg (ha x hx).1 (hb w' hw').1, ?_⟩
      have e1 := Rat.mul_le_mul_of_nonneg_right (ha x hx).2 (sq_nonneg (b w'))
      have e2 := Rat.mul_le_mul_of_nonneg_left (hb w' hw').2
        (Rat.mul_nonneg (hP i x) (hQ i x))
      simp only [run, c]
      grind
    · change _ ≤ sum (xs.flatMap _) c
      rw [sum_flatMap, sum_congr xs _ (fun x => sum (words xs is.length) fun w => a x * b w)
        fun x _ => sum_map (words xs is.length) (x :: ·) c, sum_product]
      have n2 := sum_nonneg _ b fun y hy => (hb y hy).1
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h2 s0)
        (Rat.mul_le_mul_of_nonneg_right h1 n2)

theorem bernoulli (is : List ι) (κ : ι → Rat) (h : ∀ i ∈ is, 0 ≤ κ i ∧ κ i ≤ 1) :
    1 - sum is κ ≤ is.foldr (fun i a => (1 - κ i) * a) 1 := by
  induction is with
  | nil => exact (show (1 - 0 : Rat) ≤ 1 by decide +kernel)
  | cons i is ih =>
    have hi := h i (List.mem_cons_self ..)
    have k := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    have n := sum_nonneg is κ fun j hj => (h j (List.mem_cons_of_mem _ hj)).1
    have m := Rat.mul_le_mul_of_nonneg_left k (show 0 ≤ 1 - κ i by grind)
    have p := Rat.mul_nonneg hi.1 n
    rw [sum_cons]
    change _ ≤ (1 - κ i) * List.foldr _ 1 is
    grind

/-- Se ogni prova perde al più `κ i`, lo squilibrio quadratico di qualunque
decisione sulle prove è al più `2 Σ κ`. -/
theorem samples (xs : List X) (P Q : ι → X → Rat) (hP : ∀ i x, 0 ≤ P i x)
    (hQ : ∀ i x, 0 ≤ Q i x) (is : List ι) (nP : ∀ i ∈ is, sum xs (P i) = 1)
    (nQ : ∀ i ∈ is, sum xs (Q i) = 1) (κ : ι → Rat)
    (h : ∀ i ∈ is, 0 ≤ κ i ∧ κ i ≤ 1 ∧ Lower xs (P i) (Q i) (1 - κ i))
    (guess : List X → Bool) :
    let W := sum (words xs is.length) fun o => if guess o then run P is o else run Q is o
    (1 - W) * (1 - W) ≤ 2 * sum is κ := by
  intro W
  have K0 := sum_nonneg is κ fun i hi => (h i hi).1
  have base (s : Rat) (s0 : 0 ≤ s) (hs : Lower (words xs is.length) (run P is) (run Q is) s) :
      (1 - W) * (1 - W) + s * s ≤ 1 :=
    testing (words xs is.length) (run P is) (run Q is) (run_nonneg P hP is) (run_nonneg Q hQ is)
      (run_total xs P is nP) (run_total xs Q is nQ) s s0 hs guess
  by_cases big : sum is κ ≤ 1
  · obtain ⟨r, hr, le⟩ := lower_run xs P Q hP hQ is (fun i => 1 - κ i) fun i hi =>
      ⟨by have := (h i hi).2.1; grind, (h i hi).2.2⟩
    have t := base (1 - sum is κ) (by grind)
      ⟨r, hr, Rat.le_trans (bernoulli is κ fun i hi => ⟨(h i hi).1, (h i hi).2.1⟩) le⟩
    have := sq_nonneg (sum is κ)
    grind
  · have t := base 0 Rat.le_refl ⟨fun _ => 0, fun o _ => ⟨Rat.le_refl, by
      rw [Rat.zero_mul]
      exact Rat.mul_nonneg (run_nonneg P hP is o) (run_nonneg Q hQ is o)⟩,
      sum_nonneg _ _ fun _ _ => Rat.le_refl⟩
    grind

/-! Esiti `±1`. -/

/-- Probabilità dell'esito `+1` (`true`) o `−1` con media `a`. -/
def coin (a : Rat) (o : Bool) : Rat := if o then (1 + a) / 2 else (1 - a) / 2

theorem bounded {a : Rat} (h : a * a ≤ 1) : -1 ≤ a ∧ a ≤ 1 := by
  have h1 := le_of_sq (a := a) (b := 1) (by decide +kernel) (by grind)
  have h2 := le_of_sq (a := -a) (b := 1) (by decide +kernel) (by grind)
  exact ⟨by grind, h1⟩

theorem coin_nonneg {a : Rat} (h : a * a ≤ 1) (o : Bool) : 0 ≤ coin a o := by
  obtain ⟨h1, h2⟩ := bounded h
  cases o <;> simp [coin] <;> grind

theorem coin_total (a : Rat) : sum [false, true] (coin a) = 1 := by
  change coin a false + (coin a true + 0) = 1
  simp [coin]
  grind

private theorem harmonic (n t i : Rat) (n0 : 0 ≤ n) (i0 : 0 ≤ i) (ti : t * i = 1)
    (am : 4 * n ≤ t * t) : 0 ≤ n * i ∧ n * i * (n * i) ≤ n / 4 := by
  refine ⟨Rat.mul_nonneg n0 i0, ?_⟩
  have h := Rat.mul_le_mul_of_nonneg_left am (Rat.mul_nonneg n0 (sq_nonneg i))
  have e : n * (i * i) * (t * t) = n * (t * i * (t * i)) := by grind
  rw [e, ti] at h
  grind

/-- Una prova `±1` perde al più `κ` quando `(a − b)² ≤ κ (4 − (a + b)²)`. -/
theorem coin_lower (a b κ : Rat) (ha : a * a ≤ 1) (hb : b * b ≤ 1) (κ0 : 0 ≤ κ)
    (h : (a - b) * (a - b) ≤ κ * (4 - (a + b) * (a + b))) :
    Lower [false, true] (coin a) (coin b) (1 - κ) := by
  obtain ⟨a1, a2⟩ := bounded ha
  obtain ⟨b1, b2⟩ := bounded hb
  have same (e : a = b) : Lower [false, true] (coin a) (coin b) (1 - κ) := by
    subst e
    refine ⟨coin a, fun o _ => ⟨coin_nonneg ha o, Rat.le_refl⟩, ?_⟩
    rw [coin_total]
    grind
  obtain ⟨u, eu⟩ : ∃ u : Rat, u = 2 + (a + b) := ⟨_, rfl⟩
  obtain ⟨v, ev⟩ : ∃ v : Rat, v = 2 - (a + b) := ⟨_, rfl⟩
  by_cases hu : u = 0
  · exact same (by grind)
  by_cases hv : v = 0
  · exact same (by grind)
  have iu : u * u⁻¹ = 1 := Rat.mul_inv_cancel _ hu
  have iv : v * v⁻¹ = 1 := Rat.mul_inv_cancel _ hv
  have pu : 0 < u := Classical.byContradiction fun n =>
    hu (Rat.le_antisymm (by grind) (by grind))
  have pv : 0 < v := Classical.byContradiction fun n =>
    hv (Rat.le_antisymm (by grind) (by grind))
  have d := sq_nonneg (a - b)
  have n1 := Rat.mul_nonneg (show 0 ≤ 1 - a by grind) (show 0 ≤ 1 - b by grind)
  have n2 := Rat.mul_nonneg (show 0 ≤ 1 + a by grind) (show 0 ≤ 1 + b by grind)
  have k1 := harmonic ((1 - a) * (1 - b)) v v⁻¹ n1 (Rat.le_of_lt (Rat.inv_pos.mpr pv)) iv
    (by rw [ev]; grind)
  have k2 := harmonic ((1 + a) * (1 + b)) u u⁻¹ n2 (Rat.le_of_lt (Rat.inv_pos.mpr pu)) iu
    (by rw [eu]; grind)
  refine ⟨fun o => if o then (1 + a) * (1 + b) * u⁻¹ else (1 - a) * (1 - b) * v⁻¹, ?_, ?_⟩
  · intro o _
    cases o
    · exact ⟨k1.1, Rat.le_trans k1.2 (by simp [coin]; grind)⟩
    · exact ⟨k2.1, Rat.le_trans k2.2 (by simp [coin]; grind)⟩
  · change 1 - κ ≤ (1 - a) * (1 - b) * v⁻¹ + ((1 + a) * (1 + b) * u⁻¹ + 0)
    obtain ⟨S, eS⟩ : ∃ S : Rat, S = (1 - a) * (1 - b) * v⁻¹ + ((1 + a) * (1 + b) * u⁻¹ + 0) :=
      ⟨_, rfl⟩
    rw [← eS]
    have e1 : S * (u * v) = (1 - a) * (1 - b) * u * (v * v⁻¹) + (1 + a) * (1 + b) * v * (u * u⁻¹) := by
      rw [eS]; grind
    rw [iu, iv] at e1
    have uv := Rat.mul_pos pu pv
    apply Classical.byContradiction
    intro n
    have e2 : (1 - a) * (1 - b) * u * 1 + (1 + a) * (1 + b) * v * 1 =
        u * v - (a - b) * (a - b) := by rw [eu, ev]; grind
    have e3 : 4 - (a + b) * (a + b) = u * v := by rw [eu, ev]; grind
    rw [e3] at h
    have p := Rat.mul_pos (show 0 < 1 - κ - S by grind) uv
    have e4 : (1 - κ - S) * (u * v) = u * v - κ * (u * v) - S * (u * v) := by grind
    rw [e4, e1, e2] at p
    grind

/-! Il sistema recuperato. -/

/-- Media della quadratura di direzione `c` con guadagno `g` e fase `z`. -/
def mean (c g z : Gauss) : Rat := (c.conj * (g * z)).re

theorem mean_x (g z : Gauss) : mean 1 g z = (g * z).re := by simp [mean, Gauss.conj]; grind
theorem mean_y (g z : Gauss) : mean Gauss.i g z = (g * z).im := by
  simp [mean, Gauss.conj]; grind

private theorem core (e1 e2 x1 y1 x2 y2 : Rat) (hz : x1 * x1 + y1 * y1 = 1)
    (hw : x2 * x2 + y2 * y2 = 1) (hE : e1 * e1 + e2 * e2 ≤ 1) :
    4 * ((e1 * x1 - e2 * y1 - (e1 * x2 - e2 * y2)) * (e1 * x1 - e2 * y1 - (e1 * x2 - e2 * y2))) ≤
      (e1 * e1 + e2 * e2) * ((x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2)) *
        (4 - (e1 * x1 - e2 * y1 + (e1 * x2 - e2 * y2)) * (e1 * x1 - e2 * y1 + (e1 * x2 - e2 * y2))) := by
  obtain ⟨Δ, eΔ⟩ : ∃ t : Rat, t = e1 * x1 - e2 * y1 - (e1 * x2 - e2 * y2) := ⟨_, rfl⟩
  obtain ⟨A, eA⟩ : ∃ t : Rat, t = e1 * x1 - e2 * y1 + (e1 * x2 - e2 * y2) := ⟨_, rfl⟩
  obtain ⟨Q, eQ⟩ : ∃ t : Rat, t = (x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2) := ⟨_, rfl⟩
  obtain ⟨I, eI⟩ : ∃ t : Rat, t = e1 * (y1 - y2) + e2 * (x1 - x2) := ⟨_, rfl⟩
  obtain ⟨μ, eμ⟩ : ∃ t : Rat, t = y1 * x2 - x1 * y2 := ⟨_, rfl⟩
  obtain ⟨E, eE⟩ : ∃ t : Rat, t = e1 * e1 + e2 * e2 := ⟨_, rfl⟩
  rw [← eΔ, ← eA, ← eQ, ← eE]
  rw [← eE] at hE
  have h1 : Δ * Δ + I * I = E * Q := by rw [eΔ, eI, eE, eQ]; grind
  have s1 : A * Q = 2 * μ * I := by
    have k : A * Q - 2 * μ * I =
        2 * e1 * (x2 * (1 - (x1 * x1 + y1 * y1)) + x1 * (1 - (x2 * x2 + y2 * y2))) +
        2 * e2 * (y1 * (x2 * x2 + y2 * y2 - 1) + y2 * (x1 * x1 + y1 * y1 - 1)) := by
      rw [eA, eQ, eμ, eI]; grind
    rw [hz, hw] at k
    grind
  have s2 : 4 * μ * μ = (4 - Q) * Q := by
    obtain ⟨R, eR⟩ : ∃ t : Rat, t = x1 * x2 + y1 * y2 := ⟨_, rfl⟩
    have q : Q = x1 * x1 + y1 * y1 + (x2 * x2 + y2 * y2) - 2 * R := by rw [eQ, eR]; grind
    have b : μ * μ + R * R = (x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2) := by
      rw [eμ, eR]; grind
    rw [hz, hw] at q b
    rw [q]
    grind
  have Q0 : 0 ≤ Q := by
    rw [eQ]; exact Rat.add_nonneg (sq_nonneg _) (sq_nonneg _)
  have E0 : 0 ≤ E := by rw [eE]; exact Rat.add_nonneg (sq_nonneg _) (sq_nonneg _)
  have I0 := sq_nonneg I
  by_cases z : Q = 0
  · have := sq_nonneg Δ
    rw [z] at h1
    rw [z]
    grind
  · have t1 : A * Q * (A * Q) = (4 - Q) * Q * (I * I) := by
      rw [s1]
      calc
        2 * μ * I * (2 * μ * I) = 4 * μ * μ * (I * I) := by grind
        _ = _ := by rw [s2]
    have EQ := Rat.mul_nonneg E0 Q0
    have t2 := Rat.mul_le_mul_of_nonneg_right (show E * (4 - Q) ≤ 4 by grind)
      (Rat.mul_nonneg Q0 I0)
    apply Classical.byContradiction
    intro n
    have := Rat.mul_pos (show 0 < Q by grind) (show 0 < E * Q * (A * A) - 4 * (I * I) by grind)
    have e : Q * (E * Q * (A * A)) = E * (A * Q * (A * Q)) := by grind
    have e5 : Q * (E * Q * (A * A) - 4 * (I * I)) =
        Q * (E * Q * (A * A)) - 4 * (Q * (I * I)) := by grind
    rw [e5, e, t1] at this
    have e6 : E * ((4 - Q) * Q * (I * I)) = E * (4 - Q) * (Q * (I * I)) := by grind
    rw [e6] at this
    grind

/-- Una direzione di misura: un razionale di Gauss di modulo uno. -/
abbrev Quadrature := { c : Gauss // normSq c = 1 }

/-- Una prova perde al più `|g|² |z − w|² / 4`, per ogni direzione. -/
theorem trial (c : Quadrature) (g z w : Gauss) (hg : normSq g ≤ 1) (hz : normSq z = 1)
    (hw : normSq w = 1) :
    let κ := normSq g * normSq (z - w) / 4
    mean c.1 g z * mean c.1 g z ≤ 1 ∧ mean c.1 g w * mean c.1 g w ≤ 1 ∧ 0 ≤ κ ∧ κ ≤ 1 ∧
      Lower [false, true] (coin (mean c.1 g z)) (coin (mean c.1 g w)) (1 - κ) := by
  intro κ
  obtain ⟨c, hc⟩ := c
  obtain ⟨e1, h1⟩ : ∃ t : Rat, t = c.re * g.re + c.im * g.im := ⟨_, rfl⟩
  obtain ⟨e2, h2⟩ : ∃ t : Rat, t = c.re * g.im - c.im * g.re := ⟨_, rfl⟩
  have hE : e1 * e1 + e2 * e2 = normSq g := by
    have : e1 * e1 + e2 * e2 = normSq c * normSq g := by rw [h1, h2]; simp [normSq]; grind
    rw [this, hc, Rat.one_mul]
  have m (x : Gauss) : mean c g x = e1 * x.re - e2 * x.im := by
    rw [h1, h2]; simp [mean, Gauss.conj]; grind
  have sq (x : Gauss) (hx : normSq x = 1) : mean c g x * mean c g x ≤ 1 := by
    have := sq_nonneg (e1 * x.im + e2 * x.re)
    have e : (e1 * x.re - e2 * x.im) * (e1 * x.re - e2 * x.im) +
        (e1 * x.im + e2 * x.re) * (e1 * x.im + e2 * x.re) =
        (e1 * e1 + e2 * e2) * normSq x := by simp [normSq]; grind
    rw [hE, hx] at e
    rw [m]
    grind
  have k := core e1 e2 z.re z.im w.re w.im hz hw (by rw [hE]; exact hg)
  rw [hE, ← m, ← m] at k
  have d : normSq (z - w) = (z.re - w.re) * (z.re - w.re) + (z.im - w.im) * (z.im - w.im) := rfl
  rw [← d] at k
  have d0 := normSq_nonneg (z - w)
  have g0 := normSq_nonneg g
  have d4 : normSq (z - w) ≤ 4 := by
    have := normSq_nonneg (z + w)
    simp only [normSq, Gauss.re_add, Gauss.im_add, Gauss.re_sub, Gauss.im_sub] at this hz hw ⊢
    grind
  have κ0 : 0 ≤ κ := by have := Rat.mul_nonneg g0 d0; grind
  have κ1 : κ ≤ 1 := by
    have a1 := Rat.mul_le_mul_of_nonneg_right hg d0
    grind
  exact ⟨sq z hz, sq w hw, κ0, κ1, coin_lower _ _ κ (sq z hz) (sq w hw) κ0 (by grind)⟩

/-- Limite necessario. Con `n` quadrature fissate in anticipo, qualunque
decisione fra le fasi `z` e `w` soddisfa `2 (1 − W)² ≤ n T |z − w|²`, dove
`W` è la somma dei due errori e `T` un maggiorante della visibilità
quadratica, per esempio il limite congiunto dei lettori. -/
theorem phase_samples (g z w : Gauss) (T : Rat) (hT : normSq g ≤ T) (hg : normSq g ≤ 1)
    (hz : normSq z = 1) (hw : normSq w = 1) (cs : List Quadrature)
    (guess : List Bool → Bool) :
    let P := fun c : Quadrature => coin (mean c.1 g z)
    let Q := fun c : Quadrature => coin (mean c.1 g w)
    let W := sum (words [false, true] cs.length) fun o =>
      if guess o then run P cs o else run Q cs o
    2 * ((1 - W) * (1 - W)) ≤ cs.length * (T * normSq (z - w)) := by
  intro P Q W
  have t := fun c => trial c g z w hg hz hw
  have s := samples [false, true] P Q (fun c => coin_nonneg (t c).1)
    (fun c => coin_nonneg (t c).2.1) cs (fun c _ => coin_total _) (fun c _ => coin_total _)
    (fun _ => normSq g * normSq (z - w) / 4) (fun c _ => (t c).2.2) guess
  rw [sum_const] at s
  have n0 : (0 : Rat) ≤ cs.length := Rat.natCast_nonneg
  have d0 := normSq_nonneg (z - w)
  have a := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right hT d0) n0
  change (1 - W) * (1 - W) ≤ _ at s
  grind

/-! Limite sufficiente: secondo momento e Chebyshev. -/

/-- Somma degli esiti `±1`. -/
def score : List Bool → Rat
  | [] => 0
  | b :: o => (if b then 1 else -1) + score o

private theorem split (n : Nat) (G : List Bool → Rat) :
    sum (words [false, true] (n + 1)) G =
      sum (words [false, true] n) (fun w => G (false :: w)) +
        sum (words [false, true] n) (fun w => G (true :: w)) := by
  change sum ([false, true].flatMap _) G = _
  rw [sum_flatMap]
  change sum ((words [false, true] n).map (false :: ·)) G +
    (sum ((words [false, true] n).map (true :: ·)) G + 0) = _
  rw [sum_map, sum_map]
  grind

private theorem lin3 {α : Type} (s : List α) (a b c : Rat) (f g h : α → Rat) :
    sum s (fun i => a * f i + b * g i + c * h i) = a * sum s f + b * sum s g + c * sum s h := by
  rw [sum_add, sum_add, sum_mul, sum_mul, sum_mul]

/-- Normalizzazione, media e varianza del punteggio per prove indipendenti. -/
theorem moments (m : ι → Rat) (is : List ι) :
    let L := run (fun i => coin (m i)) is
    let ws := words [false, true] is.length
    sum ws L = 1 ∧ sum ws (fun o => L o * (score o - sum is m)) = 0 ∧
      sum ws (fun o => L o * ((score o - sum is m) * (score o - sum is m))) =
        sum is fun i => 1 - m i * m i := by
  induction is with
  | nil =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [sum, words, run, score] <;> grind
  | cons i is ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    obtain ⟨a, ea⟩ : ∃ a : Rat, a = m i := ⟨_, rfl⟩
    obtain ⟨M, eM⟩ : ∃ M : Rat, M = sum is m := ⟨_, rfl⟩
    rw [← eM] at h1 h2
    have step (b : Bool) (σ : Rat) (hσ : σ = if b then 1 else -1) (k : Rat) (hk : k = coin a b) :
        (sum (words [false, true] is.length) fun w =>
            run (fun i => coin (m i)) (i :: is) (b :: w)) = k ∧
        (sum (words [false, true] is.length) fun w =>
            run (fun i => coin (m i)) (i :: is) (b :: w) * (score (b :: w) - (a + M))) =
          k * (σ - a) ∧
        (sum (words [false, true] is.length) fun w =>
            run (fun i => coin (m i)) (i :: is) (b :: w) *
              ((score (b :: w) - (a + M)) * (score (b :: w) - (a + M)))) =
          k * ((σ - a) * (σ - a)) + k * sum is (fun i => 1 - m i * m i) := by
      refine ⟨?_, ?_, ?_⟩
      · have := lin3 (words [false, true] is.length) k 0 0
          (run (fun i => coin (m i)) is) (fun _ => 0) (fun _ => 0)
        rw [h0] at this
        rw [← show k * 1 + 0 * sum (words [false, true] is.length) (fun _ => (0 : Rat)) +
          0 * sum (words [false, true] is.length) (fun _ => (0 : Rat)) = k by grind, ← this]
        apply sum_congr
        intro w _
        simp only [run]
        rw [hk, ea]
        grind
      · have := lin3 (words [false, true] is.length) (k * (σ - a)) k 0
          (run (fun i => coin (m i)) is)
          (fun o => run (fun i => coin (m i)) is o * (score o - M)) (fun _ => 0)
        rw [h0, h1] at this
        rw [← show k * (σ - a) * 1 + k * 0 +
          0 * sum (words [false, true] is.length) (fun _ => (0 : Rat)) = k * (σ - a) by grind,
          ← this]
        apply sum_congr
        intro w _
        simp only [run, score]
        rw [hk, ea, hσ]
        grind
      · have := lin3 (words [false, true] is.length) (k * ((σ - a) * (σ - a))) (2 * k * (σ - a)) k
          (run (fun i => coin (m i)) is)
          (fun o => run (fun i => coin (m i)) is o * (score o - M))
          (fun o => run (fun i => coin (m i)) is o * ((score o - M) * (score o - M)))
        rw [h0, h1, h2] at this
        rw [← show k * ((σ - a) * (σ - a)) * 1 + 2 * k * (σ - a) * 0 +
          k * sum is (fun i => 1 - m i * m i) =
          k * ((σ - a) * (σ - a)) + k * sum is (fun i => 1 - m i * m i) by grind, ← this]
        apply sum_congr
        intro w _
        simp only [run, score]
        rw [hk, ea, hσ]
        grind
    obtain ⟨f0, f1, f2⟩ := step false (-1) rfl ((1 - a) / 2) (by simp [coin])
    obtain ⟨t0, t1, t2⟩ := step true 1 rfl ((1 + a) / 2) (by simp [coin])
    intro L ws
    change sum (words [false, true] (is.length + 1)) _ = 1 ∧
      sum (words [false, true] (is.length + 1)) _ = 0 ∧
      sum (words [false, true] (is.length + 1)) _ = _
    rw [split, split, split, sum_cons, ← eM, ← ea]
    change _ + _ = 1 ∧ _ + _ = 0 ∧ _ + _ = _
    rw [f0, f1, f2, t0, t1, t2]
    have e7 : sum (i :: is) (fun i => 1 - m i * m i) =
        1 - a * a + sum is fun i => 1 - m i * m i := by rw [ea]; rfl
    rw [e7]
    clear step f0 f1 f2 t0 t1 t2 h0 h1 h2 e7
    generalize (sum is fun i => 1 - m i * m i) = V
    refine ⟨by grind, by grind, by grind⟩

/-- Chebyshev sul punteggio: la massa degli scarti quadratici almeno `θ`,
moltiplicata per `θ`, non supera la varianza `Σ (1 − mᵢ²)`. -/
theorem chebyshev (m : ι → Rat) (hm : ∀ i, m i * m i ≤ 1) (is : List ι) (θ : Rat) :
    let L := run (fun i => coin (m i)) is
    θ * sum (words [false, true] is.length) (fun o =>
      if θ ≤ (score o - sum is m) * (score o - sum is m) then L o else 0) ≤
      sum is fun i => 1 - m i * m i := by
  intro L
  rw [← (moments m is).2.2, ← sum_mul]
  apply sum_le
  intro o _
  have l0 : 0 ≤ L o := run_nonneg _ (fun i => coin_nonneg (hm i)) is o
  split
  · rename_i h
    have := Rat.mul_le_mul_of_nonneg_left h l0
    grind
  · have := Rat.mul_nonneg l0 (sq_nonneg (score o - sum is m))
    grind

end Universe.FiniteIdentifiability
