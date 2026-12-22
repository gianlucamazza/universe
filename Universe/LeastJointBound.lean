/-
Il minimo del limite congiunto a errori individuali fissati.

Due lettori binari sbagliano ciascuno con probabilità `e` in entrambi i rami.
Resta libera, ramo per ramo, la probabilità che sbaglino insieme: `a` nel
ramo 0 e `b` nel ramo 1. La famiglia speculare `a = b` ha minimo `4e²`.
Con correlazioni diverse nei due rami il limite su V² scende a `e(1 − 2e)`
quando `e ≥ 1/6`: per `e = 9/25` vale `63/625`, non `324/625`. Questo
valore non è la norma di alcun numero di ℚ(i): nessuno stato lo raggiunge,
ma una successione esplicita di stati lo avvicina quanto si vuole.
-/
import Universe.ReaderIndependence

namespace Universe.LeastJointBound

open Universe.Ring Universe.JointReaders Universe.ReaderIndependence
open Universe.LocalRecovery (normSq normSq_nonneg normSq_eq_zero normSq_mul)

/-- Legge congiunta delle due letture nel ramo `branch`: ogni lettore sbaglia
con probabilità `e`, entrambi insieme con probabilità `c`. -/
def law (e c : Rat) (branch : Bool) (z : Bool × Bool) : Rat :=
  if z.1 = branch then (if z.2 = branch then 1 - 2*e + c else e - c)
  else (if z.2 = branch then e - c else c)

/-- Le letture individuali non dipendono dalla correlazione `c`. -/
theorem fixed_marginals (e c : Rat) (branch bit : Bool) :
    let one := if bit = branch then 1 - e else e
    law e c branch (bit, false) + law e c branch (bit, true) = one ∧
    law e c branch (false, bit) + law e c branch (true, bit) = one := by
  cases branch <;> cases bit <;> simp [law] <;> grind

/-- Per `e = 9/25` la famiglia speculare è quella di `ReaderIndependence`. -/
theorem law_eq_errors (w : Rat) (branch : Bool) (z : Bool × Bool) :
    law (9/25) w branch z = errors w branch z := by
  simp only [law, errors]
  grind

private theorem mul_le_of_sq {x y m : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 ≤ m)
    (h1 : m ≤ x * x) (h2 : m ≤ y * y) : m ≤ x * y := by
  apply le_of_sq (Rat.mul_nonneg hx hy)
  have e1 := Rat.mul_le_mul_of_nonneg_right h1 hm
  have e2 := Rat.mul_le_mul_of_nonneg_left h2 (sq_nonneg x)
  grind

private theorem unpack {P Q : Bool × Bool → Rat} {t : Rat} (h : Upper outcomes P Q t) :
    ∃ r1 r2 r3 r4 : Rat, 0 ≤ r1 ∧ 0 ≤ r2 ∧ 0 ≤ r3 ∧ 0 ≤ r4 ∧
      P (false, false) * Q (false, false) ≤ r1 * r1 ∧
      P (false, true) * Q (false, true) ≤ r2 * r2 ∧
      P (true, false) * Q (true, false) ≤ r3 * r3 ∧
      P (true, true) * Q (true, true) ≤ r4 * r4 ∧ r1 + r2 + r3 + r4 ≤ t := by
  obtain ⟨r, hr, ht⟩ := h
  have h1 := hr (false, false) (by decide)
  have h2 := hr (false, true) (by decide)
  have h3 := hr (true, false) (by decide)
  have h4 := hr (true, true) (by decide)
  refine ⟨_, _, _, _, h1.1, h2.1, h3.1, h4.1, h1.2, h2.2, h3.2, h4.2, ?_⟩
  change r (false, false) + (r (false, true) + (r (true, false) + (r (true, true) + 0))) ≤ t at ht
  grind

private theorem pack {P Q : Bool × Bool → Rat} {t : Rat} (r : Bool × Bool → Rat)
    (h1 : 0 ≤ r (false, false) ∧ P (false, false) * Q (false, false) ≤
      r (false, false) * r (false, false))
    (h2 : 0 ≤ r (false, true) ∧ P (false, true) * Q (false, true) ≤
      r (false, true) * r (false, true))
    (h3 : 0 ≤ r (true, false) ∧ P (true, false) * Q (true, false) ≤
      r (true, false) * r (true, false))
    (h4 : 0 ≤ r (true, true) ∧ P (true, true) * Q (true, true) ≤
      r (true, true) * r (true, true))
    (ht : r (false, false) + r (false, true) + r (true, false) + r (true, true) ≤ t) :
    Upper outcomes P Q t := by
  refine ⟨r, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, y⟩ := z
    cases x <;> cases y <;> assumption
  · change r (false, false) + (r (false, true) + (r (true, false) + (r (true, true) + 0))) ≤ t
    grind

/-- Minorante polinomiale del quadrato di ogni maggiorante: è esatto nei
vertici `(0,0)`, `(0,e)`, `(e,0)` e più debole altrove. -/
theorem quadratic_bound (e a b t : Rat) (hae : a ≤ e) (hbe : b ≤ e)
    (h : Upper outcomes (law e a false) (law e b true) t) :
    4*e*e + (1 - 6*e)*(a + b) + 6*a*b ≤ t*t := by
  obtain ⟨r1, r2, r3, r4, n1, n2, n3, n4, c1, c2, c3, c4, ht⟩ := unpack h
  simp [law] at c1 c2 c3 c4
  have m := mul_le_of_sq n2 n3
    (Rat.mul_nonneg (show 0 ≤ e - a by grind) (show 0 ≤ e - b by grind)) c2 c3
  have s : (r1 + r2 + r3 + r4) * (r1 + r2 + r3 + r4) ≤ t * t := by
    have s0 : 0 ≤ r1 + r2 + r3 + r4 := by grind
    have e1 := Rat.mul_le_mul_of_nonneg_left ht s0
    have e2 := Rat.mul_le_mul_of_nonneg_right ht (Rat.le_trans s0 ht)
    grind
  have p12 := Rat.mul_nonneg n1 n2
  have p13 := Rat.mul_nonneg n1 n3
  have p14 := Rat.mul_nonneg n1 n4
  have p24 := Rat.mul_nonneg n2 n4
  have p34 := Rat.mul_nonneg n3 n4
  grind

/-- Il minimo assoluto: nessuna correlazione degli errori porta il limite su
V² sotto `min(4e², e(1 − 2e))`. -/
theorem least_bound (e a b t : Rat) (ha : 0 ≤ a) (hae : a ≤ e) (hb : 0 ≤ b) (hbe : b ≤ e)
    (he : 2*e ≤ 1) (h : Upper outcomes (law e a false) (law e b true) t) :
    min (4*e*e) (e*(1 - 2*e)) ≤ t*t := by
  have q := quadratic_bound e a b t hae hbe h
  have p1 := Rat.mul_nonneg ha hb
  have p2 := Rat.mul_nonneg (show 0 ≤ e - a by grind) hb
  have p3 := Rat.mul_nonneg ha (show 0 ≤ e - b by grind)
  have p4 := Rat.mul_nonneg (show 0 ≤ e - a by grind) (show 0 ≤ e - b by grind)
  have p5 := Rat.mul_nonneg (show 0 ≤ a + b by grind) (show 0 ≤ 1 - 2*e by grind)
  rcases (Rat.le_total : 6*e ≤ 1 ∨ 1 ≤ 6*e) with k | k
  · have p6 := Rat.mul_nonneg (show 0 ≤ a + b by grind) (show 0 ≤ 1 - 6*e by grind)
    grind
  · rcases (Rat.le_total : a + b ≤ e ∨ e ≤ a + b) with j | j
    · have p6 := Rat.mul_nonneg (show 0 ≤ e - (a + b) by grind) (show 0 ≤ 6*e - 1 by grind)
      grind
    · grind

/-- Il minimo è il migliore possibile: `2e` è il limite esatto in `(0,0)`, e in
`(0,e)` ogni razionale di quadrato almeno `e(1 − 2e)` è un maggiorante. -/
theorem least_attained (e : Rat) (h0 : 0 ≤ e) :
    Exact outcomes (law e 0 false) (law e 0 true) (2*e) ∧
    ∀ s, 0 ≤ s → e*(1 - 2*e) ≤ s*s → Upper outcomes (law e 0 false) (law e e true) s := by
  refine ⟨⟨⟨fun z => if z.1 = z.2 then 0 else e, ?_, ?_⟩, ?_⟩, fun s s0 hs => ?_⟩
  · intro z hz
    obtain ⟨x, y⟩ := z
    cases x <;> cases y <;> simp [law] <;> grind
  · change 2*e ≤ 0 + (e + (e + (0 + 0)))
    grind
  · apply pack (fun z => if z.1 = z.2 then 0 else e) <;> simp [law] <;> grind
  · apply pack (fun z => if z = (false, false) then s else 0) <;> simp [law] <;> grind

/-- Regressione sulla famiglia speculare `a = b`: lì il minimo è `4e²`, in
`a = 0`, per ogni errore `e ≤ 1/2`. -/
theorem mirrored_least (e a t : Rat) (ha : 0 ≤ a) (hae : a ≤ e) (he : 2*e ≤ 1)
    (h : Upper outcomes (law e a false) (law e a true) t) : 2*e ≤ t ∧ 4*e*e ≤ t*t := by
  obtain ⟨r1, r2, r3, r4, n1, n2, n3, n4, c1, c2, c3, c4, ht⟩ := unpack h
  simp [law] at c1 c2 c3 c4
  have k := Rat.mul_nonneg ha (show 0 ≤ 1 - 2*e by grind)
  have g1 : a ≤ r1 := le_of_sq n1 (by grind)
  have g4 : a ≤ r4 := le_of_sq n4 (by grind)
  have g2 : e - a ≤ r2 := le_of_sq n2 c2
  have g3 : e - a ≤ r3 := le_of_sq n3 c3
  have l : 2*e ≤ t := by grind
  refine ⟨l, ?_⟩
  have e1 := Rat.mul_le_mul_of_nonneg_left l (show 0 ≤ 2*e by grind)
  have e2 := Rat.mul_le_mul_of_nonneg_right l (show 0 ≤ t by grind)
  grind

/-! Il valore `63/625` non è una norma di ℚ(i). -/

private theorem mod_seven (a b : Int) (h : (a*a + b*b) % 7 = 0) : a % 7 = 0 := by
  rw [Int.add_emod, Int.mul_emod, Int.mul_emod b] at h
  have ha : a % 7 = 0 ∨ a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 3 ∨ a % 7 = 4 ∨ a % 7 = 5 ∨
    a % 7 = 6 := by omega
  have hb : b % 7 = 0 ∨ b % 7 = 1 ∨ b % 7 = 2 ∨ b % 7 = 3 ∨ b % 7 = 4 ∨ b % 7 = 5 ∨
    b % 7 = 6 := by omega
  rcases ha with e|e|e|e|e|e|e <;> rcases hb with f|f|f|f|f|f|f <;> rw [e, f] at h <;> omega

private theorem descent (a b c : Int) (hc : 0 < c) (h : a*a + b*b = 7*c*c) : False := by
  have hm : (a*a + b*b) % 7 = 0 := by rw [h, Int.mul_assoc]; omega
  have ha : a = 7 * (a / 7) := by have := mod_seven a b hm; omega
  have hb : b = 7 * (b / 7) := by
    have := mod_seven b a (by rw [Int.add_comm]; exact hm)
    omega
  have k : c*c = 7*((a/7)*(a/7) + (b/7)*(b/7)) := by
    rw [ha, hb] at h
    grind
  have h7 := mod_seven c 0 (by rw [k]; omega)
  have he : c = 7 * (c/7) := by omega
  exact descent (a/7) (b/7) (c/7) (by omega) (by rw [he] at k; grind)
termination_by c.toNat
decreasing_by omega

private theorem clear_den (x : Rat) : x * (↑(x.den : Int) : Rat) = ↑x.num := by
  have hn : (↑(x.den : Int) : Rat) ≠ 0 := by
    intro e
    have := Rat.intCast_inj.mp (show (↑(x.den : Int) : Rat) = ↑(0:Int) from e)
    have := x.den_pos
    omega
  have e := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div] at e
  exact (congrArg (fun r : Rat => r * (↑(x.den : Int) : Rat)) e.symm).trans
    (Rat.div_mul_cancel hn)

/-- `63 = 7 · 3²` non è somma di due quadrati razionali. -/
theorem not_norm (a b : Rat) : a*a + b*b ≠ 63/625 := by
  intro h
  have hp := Int.natCast_pos.mpr a.den_pos
  have hq := Int.natCast_pos.mpr b.den_pos
  apply descent (25*a.num*b.den) (25*b.num*a.den) (3*((a.den : Int)*b.den))
    (Int.mul_pos (by decide) (Int.mul_pos hp hq))
  apply Rat.intCast_inj.mp
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat, ← clear_den a, ← clear_den b]
  have k : 625*(a*a + b*b) = 63 := by rw [h]; decide +kernel
  grind

/-- Il punto asimmetrico per `e = 9/25`: nel ramo 0 gli errori non sono mai
simultanei, nel ramo 1 lo sono sempre. Le letture individuali sono quelle
della famiglia speculare. I maggioranti razionali sono esattamente i `t ≥ 0`
con `t² > 63/625`: il limite su V² è `63/625`, sotto `324/625`. -/
theorem asymmetric_point :
    let P := law (9/25) 0 false
    let Q := law (9/25) (9/25) true
    let P' := errors 0 false
    let Q' := errors 0 true
    (∀ bit, P (bit, false) + P (bit, true) = P' (bit, false) + P' (bit, true) ∧
      P (false, bit) + P (true, bit) = P' (false, bit) + P' (true, bit) ∧
      Q (bit, false) + Q (bit, true) = Q' (bit, false) + Q' (bit, true) ∧
      Q (false, bit) + Q (true, bit) = Q' (false, bit) + Q' (true, bit)) ∧
    (∀ t, Upper outcomes P Q t ↔ 0 ≤ t ∧ 63/625 < t*t) ∧
    (63/625 : Rat) < 324/625 := by
  refine ⟨by decide +kernel, fun t => ⟨fun h => ?_, fun h => ?_⟩, by decide +kernel⟩
  · have q := quadratic_bound (9/25) 0 (9/25) t (by decide +kernel) (by decide +kernel) h
    obtain ⟨r, hr, ht⟩ := h
    have n := sum_nonneg outcomes r fun x hx => (hr x hx).1
    have ne := not_norm t 0
    grind
  · exact (least_attained (9/25) (by decide +kernel)).2 t h.1 (by grind)

/-! Stati su ℚ(i) con la tabella asimmetrica. -/

open Universe.FragmentBudget Universe.Interference Universe.Identifiability

/-- Masse della coppia di letture dei siti 0 e 1; `pick` sceglie il ramo. -/
def readings (rows : List Row) (pick : Row → Gauss) (z : Bool × Bool) : Rat :=
  sum rows fun r => if (r.bits 0, r.bits 1) = z then weight (pick r) else 0

private theorem sum_zero {α : Type} (s : List α) (f : α → Rat) (h : ∀ i ∈ s, 0 ≤ f i)
    (e : sum s f = 0) : ∀ i ∈ s, f i = 0 := by
  have z : sum s (fun _ => (0 : Rat)) = 0 := by
    have := sum_mul s 0 f
    simp only [Rat.zero_mul] at this
    exact this
  intro i hi
  exact (sum_tight s (fun _ => 0) f h (z.trans e.symm) i hi).symm

private theorem weight_zero {a : Gauss} (h : weight a = 0) : a = 0 :=
  normSq_eq_zero h

private def shares (rows : List Row) : List (Share (Bool × Bool)) :=
  rows.map fun r =>
    ⟨(r.bits 0, r.bits 1), r.u.conj * r.v, weight r.u, weight r.v,
      weight_nonneg _, weight_nonneg _, by
        rw [normSq_mul,
          show normSq r.u.conj = weight r.u by simp [normSq, weight, Gauss.conj]; grind]
        exact Rat.le_refl⟩

/-- Se una sola coppia di letture ha massa in entrambi i rami, il guadagno è
limitato dal prodotto delle sue due masse, senza radici. -/
theorem single_outcome (rows : List Row) (z0 : Bool × Bool)
    (h : ∀ z, z ≠ z0 → readings rows Row.u z * readings rows Row.v z = 0) :
    weight (overlap (view rows blind)) ≤ readings rows Row.u z0 * readings rows Row.v z0 := by
  have e1 : gain (shares rows) = overlap (view rows blind) := by
    clear h
    induction rows with
    | nil => rfl
    | cons r s ih => exact congrArg (r.u.conj * r.v + ·) ih
  have e2 (z) : massP (shares rows) z = readings rows Row.u z := by
    unfold shares massP readings
    clear h e1
    induction rows with
    | nil => rfl
    | cons r s ih => exact congrArg ((if (r.bits 0, r.bits 1) = z then weight r.u else 0) + ·) ih
  have e3 (z) : massQ (shares rows) z = readings rows Row.v z := by
    unfold shares massQ readings
    clear h e1 e2
    induction rows with
    | nil => rfl
    | cons r s ih => exact congrArg ((if (r.bits 0, r.bits 1) = z then weight r.v else 0) + ·) ih
  have dead : ∀ r ∈ rows, (r.bits 0, r.bits 1) ≠ z0 → r.u.conj * r.v = 0 := by
    intro r hr ne
    have nn (pick : Row → Gauss) : ∀ i ∈ rows,
        0 ≤ if (i.bits 0, i.bits 1) = (r.bits 0, r.bits 1) then weight (pick i) else 0 := by
      intro i _
      split
      · exact weight_nonneg _
      · exact Rat.le_refl
    rcases Rat.mul_eq_zero.mp (h _ ne) with k | k
    · have := sum_zero rows _ (nn Row.u) k r hr
      simp only [↓reduceIte] at this
      rw [weight_zero this, show Gauss.conj 0 = 0 by decide +kernel, Gauss.zero_mul]
    · have := sum_zero rows _ (nn Row.v) k r hr
      simp only [↓reduceIte] at this
      rw [weight_zero this, Gauss.mul_zero]
  have e4 : gain (shares rows) = gainAt (shares rows) z0 := by
    clear h e1 e2 e3
    induction rows with
    | nil => rfl
    | cons r s ih =>
      have t := ih fun q hq => dead q (List.mem_cons_of_mem _ hq)
      have d := dead r (List.mem_cons_self ..)
      change r.u.conj * r.v + gain (shares s) =
        (if (r.bits 0, r.bits 1) = z0 then r.u.conj * r.v else 0) + gainAt (shares s) z0
      rw [t]
      split
      · rfl
      · rw [d (by assumption)]
  have b := bin (shares rows) z0
  rw [← e4, e1, e2, e3] at b
  exact b

/-- Nessuno stato su ℚ(i) con la tabella asimmetrica raggiunge `63/625`. -/
theorem never_reached (rows : List Row)
    (hu : ∀ z, readings rows Row.u z = law (9/25) 0 false z)
    (hv : ∀ z, readings rows Row.v z = law (9/25) (9/25) true z) :
    weight (overlap (view rows blind)) < 63/625 := by
  have b := single_outcome rows (false, false) (by
    intro z hz
    rw [hu, hv]
    obtain ⟨x, y⟩ := z
    cases x <;> cases y <;> first | exact absurd rfl hz | decide +kernel)
  rw [hu, hv] at b
  have ne := not_norm (overlap (view rows blind)).re (overlap (view rows blind)).im
  have k : law (9/25) 0 false (false, false) * law (9/25) (9/25) true (false, false) = 63/625 := by
    decide +kernel
  unfold weight at b ⊢
  grind

private def bits (a b h : Bool) (i : Nat) : Bool :=
  if i = 0 then a else if i = 1 then b else if i = 2 then h else false

/-- Stati con la tabella asimmetrica, uno per ogni punto razionale di
`x² + 3z² = 7`. Il sito 2 è un registro che nessuno legge. -/
def near (x z : Rat) : List Row :=
  [⟨bits false false false, ⟨x/5, z/5⟩, ⟨3/5, 0⟩⟩, ⟨bits false false true, ⟨z/5, z/5⟩, 0⟩,
   ⟨bits false true false, ⟨3/5, 0⟩, 0⟩, ⟨bits true false false, ⟨3/5, 0⟩, 0⟩,
   ⟨bits true true false, 0, ⟨4/5, 0⟩⟩]

/-- Lo stato `near x z` ha gli errori individuali `9/25`, la tabella
asimmetrica e visibilità `63/625 − 18 z²/625`. -/
theorem near_value (x z : Rat) (h : x*x + 3*(z*z) = 7) :
    Normalized (view (near x z) blind) ∧
    total wrong (view (near x z) (reader 0)) = 2 * (9/25) ∧
    total wrong (view (near x z) (reader 1)) = 2 * (9/25) ∧
    (∀ y, readings (near x z) Row.u y = law (9/25) 0 false y) ∧
    (∀ y, readings (near x z) Row.v y = law (9/25) (9/25) true y) ∧
    weight (overlap (view (near x z) blind)) = 63/625 - 18/625 * (z*z) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [near, view, total, weight]; grind
  · simp [near, view, total, weight]; grind
  · simp [near, view, total, weight, wrong, reader, bits]; grind
  · simp [near, view, total, weight, wrong, reader, bits]; grind
  · rintro ⟨a, b⟩
    cases a <;> cases b <;> simp [near, readings, sum, weight, bits, law] <;> grind
  · rintro ⟨a, b⟩
    cases a <;> cases b <;> simp [near, readings, sum, weight, bits, law] <;> grind
  · simp [near, view, total, weight, overlap, cross, Gauss.conj]; grind

/-- Uno stato esplicito oltre `62/625`. -/
theorem above_62 :
    weight (overlap (view (near (82/31) (1/31)) blind)) = 63/625 - 18/600625 ∧
    (62/625 : Rat) < 63/625 - 18/600625 := by
  refine ⟨?_, by decide +kernel⟩
  rw [(near_value _ _ (by decide +kernel)).2.2.2.2.2]
  decide +kernel

/-! Approssimazioni razionali di `√7` dall'equazione di Pell `p² − 7q² = 1`. -/

private def pell : Nat → Rat × Rat
  | 0 => (8, 3)
  | n + 1 => (8 * (pell n).1 + 21 * (pell n).2, 3 * (pell n).1 + 8 * (pell n).2)

private theorem pell_spec (n : Nat) :
    (pell n).1 * (pell n).1 - 7 * ((pell n).2 * (pell n).2) = 1 ∧ 0 ≤ (pell n).1 ∧
      (n : Rat) + 1 ≤ (pell n).2 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have n0 : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
    simp only [pell]
    refine ⟨by grind, by grind, by grind⟩

/-- Punti razionali di `x² + 3z² = 7` con `z` piccolo quanto si vuole. -/
theorem small_points (n : Nat) :
    ∃ x z : Rat, x*x + 3*(z*z) = 7 ∧ 0 < z ∧ z ≤ 1 ∧ ((n : Rat) + 1) * z ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := pell_spec n
  generalize (pell n).1 = p at h1 h2 h3
  generalize (pell n).2 = q at h1 h3
  have n0 : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  let E := p*p - 4*p*q + 7*(q*q)
  let N := -2*(p*p) + 14*p*q - 14*(q*q)
  have s1 := sq_nonneg (p - 2*q)
  have s2 := Rat.mul_nonneg (show 0 ≤ q - 1 by grind) (show 0 ≤ q by grind)
  have hE : (n : Rat) + 1 ≤ E := by grind
  have hz : E ≠ 0 := by grind
  have hi : E * E⁻¹ = 1 := Rat.mul_inv_cancel _ hz
  have id : N*N + 3 = 7*(E*E) := by grind
  have pos : 0 < E⁻¹ := by
    apply Classical.byContradiction
    intro k
    have := Rat.mul_nonneg (show 0 ≤ E by grind) (show 0 ≤ -E⁻¹ by grind)
    grind
  have le := Rat.mul_le_mul_of_nonneg_right hE (Rat.le_of_lt pos)
  refine ⟨N * E⁻¹, E⁻¹, ?_, pos, ?_, by grind⟩
  · calc
      _ = (N*N + 3) * (E⁻¹ * E⁻¹) := by grind
      _ = 7 * ((E * E⁻¹) * (E * E⁻¹)) := by rw [id]; grind
      _ = 7 := by rw [hi]; decide +kernel
  · have := Rat.mul_nonneg n0 (Rat.le_of_lt pos)
    grind

/-- Il valore `63/625` è l'estremo superiore, mai raggiunto: per ogni `n`
uno stato con la tabella asimmetrica dista da esso meno di `1/(n+1)`. -/
theorem approached (n : Nat) :
    ∃ rows : List Row, Normalized (view rows blind) ∧
      total wrong (view rows (reader 0)) = 2 * (9/25) ∧
      total wrong (view rows (reader 1)) = 2 * (9/25) ∧
      (∀ y, readings rows Row.u y = law (9/25) 0 false y) ∧
      (∀ y, readings rows Row.v y = law (9/25) (9/25) true y) ∧
      weight (overlap (view rows blind)) < 63/625 ∧
      ((n : Rat) + 1) * (63/625 - weight (overlap (view rows blind))) < 1 := by
  obtain ⟨x, z, h, z0, z1, hn⟩ := small_points n
  obtain ⟨a, b, c, d, e, f⟩ := near_value x z h
  refine ⟨near x z, a, b, c, d, e, never_reached _ d e, ?_⟩
  rw [f]
  have k := Rat.mul_le_mul_of_nonneg_right hn (Rat.le_of_lt z0)
  grind

end Universe.LeastJointBound
