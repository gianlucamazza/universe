/-
Indipendenza condizionata: il limite congiunto fattorizza esattamente.
Senza questa ipotesi il prodotto dei limiti individuali non è né un
maggiorante né un minorante, anche a parità di letture individuali.
-/
import Universe.JointReaders

namespace Universe.ReaderIndependence

open Universe.Ring Universe.JointReaders

variable {X Y : Type}

/-- `s` minora `Σ √(P Q)`: radici per difetto. -/
def Lower (xs : List X) (P Q : X → Rat) (s : Rat) : Prop :=
  ∃ r, (∀ x ∈ xs, 0 ≤ r x ∧ r x * r x ≤ P x * Q x) ∧ s ≤ sum xs r

/-- `t` è esattamente `Σ √(P Q)`. -/
def Exact (xs : List X) (P Q : X → Rat) (t : Rat) : Prop := Lower xs P Q t ∧ Upper xs P Q t

theorem lower_le_upper {xs : List X} {P Q : X → Rat} {s t : Rat}
    (hs : Lower xs P Q s) (ht : Upper xs P Q t) : s ≤ t := by
  obtain ⟨a, ha, h1⟩ := hs
  obtain ⟨b, hb, h2⟩ := ht
  refine Rat.le_trans h1 (Rat.le_trans (sum_le _ _ _ fun x hx => ?_) h2)
  exact le_of_sq (hb x hx).1 (Rat.le_trans (ha x hx).2 (hb x hx).2)

theorem exact_unique {xs : List X} {P Q : X → Rat} {s t : Rat}
    (hs : Exact xs P Q s) (ht : Exact xs P Q t) : s = t :=
  Rat.le_antisymm (lower_le_upper hs.1 ht.2) (lower_le_upper ht.1 hs.2)

/-! Coppie di esiti. -/

def pairs (xs : List X) (ys : List Y) : List (X × Y) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

theorem sum_append {α : Type} (s t : List α) (f : α → Rat) :
    sum (s ++ t) f = sum s f + sum t f := by
  induction s with
  | nil => exact (Rat.zero_add _).symm
  | cons i s ih => rw [List.cons_append, sum_cons, sum_cons, ih]; grind

theorem sum_map {α β : Type} (s : List α) (g : α → β) (f : β → Rat) :
    sum (s.map g) f = sum s fun i => f (g i) := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [List.map_cons, sum_cons, sum_cons, ih]

theorem sum_flatMap {α β : Type} (s : List α) (g : α → List β) (f : β → Rat) :
    sum (s.flatMap g) f = sum s fun i => sum (g i) f := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [List.flatMap_cons, sum_append, sum_cons, ih]

theorem sum_pairs (xs : List X) (ys : List Y) (f : X × Y → Rat) :
    sum (pairs xs ys) f = sum xs fun x => sum ys fun y => f (x, y) := by
  unfold pairs
  rw [sum_flatMap]
  exact sum_congr _ _ _ fun x _ => sum_map _ _ _

theorem mem_pairs {xs : List X} {ys : List Y} {z : X × Y} :
    z ∈ pairs xs ys ↔ z.1 ∈ xs ∧ z.2 ∈ ys := by
  obtain ⟨x, y⟩ := z
  simp [pairs]

theorem sum_product (xs : List X) (ys : List Y) (f : X → Rat) (g : Y → Rat) :
    (sum xs fun x => sum ys fun y => f x * g y) = sum xs f * sum ys g := by
  rw [sum_congr xs _ (fun x => sum ys g * f x) fun x _ => by rw [sum_mul, Rat.mul_comm],
    sum_mul, Rat.mul_comm]

private theorem cover_mul {a b r s : Rat} (hb : 0 ≤ b) (h : a ≤ r * r) (k : b ≤ s * s) :
    a * b ≤ (r * s) * (r * s) := by
  have h1 := Rat.mul_le_mul_of_nonneg_right h hb
  have h2 := Rat.mul_le_mul_of_nonneg_left k (sq_nonneg r)
  grind

/-- Per letture condizionatamente indipendenti i maggioranti si moltiplicano. -/
theorem upper_mul (xs : List X) (ys : List Y) (P Q : X → Rat) (P' Q' : Y → Rat)
    (nn : ∀ y ∈ ys, 0 ≤ P' y * Q' y) (s t : Rat)
    (hs : Upper xs P Q s) (ht : Upper ys P' Q' t) :
    Upper (pairs xs ys) (fun z => P z.1 * P' z.2) (fun z => Q z.1 * Q' z.2) (s * t) := by
  obtain ⟨a, ha, h1⟩ := hs
  obtain ⟨b, hb, h2⟩ := ht
  refine ⟨fun z => a z.1 * b z.2, ?_, ?_⟩
  · intro z hz
    obtain ⟨hx, hy⟩ := mem_pairs.mp hz
    refine ⟨Rat.mul_nonneg (ha _ hx).1 (hb _ hy).1, ?_⟩
    have := cover_mul (nn _ hy) (ha _ hx).2 (hb _ hy).2
    grind
  · rw [sum_pairs, sum_product]
    have n1 := sum_nonneg xs a fun x hx => (ha x hx).1
    have n2 := sum_nonneg ys b fun y hy => (hb y hy).1
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h2 n1)
      (Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_trans n2 h2))

theorem lower_mul (xs : List X) (ys : List Y) (P Q : X → Rat) (P' Q' : Y → Rat)
    (s t : Rat) (s0 : 0 ≤ s) (hs : Lower xs P Q s) (ht : Lower ys P' Q' t) :
    Lower (pairs xs ys) (fun z => P z.1 * P' z.2) (fun z => Q z.1 * Q' z.2) (s * t) := by
  obtain ⟨a, ha, h1⟩ := hs
  obtain ⟨b, hb, h2⟩ := ht
  refine ⟨fun z => a z.1 * b z.2, ?_, ?_⟩
  · intro z hz
    obtain ⟨hx, hy⟩ := mem_pairs.mp hz
    refine ⟨Rat.mul_nonneg (ha _ hx).1 (hb _ hy).1, ?_⟩
    have e1 := Rat.mul_le_mul_of_nonneg_right (ha _ hx).2 (sq_nonneg (b z.2))
    have e2 := Rat.mul_le_mul_of_nonneg_left (hb _ hy).2
      (Rat.le_trans (sq_nonneg (a z.1)) (ha _ hx).2)
    grind
  · rw [sum_pairs, sum_product]
    have n2 := sum_nonneg ys b fun y hy => (hb y hy).1
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h2 s0)
      (Rat.mul_le_mul_of_nonneg_right h1 n2)

/-- Fattorizzazione esatta del limite per due osservatori indipendenti. -/
theorem exact_mul (xs : List X) (ys : List Y) (P Q : X → Rat) (P' Q' : Y → Rat)
    (nn : ∀ y ∈ ys, 0 ≤ P' y * Q' y) (s t : Rat) (s0 : 0 ≤ s)
    (hs : Exact xs P Q s) (ht : Exact ys P' Q' t) :
    Exact (pairs xs ys) (fun z => P z.1 * P' z.2) (fun z => Q z.1 * Q' z.2) (s * t) :=
  ⟨lower_mul _ _ _ _ _ _ _ _ s0 hs.1 ht.1, upper_mul _ _ _ _ _ _ nn _ _ hs.2 ht.2⟩

/-! Un numero arbitrario di osservatori, anche diversi fra loro. -/

structure Reader (X : Type) where
  P : X → Rat
  Q : X → Rat
  nonneg : ∀ x, 0 ≤ P x * Q x

def words (xs : List X) : Nat → List (List X)
  | 0 => [[]]
  | k + 1 => xs.flatMap fun x => (words xs k).map (x :: ·)

def law (f : Reader X → X → Rat) : List (Reader X) → List X → Rat
  | [], [] => 1
  | r :: rs, x :: w => f r x * law f rs w
  | _, _ => 0

private theorem law_nonneg (rs : List (Reader X)) (w : List X) :
    0 ≤ law Reader.P rs w * law Reader.Q rs w := by
  induction rs generalizing w with
  | nil => cases w <;> simp only [law] <;> decide +kernel
  | cons r rs ih =>
    cases w with
    | nil => simp only [law]; decide +kernel
    | cons x w =>
      have := Rat.mul_nonneg (r.nonneg x) (ih w)
      simp only [law]
      grind

/-- Con `k` osservatori condizionatamente indipendenti il limite è il prodotto. -/
theorem many (xs : List X) (rs : List (Reader X)) (t : Reader X → Rat)
    (h : ∀ r ∈ rs, Upper xs r.P r.Q (t r)) :
    Upper (words xs rs.length) (law Reader.P rs) (law Reader.Q rs)
      (rs.foldr (fun r a => t r * a) 1) := by
  induction rs with
  | nil =>
    refine ⟨fun _ => 1, ?_, (show (1 + 0 : Rat) ≤ 1 by decide +kernel)⟩
    intro w hw
    rw [List.mem_singleton.mp hw]
    exact (show (0 : Rat) ≤ 1 ∧ (1 * 1 : Rat) ≤ 1 * 1 by decide +kernel)
  | cons r rs ih =>
    obtain ⟨a, ha, h1⟩ := h r (List.mem_cons_self ..)
    obtain ⟨b, hb, h2⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    let c : List X → Rat := fun w => match w with | [] => 0 | x :: w => a x * b w
    refine ⟨c, ?_, ?_⟩
    · intro w hw
      obtain ⟨x, hx, hw⟩ := List.mem_flatMap.mp hw
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
      refine ⟨Rat.mul_nonneg (ha x hx).1 (hb w' hw').1, ?_⟩
      have := cover_mul (law_nonneg rs w') (ha x hx).2 (hb w' hw').2
      simp only [law, c]
      grind
    · change sum (xs.flatMap _) c ≤ t r * _
      rw [sum_flatMap, sum_congr xs _ (fun x => sum (words xs rs.length) fun w => a x * b w)
        fun x _ => sum_map (words xs rs.length) (x :: ·) c, sum_product]
      have n1 := sum_nonneg xs a fun x hx => (ha x hx).1
      have n2 := sum_nonneg _ b fun y hy => (hb y hy).1
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h2 n1)
        (Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_trans n2 h2))

/-! Controesempi. Due osservatori binari con errore individuale `9/25`. -/

def outcomes : List (Bool × Bool) := pairs [false, true] [false, true]

/-- `w` è la probabilità, in ogni ramo, che entrambi sbaglino. -/
def errors (w : Rat) (branch : Bool) (z : Bool × Bool) : Rat :=
  if z.1 = branch then (if z.2 = branch then 7/25 + w else 9/25 - w)
  else (if z.2 = branch then 9/25 - w else w)

/-- La famiglia ha gli stessi marginali per ogni `w`. -/
theorem same_marginals (w : Rat) (branch bit : Bool) :
    let one := if bit = branch then (16/25 : Rat) else 9/25
    errors w branch (bit, false) + errors w branch (bit, true) = one ∧
    errors w branch (false, bit) + errors w branch (true, bit) = one := by
  cases branch <;> cases bit <;> simp [errors] <;> grind

/-- Copie, indipendenza ed errori mai simultanei: stessi osservatori presi
uno a uno, tre limiti diversi. L'indipendenza non è il caso estremo. -/
theorem marginals_insufficient :
    Exact outcomes (errors (9/25) false) (errors (9/25) true) (24/25) ∧
    Exact outcomes (errors (81/625) false) (errors (81/625) true) (24/25 * (24/25)) ∧
    Exact outcomes (errors 0 false) (errors 0 true) (18/25) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨fun z => if z.1 = z.2 then 12/25 else 0, by decide +kernel, by decide +kernel⟩
  · exact ⟨fun z => if z.1 = z.2 then 12/25 else 0, by unfold Covers; decide +kernel,
      by decide +kernel⟩
  · exact ⟨fun _ => 144/625, by decide +kernel, by decide +kernel⟩
  · exact ⟨fun _ => 144/625, by unfold Covers; decide +kernel, by decide +kernel⟩
  · exact ⟨fun z => if z.1 = z.2 then 0 else 9/25, by decide +kernel, by decide +kernel⟩
  · exact ⟨fun z => if z.1 = z.2 then 0 else 9/25, by unfold Covers; decide +kernel,
      by decide +kernel⟩

/-- Parità: ogni osservatore da solo non vincola nulla, insieme azzerano tutto. -/
theorem parity_synergy :
    let P := fun z : Bool × Bool => if z.1 = z.2 then (1/2 : Rat) else 0
    let Q := fun z : Bool × Bool => if z.1 = z.2 then 0 else (1/2 : Rat)
    (∀ b, P (b, false) + P (b, true) = 1/2 ∧ Q (b, false) + Q (b, true) = 1/2 ∧
      P (false, b) + P (true, b) = 1/2 ∧ Q (false, b) + Q (true, b) = 1/2) ∧
    Exact [false, true] (fun _ => 1/2) (fun _ => 1/2) 1 ∧ Exact outcomes P Q 0 := by
  refine ⟨by decide +kernel, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨fun _ => 1/2, by decide +kernel, by decide +kernel⟩
  · exact ⟨fun _ => 1/2, by unfold Covers; decide +kernel, by decide +kernel⟩
  · exact ⟨fun _ => 0, by decide +kernel, by decide +kernel⟩
  · exact ⟨fun _ => 0, by unfold Covers; decide +kernel, by decide +kernel⟩

open Universe.FragmentBudget Universe.Interference Universe.Identifiability

private def bits (a b : Bool) (i : Nat) : Bool := if i = 0 then a else if i = 1 then b else false

/-- Uno stato effettivo con errori mai simultanei. Le righe ripetute sono
un terzo registro che nessuno legge. -/
def anticorrelated : List Row :=
  [⟨bits false false, ⟨2/5, 1/5⟩, 0⟩, ⟨bits false false, ⟨1/5, 1/5⟩, 0⟩,
   ⟨bits false true, ⟨3/5, 0⟩, ⟨3/5, 0⟩⟩, ⟨bits true false, ⟨3/5, 0⟩, ⟨3/5, 0⟩⟩,
   ⟨bits true true, 0, ⟨2/5, 1/5⟩⟩, ⟨bits true true, 0, ⟨1/5, 1/5⟩⟩]

/-- Lo stato raggiunge `(18/25)²`, sotto il prodotto dei limiti individuali. -/
theorem below_product :
    Normalized (view anticorrelated blind) ∧
    total wrong (view anticorrelated (reader 0)) = 2 * (9/25) ∧
    total wrong (view anticorrelated (reader 1)) = 2 * (9/25) ∧
    weight (overlap (view anticorrelated blind)) = (18/25)^2 ∧
    weight (overlap (view anticorrelated blind)) < (4 * (9/25) * (1 - 9/25))^2 := by
  unfold Normalized
  decide +kernel

end Universe.ReaderIndependence
