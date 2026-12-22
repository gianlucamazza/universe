/-
Effetti razionali in dimensione qualsiasi. Una matrice `n × n` su `ℚ(i)` è
una funzione `Fin n → Fin n → Gauss`. Un effetto è hermitiano e soddisfa
`0 ≤ ⟨v, E v⟩ ≤ ⟨v, v⟩` su ogni vettore razionale `v`. L'additività è
richiesta solo se la somma rimane un effetto, come per il qubit e il qutrit.

Le calibrazioni sono `n²`, indicizzate da `Fin n × Fin n` (`cal`): i
proiettori diagonali `P k`, e per ogni coppia `k < l` i proiettori `X k l`
su `(e_k + e_l)/√2` e `Y k l` su `(e_k + i e_l)/√2`. Una risposta additiva è
`Re Tr(ρ E)` con `ρ` hermitiana letta dalle calibrazioni (`born`), quindi
due risposte che coincidono sulle calibrazioni coincidono su ogni effetto
(`unique`). Non servono continuità, positività o normalizzazione. Gli `n²`
valori sono liberi (`free`) e togliendone uno qualsiasi l'unicità cade
(`fewer_not_enough`).

La prova non limita le coordinate di `E`. Scrive `E` come combinazione con
segno di calibrazioni (`comb_parts`), porta i pesi negativi dall'altro lato
e divide per la somma dei pesi (`signed_value`). Le somme su `Fin n` sono
`total` e `sum` di `Recoverability` e `JointReaders`.

Della positività è dimostrato solo il verso facile (`psd_of_nonneg`). Il
verso opposto e un criterio con i minori in dimensione `n` restano aperti.
-/
import Universe.Effects
import Universe.JointReaders
import Universe.EffectsQutrit

namespace Universe.EffectsDimension

open Universe.Ring Universe.RationalRecovery Universe.Recoverability
open Universe.VisibilityBounds (Matrix act)
open Universe.JointReaders (sum sum_cons sum_congr sum_mul cauchy)
open Universe.LocalRecovery (normSq normSq_nonneg)

variable {n : Nat}

/-! Somme finite: i pochi lemmi che mancano. -/

theorem total_append {α : Type} (s t : List α) (f : α → Gauss) :
    total (s ++ t) f = total s f + total t f := by
  induction s with
  | nil => exact (Gauss.zero_add _).symm
  | cons a s ih =>
    change f a + total (s ++ t) f = f a + total s f + total t f
    rw [ih, Gauss.add_assoc]

theorem total_flatMap {α β : Type} (s : List α) (g : α → List β) (f : β → Gauss) :
    total (s.flatMap g) f = total s fun a => total (g a) f := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.flatMap_cons, total_append, ih]
    rfl

theorem sum_append {α : Type} (s t : List α) (f : α → Rat) :
    sum (s ++ t) f = sum s f + sum t f := by
  induction s with
  | nil => exact (Rat.zero_add _).symm
  | cons a s ih =>
    change f a + sum (s ++ t) f = f a + sum s f + sum t f
    rw [ih]
    grind

theorem sum_flatMap {α β : Type} (s : List α) (g : α → List β) (f : β → Rat) :
    sum (s.flatMap g) f = sum s fun a => sum (g a) f := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.flatMap_cons, sum_append, ih]
    rfl

theorem sum_add {α : Type} (s : List α) (f g : α → Rat) :
    sum s (fun a => f a + g a) = sum s f + sum s g := by
  induction s with
  | nil => exact (Rat.zero_add _).symm
  | cons a s ih =>
    change f a + g a + sum s _ = f a + sum s f + (g a + sum s g)
    rw [ih]
    grind

/-- La parte reale di una somma è la somma delle parti reali. -/
theorem re_total {α : Type} (s : List α) (f : α → Gauss) :
    (total s f).re = sum s fun a => (f a).re := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change (f a + total s f).re = (f a).re + sum s _
    rw [Gauss.re_add, ih]

/-- Una somma con un solo termine non nullo. -/
theorem pick (k : Fin n) (f : Fin n → Gauss) :
    total (List.finRange n) (fun i => if k = i then f i else 0) = f k := by
  have h := total_indicator (List.finRange n) (List.nodup_finRange n) k f
  simp only [List.mem_finRange, ite_true] at h
  rw [← h]
  apply total_congr
  intro i _
  by_cases e : k = i
  · subst e
    simp
  · have e' : ¬i = k := fun t => e t.symm
    simp [e, e']

/-- Una somma doppia con un solo termine non nullo. -/
theorem pick2 (F : Fin n → Fin n → Gauss) (i j : Fin n) :
    total (List.finRange n) (fun k => total (List.finRange n) fun l =>
      if i = k then if j = l then F k l else 0 else 0) = F i j := by
  rw [total_congr _ _ (fun k => if i = k then F k j else 0) fun k _ => ?_]
  · exact pick i fun k => F k j
  · by_cases e : i = k
    · subst e
      simp only [ite_true]
      exact pick j (F i)
    · simp only [e, ite_false]
      exact total_zeros _

/-! Matrici, forma quadratica, effetti. -/

/-- Un razionale come numero di Gauss. -/
def real (s : Rat) : Gauss := ⟨s, 0⟩

@[simp] theorem re_real (s : Rat) : (real s).re = s := rfl
@[simp] theorem im_real (s : Rat) : (real s).im = 0 := rfl

/-- Somma di matrici. -/
def add (A B : Matrix n) : Matrix n := fun i j => A i j + B i j
/-- Multiplo razionale. -/
def smul (s : Rat) (A : Matrix n) : Matrix n := fun i j => real s * A i j
/-- La matrice nulla. -/
def zero : Matrix n := fun _ _ => 0
/-- L'identità. -/
def one : Matrix n := fun i j => if i = j then 1 else 0

/-- Hermitiana: `A j i` è il coniugato di `A i j`. -/
def Herm (A : Matrix n) : Prop := ∀ i j, A j i = (A i j).conj

/-- `⟨v, v⟩`. -/
def norm (v : Col n) : Rat := (inner v v).re

/-- La parte reale di `⟨v, A v⟩`, che per `A` hermitiana è tutta la forma. -/
def quad (A : Matrix n) (v : Col n) : Rat := (inner v (act A v)).re

/-- Effetto: hermitiano, con `0 ≤ E ≤ I` sui vettori razionali. -/
def Valid (A : Matrix n) : Prop :=
  Herm A ∧ ∀ v, 0 ≤ quad A v ∧ quad A v ≤ norm v

/-- Additività solo sulle somme che restano effetti. -/
def Additive (f : Matrix n → Rat) : Prop :=
  ∀ A B, Valid A → Valid B → Valid (add A B) → f (add A B) = f A + f B

theorem act_eq (A : Matrix n) (v : Col n) (i : Fin n) :
    act A v i = total (List.finRange n) fun j => A i j * v j := rfl

theorem inner_add (x y z : Col n) :
    inner x (fun i => y i + z i) = inner x y + inner x z := by
  simp only [inner_eq]
  rw [← total_add]
  apply total_congr
  intro i _
  exact Gauss.mul_add _ _ _

theorem inner_smul (x y : Col n) (c : Gauss) :
    inner x (fun i => c * y i) = c * inner x y := by
  simp only [inner_eq]
  rw [← total_mul]
  apply total_congr
  intro i _
  ext <;> simp <;> grind

theorem act_add (A B : Matrix n) (v : Col n) :
    act (add A B) v = fun i => act A v i + act B v i := by
  funext i
  simp only [act_eq]
  rw [← total_add]
  apply total_congr
  intro j _
  exact Gauss.add_mul _ _ _

theorem act_smul (s : Rat) (A : Matrix n) (v : Col n) :
    act (smul s A) v = fun i => real s * act A v i := by
  funext i
  simp only [act_eq]
  rw [← total_mul]
  apply total_congr
  intro j _
  exact Gauss.mul_assoc _ _ _

theorem norm_nonneg (v : Col n) : 0 ≤ norm v := inner_nonneg v

theorem quad_add (A B : Matrix n) (v : Col n) :
    quad (add A B) v = quad A v + quad B v := by
  unfold quad
  rw [act_add, inner_add, Gauss.re_add]

theorem quad_smul (s : Rat) (A : Matrix n) (v : Col n) :
    quad (smul s A) v = s * quad A v := by
  unfold quad
  rw [act_smul, inner_smul]
  simp
  grind

theorem quad_zero (v : Col n) : quad (zero : Matrix n) v = 0 := by
  have e : (zero : Matrix n) = smul 0 zero := by
    funext i j
    ext <;> simp [smul, zero] <;> grind
  rw [e, quad_smul, Rat.zero_mul]

theorem herm_add {A B : Matrix n} (ha : Herm A) (hb : Herm B) : Herm (add A B) := by
  intro i j
  show A j i + B j i = (A i j + B i j).conj
  rw [ha i j, hb i j]
  ext <;> simp [Gauss.conj] <;> grind

theorem herm_smul (s : Rat) {A : Matrix n} (ha : Herm A) : Herm (smul s A) := by
  intro i j
  show real s * A j i = (real s * A i j).conj
  rw [ha i j]
  ext <;> simp [Gauss.conj] <;> grind

theorem herm_zero : Herm (zero : Matrix n) := by
  intro i j
  exact (show (0 : Gauss) = Gauss.conj 0 by decide +kernel)

theorem zero_valid : Valid (zero : Matrix n) := by
  refine ⟨herm_zero, fun v => ?_⟩
  have := norm_nonneg v
  rw [quad_zero]
  grind

/-- Un multiplo `s E` con `0 ≤ s ≤ 1` è ancora un effetto. -/
theorem smul_valid {A : Matrix n} (ha : Valid A) {s : Rat} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Valid (smul s A) := by
  refine ⟨herm_smul s ha.1, fun v => ?_⟩
  obtain ⟨q0, q1⟩ := ha.2 v
  have nv := norm_nonneg v
  have a1 := Rat.mul_nonneg h0 q0
  have a2 := Rat.mul_nonneg h0 (show 0 ≤ norm v - quad A v by grind)
  have a3 := Rat.mul_nonneg (show 0 ≤ 1 - s by grind) nv
  rw [quad_smul]
  grind

/-- Omogeneità razionale: segue dalla sola additività. -/
theorem homogeneous {f : Matrix n → Rat} (h : Additive f) {A : Matrix n} (ha : Valid A)
    {s : Rat} (h0 : 0 ≤ s) (h1 : s ≤ 1) : f (smul s A) = s * f A := by
  have ad : Effects.Additive (fun x => f (smul x A)) := by
    intro x y hx hy hxy
    have e : smul (x + y) A = add (smul x A) (smul y A) := by
      funext i j
      ext <;> simp [smul, add] <;> grind
    show f (smul (x + y) A) = f (smul x A) + f (smul y A)
    rw [e]
    exact h _ _ (smul_valid ha hx.1 hx.2) (smul_valid ha hy.1 hy.2)
      (e ▸ smul_valid ha hxy.1 hxy.2)
  have r := Effects.ray ad s ⟨h0, h1⟩
  have o : smul 1 A = A := by
    funext i j
    ext <;> simp [smul] <;> grind
  simpa [o] using r

/-- La risposta sulla matrice nulla è zero. -/
theorem map_zero {f : Matrix n → Rat} (h : Additive f) : f zero = 0 := by
  have e : add (zero : Matrix n) zero = zero := by
    funext i j
    ext <;> simp [add, zero] <;> grind
  have z := h zero zero zero_valid zero_valid (e.symm ▸ zero_valid)
  rw [e] at z
  grind

/-! Combinazioni con pesi non negativi. -/

/-- Combinazione `Σ c E` di una lista di coppie peso-matrice. -/
def comb (l : List (Rat × Matrix n)) : Matrix n :=
  fun i j => total l fun p => real p.1 * p.2 i j

/-- Somma dei pesi. -/
def weight (l : List (Rat × Matrix n)) : Rat := sum l fun p => p.1

/-- `Σ c f(E)`. -/
def value (f : Matrix n → Rat) (l : List (Rat × Matrix n)) : Rat :=
  sum l fun p => p.1 * f p.2

/-- Pesi non negativi su effetti. -/
def Good (l : List (Rat × Matrix n)) : Prop :=
  ∀ p ∈ l, 0 ≤ p.1 ∧ Valid p.2

theorem comb_bound : ∀ l : List (Rat × Matrix n), Good l →
    0 ≤ weight l ∧ Herm (comb l) ∧
      ∀ v, 0 ≤ quad (comb l) v ∧ quad (comb l) v ≤ weight l * norm v
  | [], _ => by
    refine ⟨Rat.le_refl, herm_zero, fun v => ?_⟩
    show 0 ≤ quad zero v ∧ quad zero v ≤ 0 * norm v
    rw [quad_zero]
    grind
  | p :: l, hg => by
    obtain ⟨hc, hv⟩ := hg p (List.mem_cons_self ..)
    obtain ⟨t0, hh, ih⟩ := comb_bound l fun q hq => hg q (List.mem_cons_of_mem _ hq)
    refine ⟨Rat.add_nonneg hc t0, herm_add (herm_smul _ hv.1) hh, fun v => ?_⟩
    obtain ⟨q0, q1⟩ := hv.2 v
    obtain ⟨c0, c1⟩ := ih v
    have a1 := Rat.mul_nonneg hc q0
    have a2 := Rat.mul_nonneg hc (show 0 ≤ norm v - quad p.2 v by grind)
    show 0 ≤ quad (add (smul p.1 p.2) (comb l)) v ∧
      quad (add (smul p.1 p.2) (comb l)) v ≤ (p.1 + weight l) * norm v
    rw [quad_add, quad_smul]
    grind

/-- Una combinazione riscalata con pesi di somma al più uno è un effetto. -/
theorem scaled_valid {u : Rat} (hu : 0 ≤ u) {l : List (Rat × Matrix n)} (hg : Good l)
    (hw : u * weight l ≤ 1) : Valid (smul u (comb l)) := by
  obtain ⟨_, hh, b⟩ := comb_bound l hg
  refine ⟨herm_smul u hh, fun v => ?_⟩
  obtain ⟨c0, c1⟩ := b v
  have a1 := Rat.mul_nonneg hu c0
  have a2 := Rat.mul_nonneg hu (show 0 ≤ weight l * norm v - quad (comb l) v by grind)
  have a3 := Rat.mul_nonneg (show 0 ≤ 1 - u * weight l by grind) (norm_nonneg v)
  rw [quad_smul]
  grind

/-- Su tali combinazioni la risposta è la combinazione dei valori. -/
theorem scaled_value {f : Matrix n → Rat} (h : Additive f) {u : Rat} (hu : 0 ≤ u) :
    ∀ l : List (Rat × Matrix n), Good l → u * weight l ≤ 1 →
      f (smul u (comb l)) = u * value f l
  | [], _, _ => by
    have e : smul u (comb ([] : List (Rat × Matrix n))) = zero := by
      funext i j
      show real u * 0 = 0
      exact Gauss.mul_zero _
    rw [e, map_zero h]
    show (0 : Rat) = u * 0
    grind
  | p :: l, hg, hw => by
    obtain ⟨hc, hv⟩ := hg p (List.mem_cons_self ..)
    have hl : Good l := fun q hq => hg q (List.mem_cons_of_mem _ hq)
    obtain ⟨t0, _, _⟩ := comb_bound l hl
    have hw' : u * (p.1 + weight l) ≤ 1 := hw
    have m1 := Rat.mul_nonneg hu hc
    have m2 := Rat.mul_nonneg hu t0
    have wl : u * weight l ≤ 1 := by grind
    have e : smul u (comb (p :: l)) = add (smul (u * p.1) p.2) (smul u (comb l)) := by
      funext i j
      show real u * (real p.1 * p.2 i j + comb l i j)
        = real (u * p.1) * p.2 i j + real u * comb l i j
      ext <;> simp <;> grind
    have s := h _ _ (smul_valid hv m1 (by grind)) (scaled_valid hu hl wl)
      (e ▸ scaled_valid hu hg hw)
    rw [e, s, homogeneous h hv m1 (by grind), scaled_value h hu l hl wl]
    show u * p.1 * f p.2 + u * value f l = u * (p.1 * f p.2 + value f l)
    grind

/-! Combinazioni con segno: i pesi negativi passano dall'altro lato. -/

/-- Parte positiva. -/
def pos (c : Rat) : Rat := if 0 ≤ c then c else 0
/-- Parte negativa. -/
def neg (c : Rat) : Rat := if 0 ≤ c then 0 else -c

theorem pos_nonneg (c : Rat) : 0 ≤ pos c := by
  unfold pos
  split <;> grind

theorem neg_nonneg (c : Rat) : 0 ≤ neg c := by
  unfold neg
  split <;> grind

theorem pos_eq (c : Rat) : pos c = c + neg c := by
  unfold pos neg
  split <;> grind

/-- La lista con i pesi sostituiti dalle parti positive. -/
def posl (l : List (Rat × Matrix n)) : List (Rat × Matrix n) :=
  l.map fun p => (pos p.1, p.2)
/-- La lista con i pesi sostituiti dalle parti negative. -/
def negl (l : List (Rat × Matrix n)) : List (Rat × Matrix n) :=
  l.map fun p => (neg p.1, p.2)

theorem comb_split (l : List (Rat × Matrix n)) (i j : Fin n) :
    comb (posl l) i j = comb l i j + comb (negl l) i j := by
  induction l with
  | nil => exact (Gauss.zero_add _).symm
  | cons p l ih =>
    show real (pos p.1) * p.2 i j + comb (posl l) i j
      = real p.1 * p.2 i j + comb l i j + (real (neg p.1) * p.2 i j + comb (negl l) i j)
    rw [ih]
    have := pos_eq p.1
    ext <;> simp <;> grind

theorem value_split (f : Matrix n → Rat) (l : List (Rat × Matrix n)) :
    value f (posl l) = value f l + value f (negl l) := by
  induction l with
  | nil => exact (Rat.zero_add _).symm
  | cons p l ih =>
    show pos p.1 * f p.2 + value f (posl l)
      = p.1 * f p.2 + value f l + (neg p.1 * f p.2 + value f (negl l))
    rw [ih]
    have := pos_eq p.1
    grind

/-- Se un effetto è combinazione con segno di effetti, la risposta è la
combinazione dei valori. Non serve alcun limite sui pesi: si divide per
la loro somma. -/
theorem signed_value {f : Matrix n → Rat} (h : Additive f) {E : Matrix n} (hE : Valid E)
    (l : List (Rat × Matrix n)) (hl : ∀ p ∈ l, Valid p.2) (e : E = comb l) :
    f E = value f l := by
  have gL : Good ((1, E) :: negl l) := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨show (0 : Rat) ≤ 1 by decide, hE⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨neg_nonneg _, hl q hq⟩
  have gR : Good (posl l) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨pos_nonneg _, hl q hq⟩
  have eq : comb ((1, E) :: negl l) = comb (posl l) := by
    funext i j
    show real 1 * E i j + comb (negl l) i j = comb (posl l) i j
    rw [comb_split, e]
    ext <;> simp <;> grind
  obtain ⟨wL, _, _⟩ := comb_bound _ gL
  obtain ⟨wR, _, _⟩ := comb_bound _ gR
  obtain ⟨t, ht⟩ : ∃ t, t = 1 + weight ((1, E) :: negl l) + weight (posl l) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = t⁻¹ := ⟨_, rfl⟩
  have tpos : 0 < t := by grind
  have upos : 0 < u := hu ▸ Rat.inv_pos.mpr tpos
  have hus : t * u = 1 := hu ▸ Rat.mul_inv_cancel _ (Rat.ne_of_gt tpos)
  have bL := Rat.mul_nonneg (Rat.le_of_lt upos)
    (show 0 ≤ t - weight ((1, E) :: negl l) by grind)
  have bR := Rat.mul_nonneg (Rat.le_of_lt upos) (show 0 ≤ t - weight (posl l) by grind)
  have sL := scaled_value h (Rat.le_of_lt upos) _ gL (by grind)
  have sR := scaled_value h (Rat.le_of_lt upos) _ gR (by grind)
  rw [eq, sR, value_split] at sL
  have vL : value f ((1, E) :: negl l) = 1 * f E + value f (negl l) := rfl
  rw [vL] at sL
  have c : t * (u * (1 * f E + value f (negl l)))
      = t * (u * (value f l + value f (negl l))) := congrArg (fun w => t * w) sL.symm
  have k : ∀ w : Rat, t * (u * w) = w := by
    intro w
    rw [← Rat.mul_assoc, hus, Rat.one_mul]
  rw [k, k] at c
  grind

/-! Proiettori di rango uno e calibrazioni. -/

/-- Il proiettore non normalizzato `|w⟩⟨w|`. -/
def proj (w : Col n) : Matrix n := fun i j => w i * (w j).conj

theorem herm_proj (w : Col n) : Herm (proj w) := by
  intro i j
  show w j * (w i).conj = (w i * (w j).conj).conj
  ext <;> simp [Gauss.conj] <;> grind

/-- `⟨v, |w⟩⟨w| v⟩ = |⟨w, v⟩|²`. -/
theorem quad_proj (w v : Col n) : quad (proj w) v = normSq (inner w v) := by
  have e : act (proj w) v = fun i => inner w v * w i := by
    funext i
    calc act (proj w) v i
        = total (List.finRange n) (fun j => w i * ((w j).conj * v j)) :=
          total_congr _ _ _ fun j _ => Gauss.mul_assoc _ _ _
      _ = w i * inner w v := total_mul _ _ _
      _ = inner w v * w i := Gauss.mul_comm _ _
  unfold quad
  rw [e, inner_smul, symm v w]
  simp [normSq, Gauss.conj]
  grind

/-- `c |w⟩⟨w|` è un effetto se `0 ≤ c` e `c ⟨w, w⟩ ≤ 1`: non serve
normalizzare `w`, quindi non servono radici. -/
theorem ray_valid {c : Rat} (w : Col n) (h0 : 0 ≤ c) (h1 : c * norm w ≤ 1) :
    Valid (smul c (proj w)) := by
  refine ⟨herm_smul c (herm_proj w), fun v => ?_⟩
  have cs : normSq (inner w v) ≤ norm w * norm v := cauchy w v
  have q0 := normSq_nonneg (inner w v)
  have a1 := Rat.mul_nonneg h0 q0
  have a2 := Rat.mul_nonneg h0 (show 0 ≤ norm w * norm v - normSq (inner w v) by grind)
  have a3 := Rat.mul_nonneg (show 0 ≤ 1 - c * norm w by grind) (norm_nonneg v)
  rw [quad_smul, quad_proj]
  grind

/-- Il vettore `e_k + c e_l`. -/
def two (k l : Fin n) (c : Gauss) : Col n := fun i => basis k i + c * basis l i

theorem inner_two (k l : Fin n) (c : Gauss) (z : Col n) :
    inner (two k l c) z = z k + c.conj * z l := by
  rw [← basis_inner k z, ← basis_inner l z]
  simp only [inner_eq]
  rw [← total_mul, ← total_add]
  apply total_congr
  intro i _
  ext <;> simp [two, Gauss.conj] <;> grind

theorem norm_basis (k : Fin n) : norm (basis k) = 1 := by
  unfold norm
  rw [basis_inner]
  simp [basis]

theorem norm_two {k l : Fin n} (hkl : k ≠ l) (c : Gauss) :
    norm (two k l c) = 1 + normSq c := by
  unfold norm
  rw [inner_two]
  simp [two, basis, hkl, Ne.symm hkl, normSq, Gauss.conj]
  grind

/-- Il proiettore diagonale `Π_k`. -/
def P (k : Fin n) : Matrix n := proj (basis k)
/-- Proiettore su `(e_k + e_l)/√2`. -/
def X (k l : Fin n) : Matrix n := smul (1 / 2) (proj (two k l 1))
/-- Proiettore su `(e_k + i e_l)/√2`: elemento `(k, l)` uguale a `−i/2`. -/
def Y (k l : Fin n) : Matrix n := smul (1 / 2) (proj (two k l Gauss.i))

theorem P_valid (k : Fin n) : Valid (P k) := by
  have o : smul 1 (proj (basis k)) = P k := by
    funext i j
    ext <;> simp [smul, P] <;> grind
  rw [← o]
  refine ray_valid (basis k) (by decide +kernel) ?_
  rw [norm_basis]
  decide +kernel

theorem X_valid {k l : Fin n} (hkl : k ≠ l) : Valid (X k l) := by
  refine ray_valid _ (by decide +kernel) ?_
  rw [norm_two hkl]
  decide +kernel

theorem Y_valid {k l : Fin n} (hkl : k ≠ l) : Valid (Y k l) := by
  refine ray_valid _ (by decide +kernel) ?_
  rw [norm_two hkl]
  decide +kernel

/-! La decomposizione di un effetto nelle calibrazioni. -/

/-- La parte di `E` sulla coppia `k ≠ l`, come combinazione con segno di
`X k l`, `Y k l`, `P k`, `P l`. -/
def off (E : Matrix n) (k l : Fin n) : List (Rat × Matrix n) :=
  [((E k l).re, X k l), (-(E k l).im, Y k l),
    (((E k l).im - (E k l).re) / 2, P k), (((E k l).im - (E k l).re) / 2, P l)]

theorem comb_off (E : Matrix n) {k l : Fin n} (hkl : k ≠ l) (i j : Fin n) :
    comb (off E k l) i j
      = real (1 / 2) * ((if i = k then if j = l then E k l else 0 else 0)
        + (if i = l then if j = k then (E k l).conj else 0 else 0)) := by
  have hlk : l ≠ k := Ne.symm hkl
  show real (E k l).re * X k l i j + (real (-(E k l).im) * Y k l i j
    + (real (((E k l).im - (E k l).re) / 2) * P k i j
      + (real (((E k l).im - (E k l).re) / 2) * P l i j + 0))) = _
  simp only [X, Y, P, smul, proj, two, basis]
  by_cases h1 : i = k
  · subst h1
    by_cases h3 : j = i
    · subst h3
      ext <;> simp [hkl, Gauss.conj] <;> grind
    · by_cases h4 : j = l
      · subst h4
        ext <;> simp [hkl, hlk, Gauss.conj] <;> grind
      · ext <;> simp [hkl, h3, h4, Gauss.conj] <;> grind
  · by_cases h2 : i = l
    · subst h2
      by_cases h3 : j = k
      · subst h3
        ext <;> simp [hkl, hlk, Gauss.conj] <;> grind
      · by_cases h4 : j = i
        · subst h4
          ext <;> simp [hlk, Gauss.conj] <;> grind
        · ext <;> simp [hlk, h3, h4, Gauss.conj] <;> grind
    · ext <;> simp [h1, h2, Gauss.conj] <;> grind

/-- Il contributo della posizione `(k, l)`: la diagonale, oppure la coppia
non ordinata `{k, l}` letta con l'indice minore per primo. Ogni coppia
compare due volte, e `off` ne porta metà. -/
def piece (E : Matrix n) (k l : Fin n) : List (Rat × Matrix n) :=
  if k = l then [((E k k).re, P k)] else if k < l then off E k l else off E l k

/-- Tutti i contributi, su `Fin n × Fin n`. -/
def parts (E : Matrix n) : List (Rat × Matrix n) :=
  (List.finRange n).flatMap fun k => (List.finRange n).flatMap fun l => piece E k l

theorem comb_piece {E : Matrix n} (hE : Herm E) (k l i j : Fin n) :
    comb (piece E k l) i j
      = real (1 / 2) * ((if i = k then if j = l then E k l else 0 else 0)
        + (if i = l then if j = k then E l k else 0 else 0)) := by
  unfold piece
  by_cases h : k = l
  · subst h
    have im : (E k k).im = 0 := by
      have := congrArg Gauss.im (hE k k)
      simp [Gauss.conj] at this
      grind
    simp only [ite_true]
    show real (E k k).re * P k i j + 0 = _
    simp only [P, proj, basis]
    by_cases h1 : i = k
    · subst h1
      by_cases h3 : j = i
      · subst h3
        ext <;> simp [Gauss.conj] <;> grind
      · ext <;> simp [h3, Gauss.conj] <;> grind
    · ext <;> simp [h1, Gauss.conj] <;> grind
  · simp only [h, ite_false]
    by_cases lt : k < l
    · simp only [lt, ite_true]
      rw [comb_off E h, ← hE k l]
    · simp only [lt, ite_false]
      rw [comb_off E (Ne.symm h), ← hE l k]
      ext <;> simp <;> grind

/-- Un effetto è la combinazione con segno dei propri contributi. -/
theorem comb_parts {E : Matrix n} (hE : Herm E) : comb (parts E) = E := by
  funext i j
  have e : comb (parts E) i j = total (List.finRange n) fun k =>
      total (List.finRange n) fun l => comb (piece E k l) i j := by
    unfold parts comb
    rw [total_flatMap]
    apply total_congr
    intro k _
    rw [total_flatMap]
  rw [e]
  have inner_sum : ∀ k, (total (List.finRange n) fun l => comb (piece E k l) i j)
      = real (1 / 2) * ((total (List.finRange n) fun l =>
            if i = k then if j = l then E k l else 0 else 0)
          + total (List.finRange n) fun l =>
            if i = l then if j = k then E l k else 0 else 0) := by
    intro k
    rw [← total_add, ← total_mul]
    exact total_congr _ _ _ fun l _ => comb_piece hE k l i j
  rw [total_congr _ _ _ fun k _ => inner_sum k, total_mul, total_add, pick2,
    total_comm, pick2]
  ext <;> simp <;> grind

theorem parts_valid (E : Matrix n) : ∀ p ∈ parts E, Valid p.2 := by
  intro p hp
  obtain ⟨k, _, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨l, _, hp⟩ := List.mem_flatMap.mp hp
  unfold piece at hp
  by_cases h : k = l
  · subst h
    simp only [ite_true, List.mem_singleton] at hp
    subst hp
    exact P_valid k
  · simp only [h, ite_false] at hp
    by_cases lt : k < l
    · simp only [lt, ite_true, off, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact X_valid h
      · exact Y_valid h
      · exact P_valid k
      · exact P_valid l
    · simp only [lt, ite_false, off, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact X_valid (Ne.symm h)
      · exact Y_valid (Ne.symm h)
      · exact P_valid l
      · exact P_valid k

/-- La risposta è la somma dei valori sui contributi. -/
theorem linear {f : Matrix n → Rat} (h : Additive f) (E : Matrix n) (hE : Valid E) :
    f E = sum (List.finRange n) fun k => sum (List.finRange n) fun l =>
      value f (piece E k l) := by
  rw [signed_value h hE (parts E) (parts_valid E) (comb_parts hE.1).symm]
  unfold parts value
  rw [sum_flatMap]
  apply sum_congr
  intro k _
  rw [sum_flatMap]

/-! La forma della traccia. -/

/-- `Re Tr(ρ E)`. -/
def tr (rho E : Matrix n) : Rat :=
  sum (List.finRange n) fun k => sum (List.finRange n) fun l => (rho k l * E l k).re

/-- La matrice hermitiana con diagonale `p` e, per `k < l`, elemento `(k, l)`
uguale a `x k l − m + i (m − y k l)`, dove `m = (p k + p l)/2`. -/
def build (p : Fin n → Rat) (x y : Fin n → Fin n → Rat) : Matrix n := fun k l =>
  if k = l then real (p k)
  else if k < l then ⟨x k l - (p k + p l) / 2, (p k + p l) / 2 - y k l⟩
  else ⟨x l k - (p k + p l) / 2, y l k - (p k + p l) / 2⟩

/-- La matrice `ρ` letta dalle `n²` calibrazioni. -/
def density (f : Matrix n → Rat) : Matrix n :=
  build (fun k => f (P k)) (fun k l => f (X k l)) (fun k l => f (Y k l))

theorem herm_build (p : Fin n → Rat) (x y : Fin n → Fin n → Rat) : Herm (build p x y) := by
  intro i j
  unfold build
  by_cases h : i = j
  · subst h
    ext <;> simp [Gauss.conj]
  · have h' : ¬j = i := fun t => h t.symm
    by_cases lt : i < j
    · have gt : ¬j < i := by omega
      ext <;> simp [h, h', lt, gt, Gauss.conj] <;> grind
    · have gt : j < i := by omega
      ext <;> simp [h, h', lt, gt, Gauss.conj] <;> grind

theorem herm_density (f : Matrix n → Rat) : Herm (density f) := herm_build _ _ _

theorem piece_value (f : Matrix n → Rat) {E : Matrix n} (hE : Herm E) (k l : Fin n) :
    value f (piece E k l) = (density f k l * E l k).re := by
  unfold piece density build
  by_cases h : k = l
  · subst h
    simp only [ite_true]
    show (E k k).re * f (P k) + 0 = _
    simp
    grind
  · simp only [h, ite_false]
    by_cases lt : k < l
    · simp only [lt, ite_true]
      show (E k l).re * f (X k l) + (-(E k l).im * f (Y k l)
        + (((E k l).im - (E k l).re) / 2 * f (P k)
          + (((E k l).im - (E k l).re) / 2 * f (P l) + 0))) = _
      rw [hE k l]
      simp [Gauss.conj]
      grind
    · simp only [lt, ite_false]
      show (E l k).re * f (X l k) + (-(E l k).im * f (Y l k)
        + (((E l k).im - (E l k).re) / 2 * f (P l)
          + (((E l k).im - (E l k).re) / 2 * f (P k) + 0))) = _
      simp
      grind

/-- Regola di Born sugli effetti razionali in dimensione `n`: una risposta
additiva è `Re Tr(ρ E)`, con `ρ` hermitiana letta dalle calibrazioni. Non
si usano continuità, positività o normalizzazione. -/
theorem born {f : Matrix n → Rat} (h : Additive f) (E : Matrix n) (hE : Valid E) :
    f E = tr (density f) E := by
  rw [linear h E hE]
  unfold tr
  exact sum_congr _ _ _ fun k _ => sum_congr _ _ _ fun l _ => piece_value f hE.1 k l

/-- Unicità: due risposte additive che coincidono sui proiettori diagonali
e, per `k < l`, su `X k l` e `Y k l`, coincidono su ogni effetto. -/
theorem unique {f g : Matrix n → Rat} (hf : Additive f) (hg : Additive g)
    (hp : ∀ k, f (P k) = g (P k)) (hx : ∀ k l, k < l → f (X k l) = g (X k l))
    (hy : ∀ k l, k < l → f (Y k l) = g (Y k l)) (E : Matrix n) (hE : Valid E) :
    f E = g E := by
  have e : density f = density g := by
    funext k l
    unfold density build
    by_cases h : k = l
    · subst h
      simp only [ite_true]
      rw [hp]
    · by_cases lt : k < l
      · simp only [h, lt, ite_false, ite_true]
        rw [hp k, hp l, hx k l lt, hy k l lt]
      · have gt : l < k := by omega
        simp only [h, lt, ite_false]
        rw [hp k, hp l, hx l k gt, hy l k gt]
  rw [born hf E hE, born hg E hE, e]

theorem tr_add (rho A B : Matrix n) : tr rho (add A B) = tr rho A + tr rho B := by
  unfold tr
  rw [← sum_add]
  apply sum_congr
  intro k _
  rw [← sum_add]
  apply sum_congr
  intro l _
  show (rho k l * (A l k + B l k)).re = _
  simp
  grind

/-- Ogni matrice dà una risposta additiva. -/
theorem tr_additive (rho : Matrix n) : Additive (tr rho) :=
  fun A B _ _ _ => tr_add rho A B

theorem tr_smul (rho : Matrix n) (s : Rat) (A : Matrix n) :
    tr rho (smul s A) = s * tr rho A := by
  unfold tr
  rw [← sum_mul]
  apply sum_congr
  intro k _
  rw [← sum_mul]
  apply sum_congr
  intro l _
  show (rho k l * (real s * A l k)).re = _
  simp
  grind

/-- `Re Tr(ρ |w⟩⟨w|) = Re ⟨w, ρ w⟩`. -/
theorem tr_proj (rho : Matrix n) (w : Col n) : tr rho (proj w) = quad rho w := by
  unfold tr quad
  rw [inner_eq, re_total]
  apply sum_congr
  intro k _
  rw [act_eq, ← total_mul, re_total]
  apply sum_congr
  intro l _
  show (rho k l * (w l * (w k).conj)).re = ((w k).conj * (rho k l * w l)).re
  simp [Gauss.conj]
  grind

theorem act_basis (A : Matrix n) (k i : Fin n) : act A (basis k) i = A i k := by
  rw [act_eq]
  have h := total_indicator (List.finRange n) (List.nodup_finRange n) k (fun j => A i j)
  simp only [List.mem_finRange, ite_true] at h
  rw [← h]
  apply total_congr
  intro j _
  unfold basis
  split <;> ext <;> simp <;> grind

theorem act_two (A : Matrix n) (k l : Fin n) (c : Gauss) (i : Fin n) :
    act A (two k l c) i = A i k + c * A i l := by
  rw [← act_basis A k i, ← act_basis A l i]
  simp only [act_eq]
  rw [← total_mul, ← total_add]
  apply total_congr
  intro j _
  ext <;> simp [two] <;> grind

theorem tr_P (rho : Matrix n) (k : Fin n) : tr rho (P k) = (rho k k).re := by
  unfold P
  rw [tr_proj]
  unfold quad
  rw [basis_inner, act_basis]

theorem tr_X (rho : Matrix n) (k l : Fin n) :
    tr rho (X k l) = ((rho k k).re + (rho k l).re + (rho l k).re + (rho l l).re) / 2 := by
  unfold X
  rw [tr_smul, tr_proj]
  unfold quad
  rw [inner_two, act_two, act_two]
  simp [Gauss.conj]
  grind

theorem tr_Y (rho : Matrix n) (k l : Fin n) :
    tr rho (Y k l) = ((rho k k).re - (rho k l).im + (rho l k).im + (rho l l).re) / 2 := by
  unfold Y
  rw [tr_smul, tr_proj]
  unfold quad
  rw [inner_two, act_two, act_two]
  simp [Gauss.conj]
  grind

/-- Le calibrazioni di `build p x y` sono `p`, `x`, `y`. -/
theorem tr_build (p : Fin n → Rat) (x y : Fin n → Fin n → Rat) :
    (∀ k, tr (build p x y) (P k) = p k) ∧
      (∀ k l, k < l → tr (build p x y) (X k l) = x k l) ∧
      (∀ k l, k < l → tr (build p x y) (Y k l) = y k l) := by
  refine ⟨fun k => ?_, fun k l lt => ?_, fun k l lt => ?_⟩
  · rw [tr_P]
    simp [build]
  · have h1 : ¬k = l := by omega
    have h2 : ¬l = k := by omega
    have h3 : ¬l < k := by omega
    rw [tr_X]
    simp [build, h1, h2, h3, lt]
    grind
  · have h1 : ¬k = l := by omega
    have h2 : ¬l = k := by omega
    have h3 : ¬l < k := by omega
    rw [tr_Y]
    simp [build, h1, h2, h3, lt]
    grind

/-- Gli `n²` valori sono liberi: ogni scelta è realizzata da una risposta
additiva. -/
theorem free (p : Fin n → Rat) (x y : Fin n → Fin n → Rat) :
    ∃ f : Matrix n → Rat, Additive f ∧ (∀ k, f (P k) = p k) ∧
      (∀ k l, k < l → f (X k l) = x k l) ∧ (∀ k l, k < l → f (Y k l) = y k l) :=
  ⟨tr (build p x y), tr_additive _, tr_build p x y⟩

/-- Le calibrazioni di `Re Tr(ρ ·)` restituiscono `ρ`, se `ρ` è hermitiana. -/
theorem density_tr {rho : Matrix n} (h : Herm rho) : density (tr rho) = rho := by
  funext k l
  unfold density build
  simp only [tr_P, tr_X, tr_Y]
  by_cases e : k = l
  · subst e
    have im := congrArg Gauss.im (h k k)
    simp [Gauss.conj] at im
    ext <;> simp <;> grind
  · by_cases lt : k < l
    · have c := h k l
      ext <;> simp [e, lt, c, Gauss.conj] <;> grind
    · have c := h l k
      ext <;> simp [e, lt, c, Gauss.conj] <;> grind

/-! Le calibrazioni come griglia `n × n`. -/

/-- La calibrazione di indice `(k, l)`: `P k` sulla diagonale, `X k l` sopra,
`Y l k` sotto. Sono `n²`. -/
def cal (k l : Fin n) : Matrix n :=
  if k = l then P k else if k < l then X k l else Y l k

theorem cal_valid (k l : Fin n) : Valid (cal k l) := by
  unfold cal
  by_cases h : k = l
  · simp only [h, ite_true]
    exact P_valid l
  · by_cases lt : k < l
    · simp only [h, lt, ite_false, ite_true]
      exact X_valid h
    · simp only [h, lt, ite_false]
      exact Y_valid (Ne.symm h)

/-- Unicità sulla griglia: `n²` calibrazioni fissano la risposta. -/
theorem unique_cal {f g : Matrix n → Rat} (hf : Additive f) (hg : Additive g)
    (hc : ∀ k l, f (cal k l) = g (cal k l)) (E : Matrix n) (hE : Valid E) : f E = g E := by
  refine unique hf hg (fun k => ?_) (fun k l lt => ?_) (fun k l lt => ?_) E hE
  · have := hc k k
    simpa [cal] using this
  · have h : ¬k = l := by omega
    have := hc k l
    simpa [cal, h, lt] using this
  · have h : ¬l = k := by omega
    have gt : ¬l < k := by omega
    have := hc l k
    simpa [cal, h, gt] using this

/-- I valori sulla griglia sono liberi. -/
theorem free_cal (c : Fin n → Fin n → Rat) :
    ∃ f : Matrix n → Rat, Additive f ∧ ∀ k l, f (cal k l) = c k l := by
  obtain ⟨f, hf, hp, hx, hy⟩ := free (fun k => c k k) c (fun k l => c l k)
  refine ⟨f, hf, fun k l => ?_⟩
  unfold cal
  by_cases h : k = l
  · subst h
    simp only [ite_true]
    exact hp k
  · by_cases lt : k < l
    · simp only [h, lt, ite_false, ite_true]
      exact hx k l lt
    · simp only [h, lt, ite_false]
      exact hy l k (by omega)

/-- Tolta una calibrazione qualsiasi, l'unicità cade: due risposte additive
coincidono sulle altre `n² − 1` e differiscono su quella. -/
theorem fewer_not_enough (a b : Fin n) :
    ∃ f g : Matrix n → Rat, Additive f ∧ Additive g ∧
      (∀ k l, k ≠ a ∨ l ≠ b → f (cal k l) = g (cal k l)) ∧ f (cal a b) ≠ g (cal a b) := by
  obtain ⟨f, hf, vf⟩ := free_cal (n := n) fun k l => if k = a ∧ l = b then 1 else 0
  obtain ⟨g, hg, vg⟩ := free_cal (n := n) fun _ _ => 0
  refine ⟨f, g, hf, hg, fun k l h => ?_, ?_⟩
  · rw [vf, vg]
    have : ¬(k = a ∧ l = b) := by
      intro ⟨h1, h2⟩
      rcases h with h | h
      · exact h h1
      · exact h h2
    simp [this]
  · rw [vf, vg]
    simp

/-! Positività: il verso facile. -/

/-- Se `Re Tr(ρ ·)` è non negativa su ogni effetto, allora `ρ` è non
negativa sui vettori razionali. -/
theorem psd_of_nonneg {rho : Matrix n} (h : ∀ E, Valid E → 0 ≤ tr rho E) (v : Col n) :
    0 ≤ quad rho v := by
  have nv := norm_nonneg v
  obtain ⟨u, hu⟩ : ∃ u, u = (1 + norm v)⁻¹ := ⟨_, rfl⟩
  have spos : (0 : Rat) < 1 + norm v := by grind
  have upos : 0 < u := hu ▸ Rat.inv_pos.mpr spos
  have hus : (1 + norm v) * u = 1 := hu ▸ Rat.mul_inv_cancel _ (Rat.ne_of_gt spos)
  have q := h _ (ray_valid v (Rat.le_of_lt upos) (by grind))
  rw [tr_smul, tr_proj] at q
  apply Rat.not_lt.mp
  intro hlt
  have := Rat.mul_pos upos (show 0 < -quad rho v by grind)
  grind

/-- Una risposta additiva e non negativa ha `ρ` non negativa sui vettori
razionali. -/
theorem density_psd {f : Matrix n → Rat} (h : Additive f) (pos : ∀ E, Valid E → 0 ≤ f E)
    (v : Col n) : 0 ≤ quad (density f) v :=
  psd_of_nonneg (fun E hE => born h E hE ▸ pos E hE) v

/-! L'identità: la traccia di `ρ` è la risposta su `I`. -/

theorem act_one (v : Col n) : act (one : Matrix n) v = v := by
  funext i
  rw [act_eq]
  refine Eq.trans (total_congr _ _ _ fun j _ => ?_) (pick i v)
  unfold one
  split <;> ext <;> simp <;> grind

theorem herm_one : Herm (one : Matrix n) := by
  intro i j
  unfold one
  by_cases h : i = j
  · subst h
    ext <;> simp [Gauss.conj]
  · have h' : ¬j = i := fun t => h t.symm
    ext <;> simp [h, h', Gauss.conj]

theorem one_valid : Valid (one : Matrix n) := by
  refine ⟨herm_one, fun v => ?_⟩
  have := norm_nonneg v
  unfold quad
  rw [act_one]
  exact ⟨this, Rat.le_refl⟩

theorem tr_one (rho : Matrix n) :
    tr rho one = sum (List.finRange n) fun k => (rho k k).re := by
  unfold tr
  apply sum_congr
  intro k _
  rw [← act_basis rho k k, act_eq, re_total]
  rfl

/-- `f(I) = Σ_k f(Π_k)`: l'identità non è una calibrazione in più. -/
theorem born_one {f : Matrix n → Rat} (h : Additive f) :
    f one = sum (List.finRange n) fun k => f (P k) := by
  rw [born h one one_valid, tr_one]
  apply sum_congr
  intro k _
  simp [density, build]

/-! Il qutrit: per `n = 3` si ritrova `Universe.EffectsQutrit`. -/

/-- Tre valori come funzione su `Fin 3`. -/
def vec3 {α : Type} (a b c : α) : Fin 3 → α :=
  fun i => if i = 0 then a else if i = 1 then b else c

@[simp] theorem vec3_zero {α : Type} (a b c : α) : vec3 a b c 0 = a := rfl
@[simp] theorem vec3_one {α : Type} (a b c : α) : vec3 a b c 1 = b := rfl
@[simp] theorem vec3_two {α : Type} (a b c : α) : vec3 a b c 2 = c := rfl

theorem fin3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

theorem total3 (f : Fin 3 → Gauss) :
    total (List.finRange 3) f = f 0 + (f 1 + (f 2 + 0)) := rfl

/-- Le nove coordinate del qutrit come matrice 3×3. -/
def embed (a : EffectsQutrit.Herm) : Matrix 3 :=
  vec3 (vec3 ⟨a.d0, 0⟩ ⟨a.r01, a.i01⟩ ⟨a.r02, a.i02⟩)
    (vec3 ⟨a.r01, -a.i01⟩ ⟨a.d1, 0⟩ ⟨a.r12, a.i12⟩)
    (vec3 ⟨a.r02, -a.i02⟩ ⟨a.r12, -a.i12⟩ ⟨a.d2, 0⟩)

/-- Le sei coordinate di un vettore del qutrit come colonna. -/
def lift (v : EffectsQutrit.Vec) : Col 3 :=
  vec3 ⟨v.x0, v.y0⟩ ⟨v.x1, v.y1⟩ ⟨v.x2, v.y2⟩

theorem lift_onto (v : Col 3) :
    v = lift ⟨(v 0).re, (v 0).im, (v 1).re, (v 1).im, (v 2).re, (v 2).im⟩ := by
  funext i
  rcases fin3 i with rfl | rfl | rfl <;> rfl

theorem herm_embed (a : EffectsQutrit.Herm) : Herm (embed a) := by
  intro i j
  rcases fin3 i with rfl | rfl | rfl <;> rcases fin3 j with rfl | rfl | rfl <;>
    ext <;> simp [embed, Gauss.conj]

theorem quad_embed (a : EffectsQutrit.Herm) (v : EffectsQutrit.Vec) :
    quad (embed a) (lift v) = EffectsQutrit.quad a v := by
  unfold quad
  rw [inner_eq, total3]
  simp only [act_eq, total3]
  simp [embed, lift, EffectsQutrit.quad, Gauss.conj]
  grind

theorem norm_lift (v : EffectsQutrit.Vec) : norm (lift v) = EffectsQutrit.norm v := by
  unfold norm
  rw [inner_eq, total3]
  simp [lift, EffectsQutrit.norm, Gauss.conj]
  grind

/-- La matrice è un effetto esattamente quando lo sono le nove coordinate. -/
theorem embed_valid (a : EffectsQutrit.Herm) : Valid (embed a) ↔ EffectsQutrit.Valid a := by
  constructor
  · intro h v
    have := h.2 (lift v)
    rwa [quad_embed, norm_lift] at this
  · intro h
    refine ⟨herm_embed a, fun v => ?_⟩
    rw [lift_onto v, quad_embed, norm_lift]
    exact h _

theorem embed_add (a b : EffectsQutrit.Herm) : embed (a + b) = add (embed a) (embed b) := by
  funext i j
  rcases fin3 i with rfl | rfl | rfl <;> rcases fin3 j with rfl | rfl | rfl <;>
    ext <;> simp [embed, add] <;> grind

/-- Le nove calibrazioni del qutrit sono `I` e otto delle nove di `cal`. -/
theorem embed_calibrations :
    embed EffectsQutrit.unit = one ∧ embed EffectsQutrit.p0 = P 0 ∧
      embed EffectsQutrit.p1 = P 1 ∧ embed EffectsQutrit.x01 = X 0 1 ∧
      embed EffectsQutrit.y01 = Y 0 1 ∧ embed EffectsQutrit.x02 = X 0 2 ∧
      embed EffectsQutrit.y02 = Y 0 2 ∧ embed EffectsQutrit.x12 = X 1 2 ∧
      embed EffectsQutrit.y12 = Y 1 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext i j
  · exact (show ∀ i j : Fin 3, embed EffectsQutrit.unit i j = one i j by decide +kernel) i j
  · exact (show ∀ i j : Fin 3, embed EffectsQutrit.p0 i j = P 0 i j by decide +kernel) i j
  · exact (show ∀ i j : Fin 3, embed EffectsQutrit.p1 i j = P 1 i j by decide +kernel) i j
  · exact (show ∀ i j : Fin 3, embed EffectsQutrit.x01 i j = X 0 1 i j by decide +kernel) i j
  · exact (show ∀ i j : Fin 3, embed EffectsQutrit.y01 i j = Y 0 1 i j by decide +kernel) i j
  · exact (show ∀ i j : Fin 3, embed EffectsQutrit.x02 i j = X 0 2 i j by decide +kernel) i j
  · exact (show ∀ i j : Fin 3, embed EffectsQutrit.y02 i j = Y 0 2 i j by decide +kernel) i j
  · exact (show ∀ i j : Fin 3, embed EffectsQutrit.x12 i j = X 1 2 i j by decide +kernel) i j
  · exact (show ∀ i j : Fin 3, embed EffectsQutrit.y12 i j = Y 1 2 i j by decide +kernel) i j

/-- Una risposta additiva sulle matrici 3×3 è una risposta additiva del
qutrit. -/
theorem restrict_qutrit {f : Matrix 3 → Rat} (h : Additive f) :
    EffectsQutrit.Additive fun a => f (embed a) := by
  intro a b ha hb hab
  show f (embed (a + b)) = f (embed a) + f (embed b)
  rw [embed_add]
  exact h _ _ ((embed_valid a).mpr ha) ((embed_valid b).mpr hb)
    (embed_add a b ▸ (embed_valid (a + b)).mpr hab)

/-- Le nove coordinate di una matrice 3×3. -/
def coords (A : Matrix 3) : EffectsQutrit.Herm :=
  ⟨(A 0 0).re, (A 1 1).re, (A 2 2).re, (A 0 1).re, (A 0 1).im, (A 0 2).re, (A 0 2).im,
    (A 1 2).re, (A 1 2).im⟩

theorem coords_embed (a : EffectsQutrit.Herm) : coords (embed a) = a := rfl

theorem embed_coords {A : Matrix 3} (h : Herm A) : embed (coords A) = A := by
  have d0 := congrArg Gauss.im (h 0 0)
  have d1 := congrArg Gauss.im (h 1 1)
  have d2 := congrArg Gauss.im (h 2 2)
  have r01 := congrArg Gauss.re (h 0 1)
  have i01 := congrArg Gauss.im (h 0 1)
  have r02 := congrArg Gauss.re (h 0 2)
  have i02 := congrArg Gauss.im (h 0 2)
  have r12 := congrArg Gauss.re (h 1 2)
  have i12 := congrArg Gauss.im (h 1 2)
  simp only [Gauss.conj] at d0 d1 d2 r01 i01 r02 i02 r12 i12
  funext i j
  rcases fin3 i with rfl | rfl | rfl <;> rcases fin3 j with rfl | rfl | rfl <;>
    ext <;> simp [embed, coords] <;> grind

theorem coords_add (A B : Matrix 3) : coords (add A B) = coords A + coords B := rfl

/-- Una risposta additiva del qutrit, letta sulle coordinate, è una
risposta additiva sulle matrici 3×3. -/
theorem extend_qutrit {f : EffectsQutrit.Herm → Rat} (h : EffectsQutrit.Additive f) :
    Additive fun A => f (coords A) := by
  have v : ∀ {A : Matrix 3}, Valid A → EffectsQutrit.Valid (coords A) := by
    intro A hA
    apply (embed_valid _).mp
    rw [embed_coords hA.1]
    exact hA
  intro A B hA hB hAB
  show f (coords (add A B)) = f (coords A) + f (coords B)
  rw [coords_add]
  exact h _ _ (v hA) (v hB) (coords_add A B ▸ v hAB)

/-- Coerenza con il qutrit: `Universe.EffectsQutrit.unique` segue da
`unique` per `n = 3`. Il terzo proiettore diagonale si legge da `I`. -/
theorem qutrit_unique {f g : EffectsQutrit.Herm → Rat} (hf : EffectsQutrit.Additive f)
    (hg : EffectsQutrit.Additive g) (h1 : f EffectsQutrit.unit = g EffectsQutrit.unit)
    (h2 : f EffectsQutrit.p0 = g EffectsQutrit.p0)
    (h3 : f EffectsQutrit.p1 = g EffectsQutrit.p1)
    (h4 : f EffectsQutrit.x01 = g EffectsQutrit.x01)
    (h5 : f EffectsQutrit.y01 = g EffectsQutrit.y01)
    (h6 : f EffectsQutrit.x02 = g EffectsQutrit.x02)
    (h7 : f EffectsQutrit.y02 = g EffectsQutrit.y02)
    (h8 : f EffectsQutrit.x12 = g EffectsQutrit.x12)
    (h9 : f EffectsQutrit.y12 = g EffectsQutrit.y12)
    (a : EffectsQutrit.Herm) (ha : EffectsQutrit.Valid a) : f a = g a := by
  obtain ⟨_, e2, e3, e4, e5, e6, e7, e8, e9⟩ := embed_calibrations
  have third : ∀ {f : EffectsQutrit.Herm → Rat}, EffectsQutrit.Additive f →
      f (coords (P 2)) = f EffectsQutrit.unit - f EffectsQutrit.p0 - f EffectsQutrit.p1 := by
    intro f hf
    have e : EffectsQutrit.p0 + EffectsQutrit.p1 = EffectsQutrit.p01 := by
      ext <;> decide +kernel
    have s := hf _ _ EffectsQutrit.p0_valid EffectsQutrit.p1_valid
      (e ▸ EffectsQutrit.p01_valid)
    rw [e] at s
    have c : EffectsQutrit.compl EffectsQutrit.p01 = coords (P 2) := by
      ext <;> decide +kernel
    have t := EffectsQutrit.compl_value hf EffectsQutrit.p01_valid
    rw [c] at t
    grind
  have key := unique (extend_qutrit hf) (extend_qutrit hg) (fun k => ?_) (fun k l lt => ?_)
    (fun k l lt => ?_) (embed a) ((embed_valid a).mpr ha)
  · exact key
  · show f (coords (P k)) = g (coords (P k))
    rcases fin3 k with rfl | rfl | rfl
    · rw [← e2, coords_embed, h2]
    · rw [← e3, coords_embed, h3]
    · rw [third hf, third hg, h1, h2, h3]
  · show f (coords (X k l)) = g (coords (X k l))
    rcases fin3 k with rfl | rfl | rfl <;> rcases fin3 l with rfl | rfl | rfl <;>
      first
        | exact absurd lt (by decide)
        | rw [← e4, coords_embed, h4]
        | rw [← e6, coords_embed, h6]
        | rw [← e8, coords_embed, h8]
  · show f (coords (Y k l)) = g (coords (Y k l))
    rcases fin3 k with rfl | rfl | rfl <;> rcases fin3 l with rfl | rfl | rfl <;>
      first
        | exact absurd lt (by decide)
        | rw [← e5, coords_embed, h5]
        | rw [← e7, coords_embed, h7]
        | rw [← e9, coords_embed, h9]

end Universe.EffectsDimension
