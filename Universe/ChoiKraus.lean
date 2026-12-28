/-
Il verso inverso della completa positività su ℚ(i): dalla matrice di Choi
a una lista di Kraus pesata.

`Universe.CompletePositivity.kraus_completely_positive` dice che una lista
di Kraus a pesi non negativi è completamente positiva. Qui c'è il verso
opposto, nella forma che è vera sui razionali di Gauss.

La matrice di Choi di `E` ha indici in `ι × ι`:
`choi E (r, a) (c, b) = E(|a⟩⟨b|) r c`. Una mappa è lineare sulla lista
`xs` se è determinata dai valori sulle unità di matrice (`Linear`).

Fattorizzazione. `factor` elimina un pivot alla volta, come
`Universe.PsdDecision.elim`, e raccoglie i termini: per un pivot positivo
`d` il peso `1/d` e la colonna del pivot. `factor_spec`: se `M` è
hermitiana e positiva sulla lista, i pesi non sono negativi e
`M = Σ w |v⟩⟨v|` sulla lista. I pesi e i vettori sono razionali: non
servono radici.

Choi. `choi_iff`: una mappa lineare ha una lista di Kraus a pesi non
negativi se e solo se la sua matrice di Choi è hermitiana e positiva.
`choi_kraus` dà la lista: gli operatori sono i vettori di `factor` letti
come matrici. La conservazione della traccia è una condizione separata:
`choi_trace` la legge sulla traccia parziale della matrice di Choi, e
`choi_channel` unisce le due.

Senza pesi. `unweighted`: ogni lista a pesi non negativi è uguale, come
mappa, a una lista con tutti i pesi uguali a uno e al più il doppio degli
operatori. È il teorema dei quattro quadrati: ogni peso è
`|g|² + |h|²`. Il numero di operatori invece non si conserva:
`third` è un canale unitario con un solo termine pesato e nessuna lista
di un solo operatore senza peso (`third_no_single`), perché 3 non è somma
di due quadrati razionali; con due operatori esiste (`third_two`).

La positività è sui vettori razionali di Gauss, come in
`Universe.KrausChannels`.
-/
import Universe.CompletePositivity
import Universe.AccessCeiling
import Universe.FourSquares

namespace Universe.ChoiKraus

open Universe.Ring Universe.JointReaders
open Universe.Recoverability (total total_congr total_zeros total_zero total_add total_mul
  total_comm)
open Universe.LocalRecovery (normSq normSq_nonneg normSq_eq_zero)
open Universe.NoiseChannels (real)
open Universe.ReaderIndependence (pairs mem_pairs)
open Universe.KrausChannels
open Universe.CompletePositivity (total_pairs ampliate form_congr kraus_completely_positive
  apply_dag)

variable {ι : Type}

/-- Identità dell'anello di Gauss, ridotta alle due componenti razionali. -/
local macro "gring" : tactic => `(tactic| (ext <;> simp [Gauss.conj] <;> grind))

/-! Vettori con due componenti. -/

/-- Hermitianità sugli indici della lista. -/
def HermitianOn (xs : List ι) (M : Mat ι) : Prop := ∀ r ∈ xs, ∀ c ∈ xs, (M c r).conj = M r c

theorem hermitian_on (xs : List ι) (M : Mat ι) (h : Hermitian M) : HermitianOn xs M :=
  fun r _ c _ => h r c

/-- La somma contro due righe dell'identità estrae due termini. -/
theorem total_two [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (i k : ι) (hi : i ∈ xs)
    (hk : k ∈ xs) (α β : Gauss) (f : ι → Gauss) :
    total xs (fun x => (α * one i x + β * one k x) * f x) = α * f i + β * f k := by
  rw [total_congr xs _ (fun x => α * (one i x * f x) + β * (one k x * f x)) fun x _ => by gring,
    total_add, total_mul, total_mul, total_one xs hn i hi, total_one xs hn k hk]

private theorem one_im [DecidableEq ι] (a b : ι) : (one a b).im = 0 := by
  unfold one
  split <;> rfl

private theorem conj_one [DecidableEq ι] (a b : ι) : (one a b).conj = one a b := by
  have := one_im a b
  gring

/-- `α |i⟩ + β |k⟩`. -/
def two [DecidableEq ι] (i k : ι) (α β : Gauss) : Vec ι := fun x => α * one i x + β * one k x

/-- La forma su un vettore con due componenti. -/
theorem form_two [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (i k : ι) (hi : i ∈ xs)
    (hk : k ∈ xs) (α β : Gauss) (M : Mat ι) :
    form xs (two i k α β) M =
      α.conj * (α * M i i + β * M i k) + β.conj * (α * M k i + β * M k k) := by
  have a : ∀ r, act xs M (two i k α β) r = α * M r i + β * M r k := by
    intro r
    unfold act two
    rw [total_congr xs _ (fun x => (α * one i x + β * one k x) * M r x) fun x _ => by gring]
    exact total_two xs hn i k hi hk α β _
  unfold form dot
  rw [total_congr xs _ (fun x => (α.conj * one i x + β.conj * one k x) *
      act xs M (two i k α β) x) fun x _ => by
    unfold two
    have e : (α * one i x + β * one k x).conj = α.conj * one i x + β.conj * one k x := by
      have h1 := one_im i x
      have h2 := one_im k x
      gring
    rw [e]]
  rw [total_two xs hn i k hi hk, a, a]

/-- Un operatore positivo ha diagonale non negativa. -/
theorem diag_nonneg [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (M : Mat ι)
    (h : Positive xs M) (k : ι) (hk : k ∈ xs) : 0 ≤ (M k k).re := by
  have p := h (two k k 1 0)
  rw [form_two xs hn k k hk hk] at p
  simp [Gauss.conj] at p
  grind

/-- Un pivot nullo ha la colonna nulla. -/
theorem zero_column [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (M : Mat ι)
    (hh : HermitianOn xs M) (h : Positive xs M) (k : ι) (hk : k ∈ xs) (hz : (M k k).re = 0)
    (i : ι) (hi : i ∈ xs) : M i k = 0 := by
  have d := diag_nonneg xs hn M h i hi
  have e := hh i hi k hk
  have ere : (M k i).re = (M i k).re := by
    have := congrArg Gauss.re e
    simpa [Gauss.conj] using this
  have eim : (M k i).im = -(M i k).im := by
    have := congrArg Gauss.im e
    simp [Gauss.conj] at this
    grind
  obtain ⟨N, eN⟩ : ∃ N : Rat, N = normSq (M i k) := ⟨_, rfl⟩
  have N0 : 0 ≤ N := eN ▸ normSq_nonneg _
  have p := h (two i k (real N) (real (-((M i i).re + 1)) * (M i k).conj))
  rw [form_two xs hn i k hi hk] at p
  have q : N * N * ((M i i).re + 2) ≤ 0 := by
    simp [Gauss.conj, real, hz, ere, eim] at p
    unfold normSq at eN
    subst eN
    grind
  have z : N * N * ((M i i).re + 2) = 0 :=
    Rat.le_antisymm q (Rat.mul_nonneg (Rat.mul_nonneg N0 N0) (by grind))
  have N00 : N = 0 := by
    rcases Rat.mul_eq_zero.mp z with z | z
    · rcases Rat.mul_eq_zero.mp z with z | z <;> exact z
    · grind
  exact normSq_eq_zero (eN ▸ N00)

/-! Un passo di eliminazione. -/

/-- Il residuo di Schur sul pivot `k`: `M − |M e_k⟩⟨M e_k| / M k k`. -/
def step (M : Mat ι) (k : ι) : Mat ι :=
  fun r c => M r c - real (M k k).re⁻¹ * (M r k * (M c k).conj)

/-- `1 − |M e_k⟩⟨e_k| / M k k`: il residuo è `L M L†`. -/
def shear [DecidableEq ι] (M : Mat ι) (k : ι) : Mat ι :=
  fun r a => one r a + (real (-(M k k).re⁻¹) * M r k) * one k a

private theorem shear_mul [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (M : Mat ι) (k : ι)
    (hk : k ∈ xs) (r : ι) (hr : r ∈ xs) (b : ι) :
    mul xs (shear M k) M r b = M r b + real (-(M k k).re⁻¹) * M r k * M k b := by
  unfold mul shear
  rw [total_congr xs _ (fun a => (1 * one r a + (real (-(M k k).re⁻¹) * M r k) * one k a) *
    M a b) fun a _ => by gring, total_two xs hn r k hr hk]
  gring

/-- Sugli indici della lista il residuo di Schur è `L M L†`. -/
theorem step_conj [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (M : Mat ι)
    (hh : HermitianOn xs M) (k : ι) (hk : k ∈ xs) (hp : (M k k).re ≠ 0) (r : ι) (hr : r ∈ xs)
    (c : ι) (hc : c ∈ xs) : conj xs (shear M k) M r c = step M k r c := by
  have kk := hh k hk k hk
  have kc := hh k hk c hc
  have ti : (M k k).re⁻¹ * (M k k).re = 1 := Rat.inv_mul_cancel _ hp
  unfold conj
  change total xs (fun b => mul xs (shear M k) M r b * (shear M k c b).conj) = _
  rw [total_congr xs _ (fun b => (1 * one c b + (real (-(M k k).re⁻¹) * (M c k).conj) *
      one k b) * (M r b + real (-(M k k).re⁻¹) * M r k * M k b)) fun b _ => by
    rw [shear_mul xs hn M k hk r hr]
    unfold shear
    have e : (one c b + real (-(M k k).re⁻¹) * M c k * one k b).conj =
        1 * one c b + real (-(M k k).re⁻¹) * (M c k).conj * one k b := by
      have h1 := one_im c b
      have h2 := one_im k b
      simp only [real]
      gring
    rw [e]
    exact Gauss.mul_comm _ _]
  rw [total_two xs hn c k hc hk]
  unfold step
  have kkim : (M k k).im = 0 := by
    have := congrArg Gauss.im kk
    simp [Gauss.conj] at this
    grind
  have kcre : (M c k).re = (M k c).re := by
    have := congrArg Gauss.re kc
    simpa [Gauss.conj] using this
  have kcim : (M c k).im = -(M k c).im := by
    have := congrArg Gauss.im kc
    simp [Gauss.conj] at this
    grind
  generalize (M k k).re⁻¹ = t at ti ⊢
  ext <;> simp [Gauss.conj, real] <;> grind

/-- Il residuo di Schur di un operatore positivo è positivo. -/
theorem step_positive [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (M : Mat ι)
    (hh : HermitianOn xs M) (h : Positive xs M) (k : ι) (hk : k ∈ xs) (hp : (M k k).re ≠ 0) :
    Positive xs (step M k) := by
  intro v
  rw [form_congr xs v _ (conj xs (shear M k) M) fun r hr c hc =>
    (step_conj xs hn M hh k hk hp r hr c hc).symm, form_conj]
  exact h _

theorem step_hermitian (xs : List ι) (M : Mat ι) (hh : HermitianOn xs M) (k : ι) :
    HermitianOn xs (step M k) := by
  intro r hr c hc
  unfold step
  rw [← hh r hr c hc]
  simp only [real]
  gring

/-! La fattorizzazione. -/

/-- `Σ w |v⟩⟨v|`. -/
def spread : List (Rat × Vec ι) → Mat ι
  | [] => fun _ _ => 0
  | p :: l => fun r c => real p.1 * (p.2 r * (p.2 c).conj) + spread l r c

/-- Eliminazione con raccolta dei termini: un pivot nullo si salta, un
pivot `d` non nullo dà il peso `1/d` e la colonna del pivot. -/
def factor : List ι → Mat ι → List (Rat × Vec ι)
  | [], _ => []
  | k :: s, M =>
    if (M k k).re = 0 then factor s M
    else ((M k k).re⁻¹, fun r => M r k) :: factor s (step M k)

/-- Al più un termine per indice. -/
theorem factor_length : ∀ (s : List ι) (M : Mat ι), (factor s M).length ≤ s.length
  | [], _ => Nat.le_refl _
  | k :: s, M => by
    unfold factor
    split
    · exact Nat.le_succ_of_le (factor_length s M)
    · exact Nat.succ_le_succ (factor_length s (step M k))

/-- **Fattorizzazione razionale.** Un operatore hermitiano e positivo sulla
lista è una somma di proiettori di rango uno con pesi razionali non
negativi e vettori razionali. Le colonne fuori dalla lista attiva `s`
sono nulle, come in `Universe.PsdDecision.elim_iff`. -/
theorem factor_spec [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) :
    ∀ (s : List ι) (M : Mat ι), (∀ k ∈ s, k ∈ xs) → HermitianOn xs M → Positive xs M →
      (∀ j ∈ xs, j ∉ s → ∀ i ∈ xs, M i j = 0) →
      (∀ p ∈ factor s M, 0 ≤ p.1) ∧ ∀ r ∈ xs, ∀ c ∈ xs, spread (factor s M) r c = M r c := by
  intro s
  induction s with
  | nil =>
    intro M _ _ _ sup
    refine ⟨fun p hp => (by cases hp), fun r hr c hc => ?_⟩
    exact (sup c hc (by simp) r hr).symm
  | cons k s ih =>
    intro M sub hh h sup
    have hk : k ∈ xs := sub k (List.mem_cons_self ..)
    have sub' : ∀ j ∈ s, j ∈ xs := fun j hj => sub j (List.mem_cons_of_mem _ hj)
    unfold factor
    by_cases hz : (M k k).re = 0
    · simp only [hz, ↓reduceIte]
      refine ih M sub' hh h fun j hj hjs i hi => ?_
      by_cases e : j = k
      · subst e
        exact zero_column xs hn M hh h j hj hz i hi
      · exact sup j hj (by simp [e, hjs]) i hi
    · simp only [hz, ↓reduceIte]
      have d := diag_nonneg xs hn M h k hk
      have dpos : 0 < (M k k).re := by grind
      have ti : (M k k).re⁻¹ * (M k k).re = 1 := Rat.inv_mul_cancel _ hz
      have kk := hh k hk k hk
      have kkim : (M k k).im = 0 := by
        have := congrArg Gauss.im kk
        simp [Gauss.conj] at this
        grind
      have sup' : ∀ j ∈ xs, j ∉ s → ∀ i ∈ xs, step M k i j = 0 := by
        intro j hj hjs i hi
        unfold step
        by_cases e : j = k
        · subst e
          generalize (M j j).re⁻¹ = t at ti ⊢
          ext <;> simp [Gauss.conj, real] <;> grind
        · have z1 : M i j = 0 := sup j hj (by simp [e, hjs]) i hi
          have z2 : M k j = 0 := sup j hj (by simp [e, hjs]) k hk
          have z3 : (M j k).conj = 0 := by rw [hh k hk j hj, z2]
          rw [z1, z3]
          gring
      obtain ⟨w, hw⟩ := ih (step M k) sub' (step_hermitian xs M hh k)
        (step_positive xs hn M hh h k hk hz) sup'
      refine ⟨fun p hp => ?_, fun r hr c hc => ?_⟩
      · rcases List.mem_cons.mp hp with e | e
        · subst e
          exact Rat.le_of_lt (Rat.inv_pos.mpr dpos)
        · exact w p e
      · change real (M k k).re⁻¹ * (M r k * (M c k).conj) + spread (factor s (step M k)) r c = _
        rw [hw r hr c hc]
        unfold step
        gring

/-- La fattorizzazione sull'intera lista. -/
theorem factor_positive [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (M : Mat ι)
    (hh : HermitianOn xs M) (h : Positive xs M) :
    (∀ p ∈ factor xs M, 0 ≤ p.1) ∧ ∀ r ∈ xs, ∀ c ∈ xs, spread (factor xs M) r c = M r c :=
  factor_spec xs hn xs M (fun _ hk => hk) hh h fun _ hj hjs => absurd hj hjs

/-- Viceversa: una somma di proiettori a pesi non negativi è positiva. -/
theorem spread_positive (xs : List ι) (l : List (Rat × Vec ι)) (hw : ∀ p ∈ l, 0 ≤ p.1) :
    Positive xs (spread l) := by
  induction l with
  | nil =>
    intro v
    have e : form xs v (fun _ _ => 0) = 0 := by
      unfold form dot act
      exact total_zero _ _ fun r _ => by
        rw [total_zero xs _ fun k _ => Gauss.zero_mul _]
        exact Gauss.mul_zero _
    change 0 ≤ (form xs v (fun _ _ => 0)).re
    rw [e]
    exact Rat.le_refl
  | cons p l ih =>
    intro v
    change 0 ≤ (form xs v (fun r c => real p.1 * outer p.2 p.2 r c + spread l r c)).re
    rw [form_lin]
    have e : form xs v (outer p.2 p.2) = dot xs v p.2 * (dot xs v p.2).conj := by
      unfold form
      have a : act xs (outer p.2 p.2) v = fun r => p.2 r * dot xs p.2 v := by
        funext r
        unfold act outer dot
        rw [← total_mul]
        exact total_congr _ _ _ fun k _ => Gauss.mul_assoc _ _ _
      have b : dot xs p.2 v = (dot xs v p.2).conj := by
        unfold dot
        rw [conj_total]
        exact total_congr _ _ _ fun r _ => by gring
      rw [a, b]
      generalize (dot xs v p.2).conj = D
      unfold dot
      rw [← total_mul_right]
      exact total_congr _ _ _ fun r _ => (Gauss.mul_assoc _ _ _).symm
    rw [e]
    have a := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq)) v
    have b := Rat.mul_nonneg (hw p (List.mem_cons_self ..)) (normSq_nonneg (dot xs v p.2))
    simp [real, Gauss.conj, normSq] at b ⊢
    grind

/-! La matrice di Choi. -/

/-- L'unità di matrice `|a⟩⟨b|`. -/
def unit [DecidableEq ι] (a b : ι) : Mat ι := fun r c => one a r * one b c

/-- La matrice di Choi: `choi E (r, a) (c, b) = E(|a⟩⟨b|) r c`. -/
def choi [DecidableEq ι] (E : Mat ι → Mat ι) : Mat (ι × ι) :=
  fun p q => E (unit p.2 q.2) p.1 q.1

/-- La mappa lineare con matrice di Choi `J`. -/
def ofChoi (xs : List ι) (J : Mat (ι × ι)) (M : Mat ι) : Mat ι :=
  fun r c => total xs fun x => total xs fun y => M x y * J (r, x) (c, y)

/-- Linearità sulla lista: la mappa è determinata dai valori sulle unità
di matrice. -/
def Linear [DecidableEq ι] (xs : List ι) (E : Mat ι → Mat ι) : Prop :=
  ∀ M, ∀ r ∈ xs, ∀ c ∈ xs, E M r c = ofChoi xs (choi E) M r c

/-- La matrice di Choi di una lista di Kraus: `Σ w |K⟩⟨K|`. -/
def kern : Kraus ι → Mat (ι × ι)
  | [] => fun _ _ => 0
  | k :: ks => fun p q => real k.1 * (k.2 p.1 p.2 * (k.2 q.1 q.2).conj) + kern ks p q

/-- Dai vettori su `ι × ι` agli operatori di Kraus. -/
def kraus (l : List (Rat × Vec (ι × ι))) : Kraus ι := l.map fun p => (p.1, fun r a => p.2 (r, a))

theorem kern_kraus (l : List (Rat × Vec (ι × ι))) : kern (kraus l) = spread l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    funext a b
    change real p.1 * (p.2 (a.1, a.2) * (p.2 (b.1, b.2)).conj) + kern (kraus l) a b = _
    rw [ih]
    rfl

theorem kraus_weights (l : List (Rat × Vec (ι × ι))) (h : ∀ p ∈ l, 0 ≤ p.1) :
    Weights (kraus l) := by
  intro k hk
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
  exact h p hp

theorem ofChoi_unit [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (J : Mat (ι × ι))
    (x y : ι) (hx : x ∈ xs) (hy : y ∈ xs) (r c : ι) :
    ofChoi xs J (unit x y) r c = J (r, x) (c, y) := by
  unfold ofChoi unit
  rw [total_congr xs _ (fun a => one x a * total xs fun b => one y b * J (r, a) (c, b))
    fun a _ => by
      rw [← total_mul]
      exact total_congr _ _ _ fun b _ => Gauss.mul_assoc _ _ _]
  rw [total_one xs hn x hx, total_one xs hn y hy]

theorem ofChoi_congr (xs : List ι) (J J' : Mat (ι × ι)) (M : Mat ι) (r c : ι)
    (h : ∀ x ∈ xs, ∀ y ∈ xs, J (r, x) (c, y) = J' (r, x) (c, y)) :
    ofChoi xs J M r c = ofChoi xs J' M r c :=
  total_congr _ _ _ fun x hx => total_congr _ _ _ fun y hy => by rw [h x hx y hy]

/-- `K M K†`, elemento per elemento. -/
theorem conj_entry (xs : List ι) (K M : Mat ι) (r c : ι) :
    conj xs K M r c = total xs fun x => total xs fun y => M x y * (K r x * (K c y).conj) := by
  unfold conj mul dag
  rw [total_congr xs _ (fun y => total xs fun x => M x y * (K r x * (K c y).conj)) fun y _ => by
    rw [← total_mul_right]
    exact total_congr _ _ _ fun x _ => by gring]
  exact total_comm _ _ _

/-- Una lista di Kraus è la mappa lineare con matrice di Choi `kern`. -/
theorem apply_kern (xs : List ι) (ks : Kraus ι) (M : Mat ι) (r c : ι) :
    apply xs ks M r c = ofChoi xs (kern ks) M r c := by
  induction ks with
  | nil =>
    exact (total_zero _ _ fun x _ => total_zero _ _ fun y _ => Gauss.mul_zero _).symm
  | cons k ks ih =>
    change real k.1 * conj xs k.2 M r c + apply xs ks M r c =
      total xs fun x => total xs fun y =>
        M x y * (real k.1 * (k.2 r x * (k.2 c y).conj) + kern ks (r, x) (c, y))
    rw [ih, conj_entry]
    unfold ofChoi
    rw [← total_mul, ← total_add]
    refine total_congr _ _ _ fun x _ => ?_
    rw [← total_mul, ← total_add]
    exact total_congr _ _ _ fun y _ => by gring

/-- La matrice di Choi di una lista di Kraus, sugli indici della lista. -/
theorem choi_apply [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (ks : Kraus ι) (r c x y : ι)
    (hx : x ∈ xs) (hy : y ∈ xs) : choi (apply xs ks) (r, x) (c, y) = kern ks (r, x) (c, y) := by
  change apply xs ks (unit x y) r c = _
  rw [apply_kern, ofChoi_unit xs hn _ x y hx hy]

/-- Una lista di Kraus è lineare. -/
theorem apply_linear [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (ks : Kraus ι) :
    Linear xs (apply xs ks) := by
  intro M r _ c _
  rw [apply_kern]
  exact ofChoi_congr xs _ _ M r c fun x hx y hy => (choi_apply xs hn ks r c x y hx hy).symm

/-! Da Kraus a Choi. -/

/-- `Σ |a a⟩⟨b b|`: lo stato massimamente entangled, non normalizzato. -/
def omega [DecidableEq ι] : Mat (ι × ι) := fun p q => one p.2 p.1 * one q.2 q.1

theorem choi_ampliate [DecidableEq ι] (E : Mat ι → Mat ι) : choi E = ampliate E omega := rfl

theorem omega_positive [DecidableEq ι] (xs : List (ι × ι)) : Positive xs (omega (ι := ι)) := by
  have e : (omega (ι := ι)) = spread [((1 : Rat), fun p : ι × ι => one p.2 p.1)] := by
    funext p q
    change one p.2 p.1 * one q.2 q.1 = real 1 * (one p.2 p.1 * (one q.2 q.1).conj) + 0
    rw [conj_one]
    simp only [real]
    gring
  rw [e]
  exact spread_positive xs _ fun p hp => by
    rcases List.mem_singleton.mp hp with rfl
    exact (by decide +kernel : (0 : Rat) ≤ 1)

/-- La matrice di Choi di una lista di Kraus a pesi non negativi è
positiva. -/
theorem kraus_choi_positive [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (ks : Kraus ι)
    (hw : Weights ks) : Positive (pairs xs xs) (choi (apply xs ks)) := by
  rw [choi_ampliate]
  exact kraus_completely_positive xs xs hn ks hw omega (omega_positive _)

/-- La matrice di Choi di una lista di Kraus è hermitiana. -/
theorem kraus_choi_hermitian [DecidableEq ι] (xs : List ι) (ks : Kraus ι) :
    Hermitian (choi (apply xs ks)) := by
  intro p q
  change (apply xs ks (unit q.2 p.2) q.1 p.1).conj = apply xs ks (unit p.2 q.2) p.1 q.1
  rw [apply_dag]
  have e : dag (unit q.2 p.2) = unit p.2 q.2 := by
    funext i j
    unfold dag unit
    have h1 := one_im q.2 j
    have h2 := one_im p.2 i
    gring
  rw [e]

/-! Da Choi a Kraus. -/

private theorem pairs_nodup {α β : Type} (xs : List α) (ys : List β) (hx : xs.Nodup)
    (hy : ys.Nodup) : (pairs xs ys).Nodup := by
  unfold pairs
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have h := List.nodup_cons.mp hx
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih h.2, ?_⟩
    · exact List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr
        ((List.nodup_iff_pairwise_ne.mp hy).imp fun h e => h (Prod.mk.inj e).2))
    · intro a ha b hb e
      subst e
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨x', hx', hb'⟩ := List.mem_flatMap.mp hb
      obtain ⟨y', _, e'⟩ := List.mem_map.mp hb'
      exact h.1 ((Prod.mk.inj e').1 ▸ hx')

/-- La lista di Kraus letta dalla matrice di Choi. -/
def fromChoi [DecidableEq ι] (xs : List ι) (E : Mat ι → Mat ι) : Kraus ι :=
  kraus (factor (pairs xs xs) (choi E))

/-- **Da Choi a Kraus.** Una mappa lineare con matrice di Choi hermitiana
e positiva è una lista di Kraus a pesi razionali non negativi. -/
theorem choi_kraus [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (E : Mat ι → Mat ι)
    (hl : Linear xs E) (hh : HermitianOn (pairs xs xs) (choi E))
    (hp : Positive (pairs xs xs) (choi E)) :
    Weights (fromChoi xs E) ∧
      ∀ M, ∀ r ∈ xs, ∀ c ∈ xs, E M r c = apply xs (fromChoi xs E) M r c := by
  obtain ⟨w, e⟩ := factor_positive (pairs xs xs) (pairs_nodup xs xs hn hn) (choi E) hh hp
  refine ⟨kraus_weights _ w, fun M r hr c hc => ?_⟩
  rw [hl M r hr c hc, apply_kern]
  unfold fromChoi
  rw [kern_kraus]
  exact ofChoi_congr xs _ _ M r c fun x hx y hy =>
    (e (r, x) (mem_pairs.mpr ⟨hr, hx⟩) (c, y) (mem_pairs.mpr ⟨hc, hy⟩)).symm

/-- La lista ha al più un operatore per coppia di indici. -/
theorem fromChoi_length [DecidableEq ι] (xs : List ι) (E : Mat ι → Mat ι) :
    (fromChoi xs E).length ≤ (pairs xs xs).length := by
  unfold fromChoi kraus
  rw [List.length_map]
  exact factor_length _ _

/-- **Il criterio di Choi sui razionali di Gauss.** Una mappa lineare ha
una lista di Kraus a pesi non negativi se e solo se la sua matrice di Choi
è hermitiana e positiva. -/
theorem choi_iff [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (E : Mat ι → Mat ι)
    (hl : Linear xs E) :
    (∃ ks : Kraus ι, Weights ks ∧ ∀ M, ∀ r ∈ xs, ∀ c ∈ xs, E M r c = apply xs ks M r c) ↔
      HermitianOn (pairs xs xs) (choi E) ∧ Positive (pairs xs xs) (choi E) := by
  constructor
  · rintro ⟨ks, hw, e⟩
    have same : ∀ p ∈ pairs xs xs, ∀ q ∈ pairs xs xs,
        choi E p q = choi (apply xs ks) p q := fun p hp q hq =>
      e _ p.1 (mem_pairs.mp hp).1 q.1 (mem_pairs.mp hq).1
    refine ⟨fun p hp q hq => ?_, fun v => ?_⟩
    · rw [same p hp q hq, same q hq p hp]
      exact kraus_choi_hermitian xs ks p q
    · rw [form_congr (pairs xs xs) v _ _ same]
      exact kraus_choi_positive xs hn ks hw v
  · rintro ⟨hh, hp⟩
    exact ⟨fromChoi xs E, choi_kraus xs hn E hl hh hp⟩

/-! Conservazione della traccia. -/

/-- `Σ w K†K` è la traccia parziale della matrice di Choi sull'uscita. -/
theorem gram_kern (xs : List ι) (ks : Kraus ι) (a b : ι) :
    gram xs ks b a = total xs fun r => kern ks (r, a) (r, b) := by
  induction ks with
  | nil => exact (total_zeros xs).symm
  | cons k ks ih =>
    change real k.1 * mul xs (dag k.2) k.2 b a + gram xs ks b a =
      total xs fun r => real k.1 * (k.2 r a * (k.2 r b).conj) + kern ks (r, a) (r, b)
    rw [ih, total_add, total_mul]
    unfold mul dag
    rw [total_congr xs (fun r => (k.2 r b).conj * k.2 r a) (fun r => k.2 r a * (k.2 r b).conj)
      fun r _ => Gauss.mul_comm _ _]

/-- **Conservazione della traccia.** Per una mappa uguale a una lista di
Kraus, la lista è completa se e solo se la traccia parziale della matrice
di Choi sull'uscita è l'identità. È una condizione separata dalla
positività. -/
theorem choi_trace [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (E : Mat ι → Mat ι)
    (ks : Kraus ι) (e : ∀ M, ∀ r ∈ xs, ∀ c ∈ xs, E M r c = apply xs ks M r c) :
    Complete xs ks ↔
      ∀ a ∈ xs, ∀ b ∈ xs, (total xs fun r => choi E (r, a) (r, b)) = one b a := by
  have same : ∀ a ∈ xs, ∀ b ∈ xs,
      (total xs fun r => choi E (r, a) (r, b)) = gram xs ks b a := fun a ha b hb => by
    rw [gram_kern]
    exact total_congr _ _ _ fun r hr => by
      rw [← choi_apply xs hn ks r r a b ha hb]
      exact e _ r hr r hr
  constructor
  · intro h a ha b hb
    rw [same a ha b hb]
    exact h b hb a ha
  · intro h b hb a ha
    rw [← same a ha b hb]
    exact h a ha b hb

/-- **Canali.** Una mappa lineare con matrice di Choi hermitiana e
positiva, e traccia parziale sull'uscita uguale all'identità, è una lista
di Kraus completa a pesi non negativi: conserva la traccia e manda stati
in stati, anche accanto a un ausiliario. -/
theorem choi_channel [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (E : Mat ι → Mat ι)
    (hl : Linear xs E) (hh : HermitianOn (pairs xs xs) (choi E))
    (hp : Positive (pairs xs xs) (choi E))
    (ht : ∀ a ∈ xs, ∀ b ∈ xs, (total xs fun r => choi E (r, a) (r, b)) = one b a) :
    Weights (fromChoi xs E) ∧ Complete xs (fromChoi xs E) ∧
      ∀ M, ∀ r ∈ xs, ∀ c ∈ xs, E M r c = apply xs (fromChoi xs E) M r c := by
  obtain ⟨w, e⟩ := choi_kraus xs hn E hl hh hp
  exact ⟨w, (choi_trace xs hn E _ e).mpr ht, e⟩

/-! Liste senza pesi. -/

/-- `g K`. -/
def scale (g : Gauss) (K : Mat ι) : Mat ι := fun r c => g * K r c

theorem conj_scale (xs : List ι) (g : Gauss) (K M : Mat ι) (r c : ι) :
    conj xs (scale g K) M r c = real (normSq g) * conj xs K M r c := by
  rw [conj_entry, conj_entry, ← total_mul]
  refine total_congr _ _ _ fun x _ => ?_
  rw [← total_mul]
  exact total_congr _ _ _ fun y _ => by
    unfold scale
    simp only [real, normSq]
    gring

/-- Ogni termine pesato diventa due termini senza peso. -/
def split (f : Rat → Gauss × Gauss) : Kraus ι → Kraus ι
  | [] => []
  | k :: ks => (1, scale (f k.1).1 k.2) :: (1, scale (f k.1).2 k.2) :: split f ks

theorem split_apply (xs : List ι) (f : Rat → Gauss × Gauss) (ks : Kraus ι)
    (h : ∀ k ∈ ks, normSq (f k.1).1 + normSq (f k.1).2 = k.1) (M : Mat ι) (r c : ι) :
    apply xs (split f ks) M r c = apply xs ks M r c := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change real 1 * conj xs (scale (f k.1).1 k.2) M r c +
      (real 1 * conj xs (scale (f k.1).2 k.2) M r c + apply xs (split f ks) M r c) =
        real k.1 * conj xs k.2 M r c + apply xs ks M r c
    rw [ih fun j hj => h j (List.mem_cons_of_mem _ hj), conj_scale, conj_scale,
      ← h k (List.mem_cons_self ..)]
    simp only [real]
    gring

theorem split_unit (f : Rat → Gauss × Gauss) (ks : Kraus ι) : ∀ k ∈ split f ks, k.1 = 1 := by
  induction ks with
  | nil => intro k hk; cases hk
  | cons j ks ih =>
    intro k hk
    rcases List.mem_cons.mp hk with e | hk
    · rw [e]
    · rcases List.mem_cons.mp hk with e | hk
      · rw [e]
      · exact ih k hk

theorem split_length (f : Rat → Gauss × Gauss) (ks : Kraus ι) :
    (split f ks).length = 2 * ks.length := by
  induction ks with
  | nil => rfl
  | cons j ks ih =>
    change (split f ks).length + 1 + 1 = 2 * (ks.length + 1)
    omega

/-- Ogni razionale non negativo è `|g|² + |h|²`: quattro quadrati. -/
theorem two_norms (w : Rat) (h : 0 ≤ w) : ∃ g k : Gauss, normSq g + normSq k = w := by
  obtain ⟨a, b, c, d, e⟩ := (FourSquares.rational_iff w).mpr h
  exact ⟨⟨a, b⟩, ⟨c, d⟩, by unfold normSq; grind⟩

/-- **Liste senza pesi.** Una lista a pesi non negativi è uguale, come
mappa, a una lista con tutti i pesi uguali a uno e il doppio degli
operatori. Non servono radici: serve il teorema dei quattro quadrati. -/
theorem unweighted (xs : List ι) (ks : Kraus ι) (hw : Weights ks) :
    ∃ us : Kraus ι, (∀ k ∈ us, k.1 = 1) ∧ us.length = 2 * ks.length ∧
      ∀ M r c, apply xs us M r c = apply xs ks M r c := by
  have ex : ∀ w : Rat, ∃ p : Gauss × Gauss, 0 ≤ w → normSq p.1 + normSq p.2 = w := by
    intro w
    by_cases h : 0 ≤ w
    · obtain ⟨g, k, e⟩ := two_norms w h
      exact ⟨(g, k), fun _ => e⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  let f : Rat → Gauss × Gauss := fun w => Classical.choose (ex w)
  have hf : ∀ k ∈ ks, normSq (f k.1).1 + normSq (f k.1).2 = k.1 := fun k hk =>
    Classical.choose_spec (ex k.1) (hw k hk)
  exact ⟨split f ks, split_unit f ks, split_length f ks, fun M r c => split_apply xs f ks hf M r c⟩

/-! Il numero di operatori non si conserva. -/

/-- `V†V = 3`: le colonne sono ortogonali e di norma quadra tre. -/
def vee : Mat Bool := fun r c =>
  if r then (if c then 1 else ⟨1, 1⟩) else (if c then ⟨-1, 1⟩ else 1)

/-- Il canale unitario `ρ ↦ V ρ V† / 3`, con un solo termine pesato. -/
def third : Kraus Bool := [(1/3, vee)]

theorem third_complete : Complete bits third := by
  intro r hr c hc
  cases r <;> cases c <;> decide +kernel

theorem third_unital : Unital bits third := by
  intro r hr c hc
  cases r <;> cases c <;> decide +kernel

theorem third_weights : Weights third := by
  intro k hk
  rcases List.mem_singleton.mp hk with rfl
  decide +kernel

/-- Nessun operatore solo, senza peso, è il canale `third`: servirebbe
`|K₀₀|² = 1/3`, e 3 non è somma di due quadrati razionali. -/
theorem third_no_single :
    ¬∃ K : Mat Bool, ∀ M r c, apply bits [(1, K)] M r c = apply bits third M r c := by
  rintro ⟨K, e⟩
  have h := e (unit false false) false false
  rw [apply_kern, apply_kern, ofChoi_unit bits bits_nodup _ false false (by decide) (by decide),
    ofChoi_unit bits bits_nodup _ false false (by decide) (by decide)] at h
  have v : kern third (false, false) (false, false) = real (1/3) := by decide +kernel
  rw [v] at h
  have r := congrArg Gauss.re h
  change (real 1 * (K false false * (K false false).conj) + 0).re = (real (1/3)).re at r
  simp [real, Gauss.conj] at r
  refine AccessCeiling.no_three_quarters ((K false false).re * (3/2)) ((K false false).im * (3/2))
    ?_
  grind

/-- Con due operatori senza peso il canale `third` si scrive:
`1/3 = |(1 + i)/3|² + |1/3|²`. -/
theorem third_two (M : Mat Bool) (r c : Bool) :
    apply bits [(1, scale ⟨1/3, 1/3⟩ vee), (1, scale ⟨1/3, 0⟩ vee)] M r c =
      apply bits third M r c :=
  split_apply bits (fun _ => (⟨1/3, 1/3⟩, ⟨1/3, 0⟩)) third (fun k hk => by
    rcases List.mem_singleton.mp hk with rfl
    decide +kernel) M r c

/-- I tre fatti insieme: `third` è un canale, non ha una lista di un solo
operatore senza peso, e ne ha una di due. -/
theorem third_rank :
    Complete bits third ∧ Weights third ∧
      (¬∃ K : Mat Bool, ∀ M r c, apply bits [(1, K)] M r c = apply bits third M r c) ∧
      ∃ K L : Mat Bool, ∀ M r c, apply bits [(1, K), (1, L)] M r c = apply bits third M r c :=
  ⟨third_complete, third_weights, third_no_single, _, _, third_two⟩

end Universe.ChoiKraus
