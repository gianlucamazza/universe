/-
Completa positività dei canali di Kraus, e una mappa che non la ha.

`Universe.KrausChannels.apply_positive` dice che un canale manda operatori
positivi in operatori positivi. La completa positività è un enunciato
diverso: la mappa resta positiva quando accanto al sistema c'è un
ausiliario che non tocca. `ampliate E` è `E ⊗ id` su matrici con indici in
`ι × κ`; l'ausiliario ha indici in una lista `ys` qualunque.

Positivo. `kraus_completely_positive`: una lista di Kraus a pesi non
negativi è completamente positiva, per ogni ausiliario finito. La prova è
`ampliate_lift`: `E ⊗ id` è il canale di Kraus con operatori `K ⊗ 1`.
`ampliate_state`: se la lista è completa, `E ⊗ id` manda stati in stati.

Negativo. La trasposta conserva traccia, hermitianità e positività
(`transpose_state`), ma con un ausiliario di un qubit manda lo stato
`bell` in un operatore non positivo (`transpose_not_completely_positive`).
Quindi non ha nessuna lista di Kraus a pesi non negativi
(`transpose_not_kraus`): positiva e completamente positiva sono proprietà
distinte, e la seconda non segue dalla prima.

La positività è sui vettori razionali di Gauss, come in
`Universe.KrausChannels`.
-/
import Universe.KrausChannels

namespace Universe.CompletePositivity

open Universe.Ring Universe.JointReaders
open Universe.Recoverability (total total_congr total_zero total_add total_mul total_comm)
open Universe.LocalRecovery (normSq normSq_nonneg)
open Universe.NoiseChannels (real)
open Universe.ReaderIndependence (pairs mem_pairs)
open Universe.KrausChannels

variable {ι κ : Type}

/-- Identità dell'anello di Gauss, ridotta alle due componenti razionali. -/
local macro "gring" : tactic => `(tactic| (ext <;> simp [Gauss.conj] <;> grind))

/-! Somme su coppie di indici. -/

private theorem total_append {α : Type} (s t : List α) (f : α → Gauss) :
    total (s ++ t) f = total s f + total t f := by
  induction s with
  | nil => exact (Gauss.zero_add _).symm
  | cons i s ih =>
    change f i + total (s ++ t) f = f i + total s f + total t f
    rw [ih, Gauss.add_assoc]

private theorem total_map {α β : Type} (s : List α) (g : α → β) (f : β → Gauss) :
    total (s.map g) f = total s fun i => f (g i) := by
  induction s with
  | nil => rfl
  | cons i s ih => exact congrArg (f (g i) + ·) ih

/-- La somma sulle coppie è la somma iterata. -/
theorem total_pairs (xs : List ι) (ys : List κ) (f : ι × κ → Gauss) :
    total (pairs xs ys) f = total xs fun x => total ys fun y => f (x, y) := by
  unfold pairs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, total_append, total_map, ih]
    rfl

/-! `E ⊗ id` e `K ⊗ 1`. -/

/-- `E ⊗ id`: la mappa `E` sul sistema, l'ausiliario intatto. -/
def ampliate (E : Mat ι → Mat ι) (M : Mat (ι × κ)) : Mat (ι × κ) :=
  fun r c => E (fun i j => M (i, r.2) (j, c.2)) r.1 c.1

/-- `K ⊗ 1`. -/
def lift [DecidableEq κ] (K : Mat ι) : Mat (ι × κ) :=
  fun r c => if r.2 = c.2 then K r.1 c.1 else 0

/-- La lista di Kraus con operatori `K ⊗ 1` e gli stessi pesi. -/
def lifts [DecidableEq κ] (ks : Kraus ι) : Kraus (ι × κ) := ks.map fun k => (k.1, lift k.2)

private theorem pick [DecidableEq κ] (ys : List κ) (hn : ys.Nodup) (a : κ) (ha : a ∈ ys)
    (x : Gauss) (f : κ → Gauss) :
    total ys (fun b => (if a = b then x else 0) * f b) = x * f a := by
  rw [total_congr ys _ (fun b => one a b * (x * f b)) fun b _ => by
    unfold one
    split <;> gring]
  exact total_one ys hn a ha _

/-- `(K ⊗ 1) M (K ⊗ 1)†`, elemento per elemento: `K` agisce sul blocco di
`M` con gli indici dell'ausiliario fissati. -/
theorem conj_lift [DecidableEq κ] (xs : List ι) (ys : List κ) (hn : ys.Nodup) (K : Mat ι)
    (M : Mat (ι × κ)) (r c : ι × κ) (hr : r.2 ∈ ys) (hc : c.2 ∈ ys) :
    conj (pairs xs ys) (lift K) M r c = conj xs K (fun i j => M (i, r.2) (j, c.2)) r.1 c.1 := by
  unfold conj mul dag
  rw [total_pairs]
  refine total_congr _ _ _ fun b1 _ => ?_
  have inner : ∀ b : ι × κ, total (pairs xs ys) (fun a => lift K r a * M a b) =
      total xs fun a1 => K r.1 a1 * M (a1, r.2) b := by
    intro b
    rw [total_pairs]
    exact total_congr _ _ _ fun a1 _ => pick ys hn r.2 hr (K r.1 a1) fun a2 => M (a1, a2) b
  rw [total_congr ys _ (fun b2 => (if c.2 = b2 then (K c.1 b1).conj else 0) *
      total xs fun a1 => K r.1 a1 * M (a1, r.2) (b1, b2)) fun b2 _ => by
    rw [inner]
    unfold lift
    split <;> gring]
  rw [pick ys hn c.2 hc]
  exact Gauss.mul_comm _ _

/-- `E ⊗ id` di un canale di Kraus è il canale con operatori `K ⊗ 1`. -/
theorem ampliate_lift [DecidableEq κ] (xs : List ι) (ys : List κ) (hn : ys.Nodup)
    (ks : Kraus ι) (M : Mat (ι × κ)) (r c : ι × κ) (hr : r.2 ∈ ys) (hc : c.2 ∈ ys) :
    apply (pairs xs ys) (lifts ks) M r c = ampliate (apply xs ks) M r c := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change real k.1 * conj (pairs xs ys) (lift k.2) M r c + apply (pairs xs ys) (lifts ks) M r c =
      real k.1 * conj xs k.2 (fun i j => M (i, r.2) (j, c.2)) r.1 c.1 +
        apply xs ks (fun i j => M (i, r.2) (j, c.2)) r.1 c.1
    rw [conj_lift xs ys hn k.2 M r c hr hc, ih]
    rfl

theorem lifts_weights [DecidableEq κ] (ks : Kraus ι) (hw : Weights ks) :
    Weights (lifts (κ := κ) ks) := by
  intro k hk
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
  exact hw j hj

/-- La forma `⟨v, M v⟩` legge `M` solo sugli indici della lista. -/
theorem form_congr (xs : List ι) (v : Vec ι) (A B : Mat ι)
    (h : ∀ r ∈ xs, ∀ c ∈ xs, A r c = B r c) : form xs v A = form xs v B := by
  unfold form dot act
  exact total_congr _ _ _ fun r hr => by
    rw [total_congr xs _ _ fun k hk => by rw [h r hr k hk]]

/-- Completa positività. Una lista di Kraus a pesi non negativi resta
positiva accanto a un ausiliario finito qualunque: se `M` è positivo sul
sistema composto, lo è anche `(E ⊗ id)(M)`. -/
theorem kraus_completely_positive [DecidableEq κ] (xs : List ι) (ys : List κ) (hn : ys.Nodup)
    (ks : Kraus ι) (hw : Weights ks) (M : Mat (ι × κ)) (h : Positive (pairs xs ys) M) :
    Positive (pairs xs ys) (ampliate (apply xs ks) M) := by
  intro v
  rw [form_congr (pairs xs ys) v _ (apply (pairs xs ys) (lifts ks) M) fun r hr c hc =>
    (ampliate_lift xs ys hn ks M r c (mem_pairs.mp hr).2 (mem_pairs.mp hc).2).symm]
  exact apply_positive (pairs xs ys) (lifts ks) (lifts_weights ks hw) M h v

/-! Stati in stati sul sistema composto. -/

/-- `(K M K†)† = K M† K†`, senza ipotesi su `M`. -/
theorem conj_dag (xs : List ι) (K M : Mat ι) (r c : ι) :
    (conj xs K M c r).conj = conj xs K (dag M) r c := by
  unfold conj mul dag
  have L : (total xs fun b => (total xs fun a => K c a * M a b) * (K r b).conj).conj =
      total xs fun b => total xs fun a => K r b * (M a b).conj * (K c a).conj := by
    rw [conj_total]
    refine total_congr _ _ _ fun b _ => ?_
    have e : ((total xs fun a => K c a * M a b) * (K r b).conj).conj =
        (total xs fun a => (K c a * M a b).conj) * K r b := by
      rw [← conj_total]
      gring
    rw [e, ← total_mul_right]
    exact total_congr _ _ _ fun a _ => by gring
  have R : (total xs fun b => (total xs fun a => K r a * (M b a).conj) * (K c b).conj) =
      total xs fun a => total xs fun b => K r a * (M b a).conj * (K c b).conj := by
    rw [total_comm]
    exact total_congr _ _ _ fun b _ => (total_mul_right _ _ _).symm
  rw [L, R]

/-- Un canale commuta con l'aggiunto: `E(M)† = E(M†)`. -/
theorem apply_dag (xs : List ι) (ks : Kraus ι) (M : Mat ι) (r c : ι) :
    (apply xs ks M c r).conj = apply xs ks (dag M) r c := by
  induction ks with
  | nil => exact (show Gauss.conj 0 = (0 : Gauss) by decide +kernel)
  | cons k ks ih =>
    change (real k.1 * conj xs k.2 M c r + apply xs ks M c r).conj =
      real k.1 * conj xs k.2 (dag M) r c + apply xs ks (dag M) r c
    rw [← ih, ← conj_dag xs k.2 M r c]
    generalize conj xs k.2 M c r = a
    generalize apply xs ks M c r = b
    simp only [real]
    gring

/-- `E ⊗ id` conserva l'hermitianità. -/
theorem ampliate_hermitian (xs : List ι) (ks : Kraus ι) (M : Mat (ι × κ)) (h : Hermitian M) :
    Hermitian (ampliate (apply xs ks) M) := by
  intro r c
  change (apply xs ks (fun i j => M (i, c.2) (j, r.2)) c.1 r.1).conj =
    apply xs ks (fun i j => M (i, r.2) (j, c.2)) r.1 c.1
  rw [apply_dag]
  have e : dag (fun i j => M (i, c.2) (j, r.2)) = fun i j => M (i, r.2) (j, c.2) := by
    funext i j
    exact h _ _
  rw [e]

/-- `E ⊗ id` conserva la traccia, se `E` è completo. -/
theorem ampliate_trace [DecidableEq ι] (xs : List ι) (hx : xs.Nodup) (ys : List κ)
    (ks : Kraus ι) (hc : Complete xs ks) (M : Mat (ι × κ)) :
    tr (pairs xs ys) (ampliate (apply xs ks) M) = tr (pairs xs ys) M := by
  have e1 : tr (pairs xs ys) (ampliate (apply xs ks) M) =
      total ys fun y => tr xs (apply xs ks fun i j => M (i, y) (j, y)) := by
    unfold tr
    rw [total_pairs, total_comm]
    rfl
  have e2 : tr (pairs xs ys) M = total ys fun y => tr xs fun i j => M (i, y) (j, y) := by
    unfold tr
    rw [total_pairs, total_comm]
  rw [e1, e2]
  exact total_congr _ _ _ fun y _ => trace_preserving xs hx ks hc _

/-- Un canale completo a pesi non negativi, accanto a un ausiliario
intatto, manda stati del sistema composto in stati. -/
theorem ampliate_state [DecidableEq ι] [DecidableEq κ] (xs : List ι) (hx : xs.Nodup)
    (ys : List κ) (hy : ys.Nodup) (ks : Kraus ι) (hc : Complete xs ks) (hw : Weights ks)
    (M : Mat (ι × κ)) (h : State (pairs xs ys) M) :
    State (pairs xs ys) (ampliate (apply xs ks) M) :=
  ⟨ampliate_hermitian xs ks M h.hermitian,
    kraus_completely_positive xs ys hy ks hw M h.positive,
    (ampliate_trace xs hx ys ks hc M).trans h.trace⟩

/-! La trasposta: positiva, non completamente positiva. -/

def transpose (M : Mat ι) : Mat ι := fun r c => M c r

theorem transpose_trace (xs : List ι) (M : Mat ι) : tr xs (transpose M) = tr xs M := rfl

theorem transpose_hermitian (M : Mat ι) (h : Hermitian M) : Hermitian (transpose M) :=
  fun r c => h c r

/-- `⟨v, Mᵀ v⟩ = ⟨v̄, M v̄⟩`. -/
theorem transpose_form (xs : List ι) (v : Vec ι) (M : Mat ι) :
    form xs v (transpose M) = form xs (fun x => (v x).conj) M := by
  unfold form dot act transpose
  rw [total_congr xs _ (fun r => total xs fun k => (v r).conj * (M k r * v k)) fun r _ =>
    (total_mul _ _ _).symm]
  rw [total_comm]
  refine total_congr _ _ _ fun k _ => ?_
  rw [← total_mul]
  exact total_congr _ _ _ fun r _ => by gring

/-- La trasposta è positiva. -/
theorem transpose_positive (xs : List ι) (M : Mat ι) (h : Positive xs M) :
    Positive xs (transpose M) := by
  intro v
  rw [transpose_form]
  exact h _

/-- La trasposta manda stati in stati: conserva traccia, hermitianità e
positività. -/
theorem transpose_state (xs : List ι) (M : Mat ι) (h : State xs M) : State xs (transpose M) :=
  ⟨transpose_hermitian M h.hermitian, transpose_positive xs M h.positive,
    (transpose_trace xs M).trans h.trace⟩

/-- Sistema e ausiliario di un qubit ciascuno. -/
def both : List (Bool × Bool) := pairs bits bits

/-- Lo stato di Bell `(|00⟩ + |11⟩)/√2`, come operatore. -/
def bell : Mat (Bool × Bool) := fun r c => if r.1 = r.2 ∧ c.1 = c.2 then real (1/2) else 0

/-- `|01⟩ − |10⟩`. -/
def singlet : Vec (Bool × Bool) :=
  fun x => if x = (false, true) then 1 else if x = (true, false) then -1 else 0

theorem bell_state : State both bell := by
  refine ⟨fun r c => ?_, fun v => ?_, by decide +kernel⟩
  · obtain ⟨r1, r2⟩ := r
    obtain ⟨c1, c2⟩ := c
    cases r1 <;> cases r2 <;> cases c1 <;> cases c2 <;> decide +kernel
  · have s := normSq_nonneg (v (false, false) + v (true, true))
    simp [form, dot, act, both, pairs, bits, total, bell, real, Gauss.conj, normSq] at s ⊢
    grind

/-- La trasposta sul sistema, con l'ausiliario intatto, manda lo stato di
Bell nello scambio diviso due, che vale `−1` su `|01⟩ − |10⟩`. -/
theorem transpose_bell : (form both singlet (ampliate transpose bell)).re = -1 := by
  decide +kernel

/-- La trasposta non è completamente positiva: `bell` è uno stato del
sistema composto, e la sua immagine non è positiva. -/
theorem transpose_not_completely_positive :
    State both bell ∧ ¬Positive both (ampliate transpose bell) := by
  refine ⟨bell_state, fun h => ?_⟩
  have k := h singlet
  rw [transpose_bell] at k
  exact absurd k (by decide +kernel)

/-- Quindi la trasposta non ha nessuna lista di Kraus a pesi non negativi:
manda stati in stati e non è un canale. -/
theorem transpose_not_kraus :
    ¬∃ ks : Kraus Bool, Weights ks ∧ ∀ M : Mat Bool, apply bits ks M = transpose M := by
  rintro ⟨ks, hw, e⟩
  have p := kraus_completely_positive bits bits bits_nodup ks hw bell bell_state.positive
  have same : ampliate (apply bits ks) bell = ampliate transpose bell := by
    funext r c
    unfold ampliate
    rw [e]
  rw [same] at p
  exact transpose_not_completely_positive.2 p

end Universe.CompletePositivity
