/-
Canali in forma di Kraus, in dimensione finita, sui razionali di Gauss.

Gli indici stanno in una lista `xs` senza ripetizioni: `[false, true]` per
un qubit, le parole di lunghezza `n` per `n` registri. Un canale è una
lista di coppie `(w, K)`: `ρ ↦ Σ w K ρ K†`, con `w ≥ 0` razionale.
L'operatore di Kraus usuale è `√w K`; il peso evita la radice.
`Complete` è la condizione `Σ w K†K = 1` sugli indici di `xs`.

Stati. `trace_preserving`, `apply_hermitian`, `apply_positive`,
`apply_state`: sotto `Complete` e pesi non negativi uno stato va in uno
stato. La positività è sui vettori razionali di Gauss.

Lettura. `reading_compatible`: la diagonale dell'immagine del blocco fuori
diagonale è un guadagno compatibile con le due leggi di lettura. È
l'ipotesi di `bit_flip_ceiling` e di `damp_ceiling`, che quindi valgono per
il canale e non per un guadagno arbitrario (`flip_reading_ceiling`,
`damp_reading_ceiling`). `overlap_ceiling`: nessun canale e nessuna lettura
distinguono i rami meglio di quanto permetta il loro prodotto scalare.

Porte. `gain_pieces`, `piece_compatible`: dopo il canale, il guadagno di
ogni porta isometrica è una somma sugli operatori di Kraus, compatibile con
le leggi dell'indice di Kraus nei due rami. Quindi `gain_ceiling`: non
supera `‖u‖² ‖v‖²`, e `environment_ceiling`: se l'ambiente distingue i rami
con errore `e`, ogni porta recupera al più `4e(1 − e)`. Sulla copia i
massimi su tutte le porte sono `1`, `(1 − 2p)²`, `(1 − q)²`, `s²`
(`copy_best_gain`), raggiunti dalla porta X. Su `n` copie, per ogni porta
isometrica anche non prodotto, sono `(1 − 2p)²ⁿ`, `(1 − q)²ⁿ`, `s²ⁿ`
(`records_best_gain`, `flip_gate_isometry`).

Negativo. Il tetto dell'indice dipende dalla rappresentazione
(`phase_representations`). I tetti di lettura non limitano le porte
(`reading_ceiling_not_gate`). Una miscela di leggi classiche è un canale
(`classical_entry`) con la stessa lettura del bit flip e recupero nullo
(`classical_same_reading`, `classical_gain`); un canale fisico non agisce
sulla sola legge (`rotation_reads_coherence`).

Due registri. `correlated_reading`: il flip congiunto è il mescolamento
simmetrico della legge congiunta; lascia la parità (`correlated_parity`),
i flip indipendenti no (`independent_parity`). Il tetto resta `4p(1 − p)`
(`correlated_ceiling`) ed è raggiunto a `p = 1/5`, sopra il tetto prodotto
(`correlated_sharp`). Lo smorzamento congiunto è il caso non unitale
(`joint_damp_complete`, `joint_damp_not_unital`, `joint_damp_ceiling`).
-/
import Universe.NoiseRecords

namespace Universe.KrausChannels

open Universe.Ring Universe.JointReaders
open Universe.Recoverability (total total_congr total_zeros total_zero total_add total_mul
  total_comm)
open Universe.LocalRecovery (normSq normSq_nonneg normSq_mul normSq_eq_zero)
open Universe.NoiseChannels (real)
open Universe.DecoderRobustness (mix wrongMass error_ceiling)
open Universe.ReaderIndependence (words)

variable {ι : Type}

/-- Identità dell'anello di Gauss, ridotta alle due componenti razionali. -/
local macro "gring" : tactic => `(tactic| (ext <;> simp [Gauss.conj] <;> grind))

/-! Matrici e vettori su una lista di indici. -/

abbrev Mat (ι : Type) := ι → ι → Gauss

abbrev Vec (ι : Type) := ι → Gauss

def mul (xs : List ι) (A B : Mat ι) : Mat ι := fun r c => total xs fun k => A r k * B k c

def dag (A : Mat ι) : Mat ι := fun r c => (A c r).conj

def tr (xs : List ι) (A : Mat ι) : Gauss := total xs fun x => A x x

def act (xs : List ι) (A : Mat ι) (v : Vec ι) : Vec ι := fun r => total xs fun k => A r k * v k

/-- `|u⟩⟨v|`. -/
def outer (u v : Vec ι) : Mat ι := fun r c => u r * (v c).conj

/-- `⟨u, w⟩`, antilineare nel primo argomento. -/
def dot (xs : List ι) (u w : Vec ι) : Gauss := total xs fun r => (u r).conj * w r

/-- `‖v‖²`. -/
def norm (xs : List ι) (v : Vec ι) : Rat := sum xs fun x => normSq (v x)

/-- `⟨v, M v⟩`. -/
def form (xs : List ι) (v : Vec ι) (M : Mat ι) : Gauss := dot xs v (act xs M v)

/-- `K M K†`. -/
def conj (xs : List ι) (K M : Mat ι) : Mat ι := mul xs (mul xs K M) (dag K)

def one [DecidableEq ι] : Mat ι := fun r c => if r = c then 1 else 0

/-- Lista di Kraus pesata. -/
abbrev Kraus (ι : Type) := List (Rat × Mat ι)

/-- `ρ ↦ Σ w K ρ K†`. -/
def apply (xs : List ι) : Kraus ι → Mat ι → Mat ι
  | [], _ => fun _ _ => 0
  | k :: ks, M => fun r c => real k.1 * conj xs k.2 M r c + apply xs ks M r c

/-- `Σ w K†K`. -/
def gram (xs : List ι) : Kraus ι → Mat ι
  | [] => fun _ _ => 0
  | k :: ks => fun r c => real k.1 * mul xs (dag k.2) k.2 r c + gram xs ks r c

/-- `Σ w K K†`: l'immagine dell'identità. -/
def cogram (xs : List ι) : Kraus ι → Mat ι
  | [] => fun _ _ => 0
  | k :: ks => fun r c => real k.1 * mul xs k.2 (dag k.2) r c + cogram xs ks r c

/-- Conservazione della traccia: `Σ w K†K = 1` sugli indici di `xs`. -/
def Complete [DecidableEq ι] (xs : List ι) (ks : Kraus ι) : Prop :=
  ∀ r ∈ xs, ∀ c ∈ xs, gram xs ks r c = one r c

/-- Pesi non negativi. Senza questa ipotesi la mappa conserva la traccia
ma non la positività. -/
def Weights (ks : Kraus ι) : Prop := ∀ k ∈ ks, 0 ≤ k.1

/-- Canale unitale: `Σ w K K† = 1`. -/
def Unital [DecidableEq ι] (xs : List ι) (ks : Kraus ι) : Prop :=
  ∀ r ∈ xs, ∀ c ∈ xs, cogram xs ks r c = one r c

def Hermitian (M : Mat ι) : Prop := ∀ r c, (M c r).conj = M r c

/-- Positività sui vettori razionali di Gauss. -/
def Positive (xs : List ι) (M : Mat ι) : Prop := ∀ v : Vec ι, 0 ≤ (form xs v M).re

structure State (xs : List ι) (M : Mat ι) : Prop where
  hermitian : Hermitian M
  positive : Positive xs M
  trace : tr xs M = 1

/-! Somme. -/

theorem total_mul_right {α : Type} (s : List α) (f : α → Gauss) (c : Gauss) :
    total s (fun i => f i * c) = total s f * c := by
  rw [Gauss.mul_comm, ← total_mul]
  exact total_congr _ _ _ fun i _ => Gauss.mul_comm _ _

theorem conj_total {α : Type} (s : List α) (f : α → Gauss) :
    (total s f).conj = total s fun i => (f i).conj := by
  induction s with
  | nil => exact (show Gauss.conj 0 = (0 : Gauss) by decide +kernel)
  | cons i s ih =>
    change (f i + total s f).conj = (f i).conj + total s _
    rw [← ih]
    gring

theorem re_total {α : Type} (s : List α) (f : α → Gauss) :
    (total s f).re = sum s fun i => (f i).re := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change (f i + total s f).re = (f i).re + sum s _
    rw [← ih]
    rfl

/-- La somma su una riga dell'identità estrae un termine. -/
theorem total_one [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (r : ι) (hr : r ∈ xs)
    (f : ι → Gauss) : total xs (fun k => one r k * f k) = f r := by
  induction xs with
  | nil => cases hr
  | cons x xs ih =>
    have hx := List.nodup_cons.mp hn
    change one r x * f x + total xs _ = f r
    by_cases e : r = x
    · subst e
      rw [total_zero xs _ fun k hk => by
        have : r ≠ k := fun h => hx.1 (h ▸ hk)
        simp only [one, this, ite_false]
        exact Gauss.zero_mul _]
      simp only [one, ite_true]
      gring
    · have hr' : r ∈ xs := by
        rcases List.mem_cons.mp hr with h | h
        · exact absurd h e
        · exact h
      rw [ih hx.2 hr']
      simp only [one, e, ite_false]
      gring

/-- Cauchy–Schwarz per contributi compatibili, senza radici. -/
theorem compatible_total {α : Type} (s : List α) (G : α → Gauss) (P Q : α → Rat)
    (hP : ∀ x ∈ s, 0 ≤ P x) (hQ : ∀ x ∈ s, 0 ≤ Q x)
    (h : ∀ x ∈ s, normSq (G x) ≤ P x * Q x) :
    normSq (total s G) ≤ sum s P * sum s Q := by
  induction s with
  | nil => exact (show normSq 0 ≤ (0 : Rat) * 0 by decide +kernel)
  | cons x s ih =>
    have m := List.mem_cons_self (a := x) (l := s)
    have sub : ∀ y ∈ s, y ∈ x :: s := fun y hy => List.mem_cons_of_mem _ hy
    exact schwarz_add (G x) (total s G) (P x) (Q x) (sum s P) (sum s Q) (hP x m) (hQ x m)
      (sum_nonneg _ _ fun y hy => hP y (sub y hy)) (sum_nonneg _ _ fun y hy => hQ y (sub y hy))
      (h x m) (ih (fun y hy => hP y (sub y hy)) (fun y hy => hQ y (sub y hy))
        fun y hy => h y (sub y hy))

/-! Algebra delle matrici. -/

theorem act_mul (xs : List ι) (A B : Mat ι) (v : Vec ι) :
    act xs (mul xs A B) v = act xs A (act xs B v) := by
  funext r
  unfold act mul
  rw [total_congr xs _ (fun k => total xs fun j => A r j * (B j k * v k)) fun k _ => by
    rw [← total_mul_right]
    exact total_congr _ _ _ fun j _ => Gauss.mul_assoc _ _ _]
  rw [total_comm]
  exact total_congr _ _ _ fun j _ => total_mul _ _ _

theorem dot_adjoint (xs : List ι) (A : Mat ι) (u w : Vec ι) :
    dot xs u (act xs A w) = dot xs (act xs (dag A) u) w := by
  unfold dot act dag
  rw [total_congr xs _ (fun r => total xs fun k => (u r).conj * (A r k * w k)) fun r _ =>
    (total_mul _ _ _).symm]
  rw [total_comm]
  refine total_congr _ _ _ fun k _ => ?_
  rw [conj_total, ← total_mul_right]
  exact total_congr _ _ _ fun r _ => by gring

/-- `⟨v, K M K† v⟩ = ⟨K†v, M K†v⟩`. -/
theorem form_conj (xs : List ι) (K M : Mat ι) (v : Vec ι) :
    form xs v (conj xs K M) = form xs (act xs (dag K) v) M := by
  unfold form conj
  rw [act_mul, act_mul, dot_adjoint]

/-- `K |u⟩⟨v| K† = |Ku⟩⟨Kv|`. -/
theorem conj_outer (xs : List ι) (K : Mat ι) (u v : Vec ι) :
    conj xs K (outer u v) = outer (act xs K u) (act xs K v) := by
  funext r c
  unfold conj mul dag outer act
  rw [conj_total, ← total_mul]
  refine total_congr _ _ _ fun b _ => ?_
  rw [total_congr xs _ (fun a => K r a * u a * (v b).conj) fun a _ =>
    (Gauss.mul_assoc _ _ _).symm, total_mul_right]
  gring

/-- `tr(K M K†) = tr(K†K M)`. -/
theorem trace_conj (xs : List ι) (K M : Mat ι) :
    tr xs (conj xs K M) = tr xs (mul xs (mul xs (dag K) K) M) := by
  unfold tr conj mul dag
  have L : (total xs fun x => total xs fun b =>
      (total xs fun a => K x a * M a b) * (K x b).conj) =
      total xs fun x => total xs fun b => total xs fun a =>
        (K x b).conj * K x a * M a b :=
    total_congr _ _ _ fun x _ => total_congr _ _ _ fun b _ => by
      rw [← total_mul_right]
      exact total_congr _ _ _ fun a _ => by gring
  have R : (total xs fun b => total xs fun a =>
      (total xs fun x => (K x b).conj * K x a) * M a b) =
      total xs fun x => total xs fun b => total xs fun a =>
        (K x b).conj * K x a * M a b := by
    rw [total_congr xs _ (fun b => total xs fun x => total xs fun a =>
      (K x b).conj * K x a * M a b) fun b _ => by
        rw [total_comm]
        exact total_congr _ _ _ fun a _ => (total_mul_right _ _ _).symm]
    rw [total_comm]
  rw [L, R]

theorem mul_lin (xs : List ι) (w : Gauss) (A B M : Mat ι) (r c : ι) :
    mul xs (fun r c => w * A r c + B r c) M r c = w * mul xs A M r c + mul xs B M r c := by
  unfold mul
  rw [← total_mul, ← total_add]
  exact total_congr _ _ _ fun k _ => by gring

theorem tr_lin (xs : List ι) (w : Gauss) (A B : Mat ι) :
    tr xs (fun r c => w * A r c + B r c) = w * tr xs A + tr xs B := by
  unfold tr
  rw [← total_mul, ← total_add]

/-- `tr(E(M)) = tr((Σ w K†K) M)`, senza ipotesi. -/
theorem trace_apply (xs : List ι) (ks : Kraus ι) (M : Mat ι) :
    tr xs (apply xs ks M) = tr xs (mul xs (gram xs ks) M) := by
  induction ks with
  | nil =>
    unfold tr mul
    simp only [apply, gram]
    rw [total_zeros]
    exact (total_zero _ _ fun x _ => total_zero _ _ fun k _ => Gauss.zero_mul _).symm
  | cons k ks ih =>
    change tr xs (fun r c => real k.1 * conj xs k.2 M r c + apply xs ks M r c) =
      tr xs (mul xs (fun r c => real k.1 * mul xs (dag k.2) k.2 r c + gram xs ks r c) M)
    rw [tr_lin, ih, trace_conj]
    have e : mul xs (fun r c => real k.1 * mul xs (dag k.2) k.2 r c + gram xs ks r c) M =
        fun r c => real k.1 * mul xs (mul xs (dag k.2) k.2) M r c +
          mul xs (gram xs ks) M r c := by
      funext r c
      exact mul_lin _ _ _ _ _ _ _
    rw [e, tr_lin]

/-! Uno stato va in uno stato. -/

/-- Un canale completo conserva la traccia di ogni operatore. -/
theorem trace_preserving [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (ks : Kraus ι)
    (hc : Complete xs ks) (M : Mat ι) : tr xs (apply xs ks M) = tr xs M := by
  rw [trace_apply]
  unfold tr mul
  exact total_congr _ _ _ fun r hr => by
    rw [total_congr xs _ (fun k => one r k * M k r) fun k hk => by rw [hc r hr k hk]]
    exact total_one xs hn r hr _

/-- Viceversa: la traccia delle unità di matrice legge `Σ w K†K`. -/
theorem trace_unit [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (ks : Kraus ι) (a b : ι) (ha : a ∈ xs)
    (hb : b ∈ xs) :
    tr xs (apply xs ks (fun r c => one a r * one b c)) = gram xs ks b a := by
  rw [trace_apply]
  unfold tr mul
  rw [total_congr xs _ (fun r => one b r * gram xs ks r a) fun r _ => by
    rw [total_congr xs _ (fun k => one a k * (gram xs ks r k * one b r)) fun k _ => by gring]
    rw [total_one xs hn a ha]
    gring]
  exact total_one xs hn b hb _

/-- La conservazione della traccia equivale a `Complete`. -/
theorem trace_preserving_iff [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (ks : Kraus ι) :
    (∀ M, tr xs (apply xs ks M) = tr xs M) ↔ Complete xs ks := by
  refine ⟨fun h r hr c hc => ?_, fun h M => trace_preserving xs hn ks h M⟩
  rw [← trace_unit xs hn ks c r hc hr, h]
  unfold tr
  rw [total_congr xs _ (fun k => one c k * one r k) fun k _ => rfl, total_one xs hn c hc]

theorem real_conj (w : Rat) : (real w).conj = real w := by
  simp [real, Gauss.conj]

theorem conj_hermitian (xs : List ι) (K M : Mat ι) (h : Hermitian M) :
    Hermitian (conj xs K M) := by
  intro r c
  unfold conj mul dag
  have L : (total xs fun b => (total xs fun a => K c a * M a b) * (K r b).conj).conj =
      total xs fun b => total xs fun a => K r b * M b a * (K c a).conj := by
    rw [conj_total]
    refine total_congr _ _ _ fun b _ => ?_
    have e : ((total xs fun a => K c a * M a b) * (K r b).conj).conj =
        (total xs fun a => (K c a * M a b).conj) * K r b := by
      rw [← conj_total]
      gring
    rw [e, ← total_mul_right]
    exact total_congr _ _ _ fun a _ => by
      rw [← h b a]
      gring
  have R : (total xs fun b => (total xs fun a => K r a * M a b) * (K c b).conj) =
      total xs fun a => total xs fun b => K r a * M a b * (K c b).conj := by
    rw [total_comm]
    exact total_congr _ _ _ fun b _ => (total_mul_right _ _ _).symm
  rw [L, R]

theorem apply_hermitian (xs : List ι) (ks : Kraus ι) (M : Mat ι) (h : Hermitian M) :
    Hermitian (apply xs ks M) := by
  induction ks with
  | nil => intro r c; exact (show Gauss.conj 0 = (0 : Gauss) by decide +kernel)
  | cons k ks ih =>
    intro r c
    change (real k.1 * conj xs k.2 M c r + apply xs ks M c r).conj =
      real k.1 * conj xs k.2 M r c + apply xs ks M r c
    rw [← ih r c, ← conj_hermitian xs k.2 M h r c]
    generalize conj xs k.2 M c r = a
    generalize apply xs ks M c r = b
    simp only [real]
    gring

theorem form_lin (xs : List ι) (v : Vec ι) (w : Gauss) (A B : Mat ι) :
    form xs v (fun r c => w * A r c + B r c) = w * form xs v A + form xs v B := by
  unfold form dot act
  rw [← total_mul, ← total_add]
  refine total_congr _ _ _ fun r _ => ?_
  rw [total_congr xs _ (fun k => w * (A r k * v k) + B r k * v k) fun k _ => by gring,
    total_add, total_mul]
  gring

/-- `⟨v, E(M) v⟩` è somma pesata di `⟨K†v, M K†v⟩`: pesi non negativi
conservano la positività. -/
theorem apply_positive (xs : List ι) (ks : Kraus ι) (hw : Weights ks) (M : Mat ι)
    (h : Positive xs M) : Positive xs (apply xs ks M) := by
  induction ks with
  | nil =>
    intro v
    have z : form xs v (fun _ _ => 0) = 0 := by
      unfold form dot act
      exact total_zero _ _ fun r _ => by
        rw [total_zero xs _ fun k _ => Gauss.zero_mul _]
        exact Gauss.mul_zero _
    change 0 ≤ (form xs v (fun _ _ => 0)).re
    rw [z]
    exact Rat.le_refl
  | cons k ks ih =>
    intro v
    change 0 ≤ (form xs v (fun r c => real k.1 * conj xs k.2 M r c + apply xs ks M r c)).re
    rw [form_lin, form_conj]
    have a := Rat.mul_nonneg (hw k (List.mem_cons_self ..)) (h (act xs (dag k.2) v))
    have b := ih (fun j hj => hw j (List.mem_cons_of_mem _ hj)) v
    simp only [real, Gauss.re_add, Gauss.re_mul] at a b ⊢
    grind

/-- Un canale completo a pesi non negativi manda stati in stati. -/
theorem apply_state [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (ks : Kraus ι) (hc : Complete xs ks)
    (hw : Weights ks) (M : Mat ι) (h : State xs M) : State xs (apply xs ks M) :=
  ⟨apply_hermitian xs ks M h.hermitian, apply_positive xs ks hw M h.positive,
    (trace_preserving xs hn ks hc M).trans h.trace⟩

/-! Lettura: la diagonale del blocco fuori diagonale è compatibile. -/

/-- Probabilità dell'esito `x`: l'elemento diagonale. -/
def reading (M : Mat ι) (x : ι) : Rat := (M x x).re

private theorem term (w : Rat) (a b : Gauss) :
    normSq (real w * (a * b.conj)) = (real w * (a * a.conj)).re * (real w * (b * b.conj)).re := by
  simp [normSq, real, Gauss.conj]
  grind

private theorem term_nonneg (w : Rat) (hw : 0 ≤ w) (a : Gauss) :
    0 ≤ (real w * (a * a.conj)).re := by
  have := Rat.mul_nonneg hw (normSq_nonneg a)
  simp [normSq, real, Gauss.conj] at this ⊢
  grind

private theorem reading_aux (xs : List ι) (ks : Kraus ι) (hw : Weights ks) (u v : Vec ι)
    (x : ι) :
    0 ≤ reading (apply xs ks (outer u u)) x ∧ 0 ≤ reading (apply xs ks (outer v v)) x ∧
    normSq (apply xs ks (outer u v) x x) ≤
      reading (apply xs ks (outer u u)) x * reading (apply xs ks (outer v v)) x := by
  induction ks with
  | nil => exact (show (0 : Rat) ≤ 0 ∧ (0 : Rat) ≤ 0 ∧ normSq 0 ≤ (0 : Rat) * 0 by decide +kernel)
  | cons k ks ih =>
    obtain ⟨p, q, g⟩ := ih fun j hj => hw j (List.mem_cons_of_mem _ hj)
    have h0 := hw k (List.mem_cons_self ..)
    simp only [reading, apply] at p q g ⊢
    rw [conj_outer, conj_outer, conj_outer]
    simp only [outer]
    have a := term_nonneg k.1 h0 (act xs k.2 u x)
    have b := term_nonneg k.1 h0 (act xs k.2 v x)
    refine ⟨Rat.add_nonneg a p, Rat.add_nonneg b q, ?_⟩
    exact schwarz_add _ _ _ _ _ _ a b p q (by rw [term]; exact Rat.le_refl) g

/-- Il registro ha stati `u`, `v` nei due rami. Dopo un canale a pesi non
negativi, la diagonale dell'immagine di `|u⟩⟨v|` è un guadagno compatibile
con le due leggi di lettura: `|G(x)|² ≤ P(x) Q(x)`. -/
theorem reading_compatible (xs : List ι) (ks : Kraus ι) (hw : Weights ks) (u v : Vec ι)
    (x : ι) :
    normSq (apply xs ks (outer u v) x x) ≤
      reading (apply xs ks (outer u u)) x * reading (apply xs ks (outer v v)) x :=
  (reading_aux xs ks hw u v x).2.2

theorem reading_nonneg (xs : List ι) (ks : Kraus ι) (hw : Weights ks) (u : Vec ι) (x : ι) :
    0 ≤ reading (apply xs ks (outer u u)) x :=
  (reading_aux xs ks hw u u x).1

theorem tr_outer (xs : List ι) (u v : Vec ι) : tr xs (outer u v) = dot xs v u := by
  unfold tr outer dot
  exact total_congr _ _ _ fun x _ => Gauss.mul_comm _ _

theorem dot_self (xs : List ι) (u : Vec ι) : (dot xs u u).re = norm xs u := by
  unfold dot norm
  rw [re_total]
  exact sum_congr _ _ _ fun x _ => by simp [normSq, Gauss.conj]; grind

/-- Le leggi di lettura dopo un canale completo sommano a `‖u‖²`. -/
theorem reading_total [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (ks : Kraus ι) (hc : Complete xs ks)
    (u : Vec ι) : sum xs (reading (apply xs ks (outer u u))) = norm xs u := by
  have h := congrArg Gauss.re (trace_preserving xs hn ks hc (outer u u))
  rw [tr_outer, dot_self] at h
  rw [← h]
  unfold tr
  rw [re_total]
  rfl

/-- Nessun canale completo e nessuna lettura distinguono i due rami meglio
di quanto permetta il loro prodotto scalare: se un decodificatore sbaglia
con probabilità `e ≤ 1/2` sulle leggi lette dopo il canale, allora
`|⟨v, u⟩|² ≤ 4e(1 − e)`. -/
theorem overlap_ceiling [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (ks : Kraus ι) (hc : Complete xs ks)
    (hw : Weights ks) (u v : Vec ι) (hu : norm xs u = 1) (hv : norm xs v = 1)
    (d : ι → Bool) (e : Rat) (he : 2 * e ≤ 1)
    (herr : wrongMass xs (reading (apply xs ks (outer u u)))
      (reading (apply xs ks (outer v v))) d ≤ 2 * e) :
    normSq (dot xs v u) ≤ 4 * e * (1 - e) := by
  have h := error_ceiling xs _ _ d (fun x => apply xs ks (outer u v) x x)
    (reading_nonneg xs ks hw u) (reading_nonneg xs ks hw v)
    ((reading_total xs hn ks hc u).trans hu) ((reading_total xs hn ks hc v).trans hv)
    (fun x _ => reading_compatible xs ks hw u v x) e he herr
  have t : total xs (fun x => apply xs ks (outer u v) x x) = dot xs v u :=
    (trace_preserving xs hn ks hc (outer u v)).trans (tr_outer xs u v)
  rwa [t] at h

/-! Porte dopo il canale. -/

/-- Coerenza del sistema dopo la porta `U` sul registro, controllata dal
ramo: `tr(C U†)`. -/
def gain (xs : List ι) (U C : Mat ι) : Gauss := tr xs (mul xs C (dag U))

/-- Porta che conserva la norma di ogni vettore. -/
def Isometry (xs : List ι) (U : Mat ι) : Prop := ∀ v : Vec ι, norm xs (act xs U v) = norm xs v

/-- Contributo dell'operatore di Kraus `k` al guadagno. -/
def piece (xs : List ι) (U : Mat ι) (u v : Vec ι) (k : Rat × Mat ι) : Gauss :=
  real k.1 * dot xs (act xs U (act xs k.2 v)) (act xs k.2 u)

/-- Probabilità che scatti l'operatore `k` quando il registro è in `u`. -/
def weight (xs : List ι) (u : Vec ι) (k : Rat × Mat ι) : Rat := k.1 * norm xs (act xs k.2 u)

theorem gain_outer (xs : List ι) (U : Mat ι) (a b : Vec ι) :
    gain xs U (outer a b) = dot xs (act xs U b) a := by
  unfold gain tr mul outer dag dot act
  refine total_congr _ _ _ fun x _ => ?_
  rw [conj_total, ← total_mul_right]
  exact total_congr _ _ _ fun k _ => by gring

theorem gain_lin (xs : List ι) (U : Mat ι) (w : Gauss) (A B : Mat ι) :
    gain xs U (fun r c => w * A r c + B r c) = w * gain xs U A + gain xs U B := by
  unfold gain
  have e : mul xs (fun r c => w * A r c + B r c) (dag U) =
      fun r c => w * mul xs A (dag U) r c + mul xs B (dag U) r c := by
    funext r c
    exact mul_lin _ _ _ _ _ _ _
  rw [e, tr_lin]

/-- Il guadagno dopo il canale è la somma dei contributi di Kraus. -/
theorem gain_pieces (xs : List ι) (U : Mat ι) (ks : Kraus ι) (u v : Vec ι) :
    gain xs U (apply xs ks (outer u v)) = total ks (piece xs U u v) := by
  induction ks with
  | nil =>
    unfold gain tr mul
    exact total_zero _ _ fun x _ => total_zero _ _ fun k _ => Gauss.zero_mul _
  | cons k ks ih =>
    change gain xs U (fun r c => real k.1 * conj xs k.2 (outer u v) r c +
      apply xs ks (outer u v) r c) = piece xs U u v k + total ks (piece xs U u v)
    rw [gain_lin, ih, conj_outer, gain_outer]
    rfl

theorem norm_nonneg (xs : List ι) (v : Vec ι) : 0 ≤ norm xs v :=
  sum_nonneg _ _ fun _ _ => normSq_nonneg _

/-- Cauchy–Schwarz, al quadrato. -/
theorem cauchy (xs : List ι) (a b : Vec ι) :
    normSq (dot xs a b) ≤ norm xs a * norm xs b :=
  compatible_total xs _ _ _ (fun _ _ => normSq_nonneg _) (fun _ _ => normSq_nonneg _)
    fun x _ => by simp only [normSq, Gauss.conj, Gauss.re_mul, Gauss.im_mul]; grind

/-- Ogni contributo è compatibile con le leggi dell'indice di Kraus. -/
theorem piece_compatible (xs : List ι) (U : Mat ι) (hU : Isometry xs U) (u v : Vec ι)
    (k : Rat × Mat ι) (hk : 0 ≤ k.1) :
    normSq (piece xs U u v k) ≤ weight xs u k * weight xs v k := by
  have c := cauchy xs (act xs U (act xs k.2 v)) (act xs k.2 u)
  rw [hU] at c
  have m := Rat.mul_le_mul_of_nonneg_left c (Rat.mul_nonneg hk hk)
  unfold piece weight
  rw [normSq_mul]
  have e : normSq (real k.1) = k.1 * k.1 := by simp [normSq, real]; grind
  rw [e]
  grind

theorem weight_nonneg (xs : List ι) (u : Vec ι) (k : Rat × Mat ι) (hk : 0 ≤ k.1) :
    0 ≤ weight xs u k :=
  Rat.mul_nonneg hk (norm_nonneg xs _)

private theorem weight_trace (xs : List ι) (ks : Kraus ι) (u : Vec ι) :
    (tr xs (apply xs ks (outer u u))).re = sum ks (weight xs u) := by
  induction ks with
  | nil =>
    unfold tr
    simp only [apply]
    rw [total_zeros]
    rfl
  | cons k ks ih =>
    change (tr xs (fun r c => real k.1 * conj xs k.2 (outer u u) r c +
      apply xs ks (outer u u) r c)).re = weight xs u k + sum ks (weight xs u)
    rw [tr_lin, ← ih, conj_outer, tr_outer]
    have d := dot_self xs (act xs k.2 u)
    unfold weight
    rw [← d]
    simp [real]
    grind

/-- Le leggi dell'indice di Kraus sommano a `‖u‖²`: è la completezza. -/
theorem weight_total [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (ks : Kraus ι) (hc : Complete xs ks)
    (u : Vec ι) : sum ks (weight xs u) = norm xs u := by
  rw [← weight_trace, trace_preserving xs hn ks hc, tr_outer, dot_self]

/-- `U†U = 1` dà un'isometria. -/
theorem isometry_of_complete [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (U : Mat ι)
    (h : Complete xs [(1, U)]) : Isometry xs U := by
  intro v
  have t := weight_total xs hn [(1, U)] h v
  simp only [sum, List.foldr, weight] at t
  grind

/-- Dopo un canale completo a pesi non negativi nessuna porta isometrica
recupera più di `‖u‖² ‖v‖²`: per registri normalizzati, `V² ≤ 1`. -/
theorem gain_ceiling [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (ks : Kraus ι) (hc : Complete xs ks)
    (hw : Weights ks) (U : Mat ι) (hU : Isometry xs U) (u v : Vec ι) :
    normSq (gain xs U (apply xs ks (outer u v))) ≤ norm xs u * norm xs v := by
  rw [gain_pieces, ← weight_total xs hn ks hc u, ← weight_total xs hn ks hc v]
  exact compatible_total ks _ _ _ (fun k hk => weight_nonneg xs u k (hw k hk))
    (fun k hk => weight_nonneg xs v k (hw k hk))
    fun k hk => piece_compatible xs U hU u v k (hw k hk)

/-- Se l'ambiente, cioè l'indice dell'operatore di Kraus scattato,
distingue i due rami con errore `e ≤ 1/2`, ogni porta isometrica sul
registro recupera al più `V² ≤ 4e(1 − e)`. -/
theorem environment_ceiling [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (ks : Kraus ι)
    (hc : Complete xs ks) (hw : Weights ks) (U : Mat ι) (hU : Isometry xs U) (u v : Vec ι)
    (hu : norm xs u = 1) (hv : norm xs v = 1) (d : Rat × Mat ι → Bool) (e : Rat)
    (he : 2 * e ≤ 1) (herr : wrongMass ks (weight xs u) (weight xs v) d ≤ 2 * e) :
    normSq (gain xs U (apply xs ks (outer u v))) ≤ 4 * e * (1 - e) := by
  let pos : Rat → Rat := fun w => if 0 ≤ w then w else 0
  have pos0 : ∀ w, 0 ≤ pos w := fun w => by simp only [pos]; split <;> grind
  let P := fun k : Rat × Mat ι => pos k.1 * norm xs (act xs k.2 u)
  let Q := fun k : Rat × Mat ι => pos k.1 * norm xs (act xs k.2 v)
  have eP : ∀ k ∈ ks, P k = weight xs u k := fun k hk => by
    simp only [P, pos, weight, hw k hk, ite_true]
  have eQ : ∀ k ∈ ks, Q k = weight xs v k := fun k hk => by
    simp only [Q, pos, weight, hw k hk, ite_true]
  have nP : sum ks P = 1 := (sum_congr _ _ _ eP).trans ((weight_total xs hn ks hc u).trans hu)
  have nQ : sum ks Q = 1 := (sum_congr _ _ _ eQ).trans ((weight_total xs hn ks hc v).trans hv)
  have hm : wrongMass ks P Q d = wrongMass ks (weight xs u) (weight xs v) d :=
    sum_congr _ _ _ fun k hk => by rw [eP k hk, eQ k hk]
  have h := error_ceiling ks P Q d (piece xs U u v)
    (fun k => Rat.mul_nonneg (pos0 _) (norm_nonneg xs _))
    (fun k => Rat.mul_nonneg (pos0 _) (norm_nonneg xs _)) nP nQ
    (fun k hk => by rw [eP k hk, eQ k hk]; exact piece_compatible xs U hU u v k (hw k hk))
    e he (by rw [hm]; exact herr)
  rwa [← gain_pieces] at h

theorem weights_nil : Weights ([] : Kraus ι) := fun _ h => by cases h

theorem weights_cons (k : Rat × Mat ι) (ks : Kraus ι) (h : 0 ≤ k.1) (hs : Weights ks) :
    Weights (k :: ks) := by
  intro j hj
  rcases List.mem_cons.mp hj with e | e
  · exact e ▸ h
  · exact hs j e

/-- L'immagine dell'identità è `Σ w K K†`. -/
theorem apply_one [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (ks : Kraus ι) (r c : ι) :
    apply xs ks one r c = cogram xs ks r c := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change real k.1 * conj xs k.2 one r c + apply xs ks one r c =
      real k.1 * mul xs k.2 (dag k.2) r c + cogram xs ks r c
    rw [ih]
    have e : conj xs k.2 one r c = mul xs k.2 (dag k.2) r c := by
      unfold conj mul
      refine total_congr _ _ _ fun b hb => ?_
      rw [total_congr xs _ (fun a => one b a * k.2 r a) fun a _ => by
        have : (one a b : Gauss) = one b a := by
          unfold one
          by_cases h : a = b
          · simp [h]
          · have h' : ¬b = a := fun e => h e.symm
            simp [h, h']
        rw [this]
        gring]
      rw [total_one xs hn b hb]
    rw [e]

/-! Un qubit: i canali di `Universe.NoiseChannels` e `Universe.NoiseRecords`. -/

section Qubit

open Universe.NoiseChannels (Op pauliX pauliY pauliZ bitFlip phaseFlip depolarize copy cross
  ket law)
open Universe.NoiseRecords (keep damp)

def bits : List Bool := [false, true]

theorem bits_nodup : bits.Nodup := by decide

theorem bits_total (f : Bool → Gauss) : total bits f = f false + f true := by
  change f false + (f true + 0) = _
  gring

theorem bits_mul (A B : Op) : mul bits A B = NoiseChannels.mul A B := by
  funext r c
  unfold mul NoiseChannels.mul
  rw [bits_total]

theorem bits_conj (K M : Op) : conj bits K M = NoiseChannels.conj K M := by
  unfold conj NoiseChannels.conj
  rw [bits_mul, bits_mul]
  rfl

theorem bits_gain (U C : Op) : gain bits U C = NoiseChannels.gain U C := by
  unfold gain NoiseChannels.gain tr NoiseChannels.tr
  rw [bits_mul, bits_total]
  rfl

theorem bits_tr (M : Op) : tr bits M = NoiseChannels.tr M := bits_total _

/-- Bit flip: `(1 − p) ρ + p XρX`. -/
def flipKraus (p : Rat) : Kraus Bool := [(1 - p, one), (p, pauliX)]

/-- Phase flip: `(1 − p) ρ + p ZρZ`. -/
def phaseKraus (p : Rat) : Kraus Bool := [(1 - p, one), (p, pauliZ)]

/-- Phase flip, altra rappresentazione: `(1 − 2p) ρ + 2p (P₀ρP₀ + P₁ρP₁)`. -/
def phaseSplit (p : Rat) : Kraus Bool := [(1 - 2 * p, one), (2 * p, copy false), (2 * p, copy true)]

def depolKraus (q : Rat) : Kraus Bool :=
  [(1 - 3 * q / 4, one), (q / 4, pauliX), (q / 4, pauliY), (q / 4, pauliZ)]

/-- Smorzamento d'ampiezza: `K ρ K† + (1 − s²) L ρ L†`. -/
def dampKraus (s : Rat) : Kraus Bool := [(1, keep s), (1 - s * s, cross)]

private theorem conj_one (M : Op) (r c : Bool) : NoiseChannels.conj one M r c = M r c := by
  cases r <;> cases c <;>
    simp [NoiseChannels.conj, NoiseChannels.mul, NoiseChannels.dag, one, Gauss.conj] <;> gring

theorem flip_kraus (p : Rat) (M : Op) : apply bits (flipKraus p) M = bitFlip p M := by
  funext r c
  simp only [flipKraus, apply, bits_conj, bitFlip, conj_one]
  gring

theorem phase_kraus (p : Rat) (M : Op) : apply bits (phaseKraus p) M = phaseFlip p M := by
  funext r c
  simp only [phaseKraus, apply, bits_conj, phaseFlip, conj_one]
  gring

theorem depol_kraus (q : Rat) (M : Op) : apply bits (depolKraus q) M = depolarize q M := by
  funext r c
  simp only [depolKraus, apply, bits_conj, depolarize, conj_one]
  gring

theorem damp_kraus (s : Rat) (M : Op) : apply bits (dampKraus s) M = damp s M := by
  funext r c
  simp only [dampKraus, apply, bits_conj, damp]
  simp only [real]
  gring

theorem phase_split (p : Rat) (M : Op) : apply bits (phaseSplit p) M = phaseFlip p M := by
  funext r c
  rw [NoiseChannels.phase_flip_entry]
  simp only [phaseSplit, apply, bits_conj, conj_one]
  cases r <;> cases c <;>
    simp [NoiseChannels.conj, NoiseChannels.mul, NoiseChannels.dag, copy, NoiseChannels.outer,
      ket, real, Gauss.conj] <;> gring

/-- I cinque elenchi conservano la traccia, per ogni valore dei parametri. -/
theorem kraus_complete (p : Rat) :
    Complete bits (flipKraus p) ∧ Complete bits (phaseKraus p) ∧ Complete bits (phaseSplit p) ∧
    Complete bits (depolKraus p) ∧ Complete bits (dampKraus p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro r _ c _ <;>
    simp only [flipKraus, phaseKraus, phaseSplit, depolKraus, dampKraus, gram, bits_mul] <;>
    cases r <;> cases c <;>
    simp [NoiseChannels.mul, dag, one, pauliX, pauliY, pauliZ, NoiseChannels.sgn, copy, cross,
      NoiseChannels.outer, ket, keep, real, Gauss.conj] <;> gring

/-- Pesi non negativi: l'intervallo dei parametri in cui la mappa è un
canale. -/
theorem kraus_weights (p : Rat) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Weights (flipKraus p) ∧ Weights (phaseKraus p) ∧ Weights (depolKraus p) ∧
    (p * p ≤ 1 → Weights (dampKraus p)) ∧ (2 * p ≤ 1 → Weights (phaseSplit p)) := by
  refine ⟨?_, ?_, ?_, fun h => ?_, fun h => ?_⟩
  · exact weights_cons _ _ (by grind) (weights_cons _ _ h0 weights_nil)
  · exact weights_cons _ _ (by grind) (weights_cons _ _ h0 weights_nil)
  · exact weights_cons _ _ (show (0 : Rat) ≤ 1 - 3 * p / 4 by grind)
      (weights_cons _ _ (show (0 : Rat) ≤ p / 4 by grind)
        (weights_cons _ _ (show (0 : Rat) ≤ p / 4 by grind)
          (weights_cons _ _ (show (0 : Rat) ≤ p / 4 by grind) weights_nil)))
  · exact weights_cons _ _ (show (0 : Rat) ≤ 1 by decide +kernel)
      (weights_cons _ _ (show (0 : Rat) ≤ 1 - p * p by grind) weights_nil)
  · exact weights_cons _ _ (show (0 : Rat) ≤ 1 - 2 * p by grind)
      (weights_cons _ _ (show (0 : Rat) ≤ 2 * p by grind)
        (weights_cons _ _ (show (0 : Rat) ≤ 2 * p by grind) weights_nil))

/-- I canali di Pauli sono unitali; lo smorzamento no, per `s² ≠ 1`. -/
theorem kraus_unital (p : Rat) :
    Unital bits (flipKraus p) ∧ Unital bits (phaseKraus p) ∧ Unital bits (depolKraus p) ∧
    (p * p ≠ 1 → ¬Unital bits (dampKraus p)) := by
  refine ⟨?_, ?_, ?_, fun hs h => ?_⟩
  · intro r _ c _
    simp only [flipKraus, cogram, bits_mul]
    cases r <;> cases c <;>
      simp [NoiseChannels.mul, dag, one, pauliX, real, Gauss.conj] <;> gring
  · intro r _ c _
    simp only [phaseKraus, cogram, bits_mul]
    cases r <;> cases c <;>
      simp [NoiseChannels.mul, dag, one, pauliZ, NoiseChannels.sgn, real, Gauss.conj] <;> gring
  · intro r _ c _
    simp only [depolKraus, cogram, bits_mul]
    cases r <;> cases c <;>
      simp [NoiseChannels.mul, dag, one, pauliX, pauliY, pauliZ, NoiseChannels.sgn, real,
        Gauss.conj] <;> gring
  · have e := congrArg Gauss.re (h true (by decide) true (by decide))
    simp [dampKraus, cogram, bits_mul, NoiseChannels.mul, dag, one, cross, NoiseChannels.outer,
      ket, keep, real, Gauss.conj] at e
    exact hs (by grind)

/-! Il massimo su tutte le porte, sulla copia. -/

theorem pauli_x_isometry : Isometry bits pauliX := by
  intro v
  simp [norm, act, bits, sum, total, pauliX, normSq]
  grind

private theorem ket_norm (b : Bool) : norm bits (ket b) = 1 := by
  cases b <;> decide +kernel

/-- Senza rumore nessuna porta isometrica supera 1 sulla copia. -/
theorem copy_gain_bound (U : Op) (hU : Isometry bits U) :
    normSq (NoiseChannels.gain U cross) ≤ 1 := by
  rw [← bits_gain]
  change normSq (gain bits U (outer (ket false) (ket true))) ≤ 1
  rw [gain_outer]
  have c := cauchy bits (act bits U (ket true)) (ket false)
  rw [hU, ket_norm, ket_norm] at c
  exact Rat.le_trans c (by decide +kernel)

private theorem scaled (c : Rat) (g : Gauss) (h : normSq g ≤ 1) :
    normSq (real c * g) ≤ c * c := by
  rw [normSq_mul]
  have e : normSq (real c) = c * c := by simp [normSq, real]; grind
  have := Rat.mul_le_mul_of_nonneg_left h (sq_nonneg c)
  rw [e]
  grind

/-- Sulla copia, dopo phase flip, depolarizzante e smorzamento, nessuna
porta isometrica supera `(1 − 2p)²`, `(1 − q)²`, `s²`. Vale per ogni valore
dei parametri. -/
theorem copy_best_gain (p q s : Rat) (U : Op) (hU : Isometry bits U) :
    normSq (NoiseChannels.gain U (phaseFlip p cross)) ≤ (1 - 2 * p) * (1 - 2 * p) ∧
    normSq (NoiseChannels.gain U (depolarize q cross)) ≤ (1 - q) * (1 - q) ∧
    normSq (NoiseChannels.gain U (damp s cross)) ≤ s * s := by
  have b := copy_gain_bound U hU
  have sh := NoiseChannels.cross_shape
  refine ⟨?_, ?_, ?_⟩
  · rw [NoiseChannels.phase_flip_gain p U cross sh.1 sh.2.1]; exact scaled _ _ b
  · rw [NoiseChannels.depolarize_gain q U cross sh.2.2]; exact scaled _ _ b
  · rw [NoiseRecords.damp_gain s U cross sh.1 sh.2.1]; exact scaled _ _ b

/-- Dopo il bit flip, come dopo ogni canale completo, il tetto è 1: è il
teorema generale `gain_ceiling` applicato a `flipKraus`. -/
theorem flip_best_gain (p : Rat) (h0 : 0 ≤ p) (h1 : p ≤ 1) (U : Op) (hU : Isometry bits U) :
    normSq (NoiseChannels.gain U (bitFlip p cross)) ≤ 1 := by
  have h := gain_ceiling bits bits_nodup (flipKraus p) (kraus_complete p).1
    (kraus_weights p h0 h1).1 U hU (ket false) (ket true)
  rw [flip_kraus, bits_gain, ket_norm, ket_norm] at h
  exact Rat.le_trans h (by decide +kernel)

/-- I quattro tetti sono raggiunti dalla porta X, che è isometrica. -/
theorem copy_gain_attained (p q s : Rat) :
    normSq (NoiseChannels.gain pauliX (bitFlip p cross)) = 1 ∧
    normSq (NoiseChannels.gain pauliX (phaseFlip p cross)) = (1 - 2 * p) * (1 - 2 * p) ∧
    normSq (NoiseChannels.gain pauliX (depolarize q cross)) = (1 - q) * (1 - q) ∧
    normSq (NoiseChannels.gain pauliX (damp s cross)) = s * s := by
  rw [(NoiseChannels.copy_recovery p).1, (NoiseChannels.copy_recovery p).2.1,
    (NoiseChannels.copy_recovery q).2.2, NoiseRecords.damp_recovery]
  simp [normSq, real]
  grind

/-! I tetti di lettura della copia sono casi del teorema di Kraus. -/

/-- L'ipotesi di `Universe.NoiseChannels.bit_flip_ceiling` vale per la
diagonale del blocco fuori diagonale dopo il canale. -/
theorem flip_reading_compatible (p : Rat) (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : Bool) :
    normSq (bitFlip p cross x x) ≤
      law (bitFlip p (copy false)) x * law (bitFlip p (copy true)) x := by
  have h := reading_compatible bits (flipKraus p) (kraus_weights p h0 h1).1 (ket false)
    (ket true) x
  rw [flip_kraus, flip_kraus, flip_kraus] at h
  exact h

/-- Lo stesso per `Universe.NoiseRecords.damp_ceiling`. -/
theorem damp_reading_compatible (s : Rat) (hs : s * s ≤ 1) (x : Bool) :
    normSq (damp s cross x x) ≤ law (damp s (copy false)) x * law (damp s (copy true)) x := by
  have h := reading_compatible bits (dampKraus s)
    (weights_cons _ _ (show (0 : Rat) ≤ 1 by decide +kernel)
      (weights_cons _ _ (show (0 : Rat) ≤ 1 - s * s by grind) weights_nil)) (ket false)
    (ket true) x
  rw [damp_kraus, damp_kraus, damp_kraus] at h
  exact h

/-- Registro non accessibile: la coerenza che resta al sistema, la traccia
del blocco, sta sotto i due tetti di lettura. I tetti sono maggioranti:
la traccia è zero (`Universe.NoiseChannels.bit_flip_silent`). -/
theorem reading_ceilings (p s : Rat) (h0 : 0 ≤ p) (h1 : 2 * p ≤ 1) (hs : s * s ≤ 1) :
    normSq (NoiseChannels.tr (bitFlip p cross)) ≤ 4 * p * (1 - p) ∧
    normSq (NoiseChannels.tr (damp s cross)) ≤ 1 - s * s := by
  have a := NoiseChannels.bit_flip_ceiling p h0 h1 (fun x => bitFlip p cross x x)
    (flip_reading_compatible p h0 (by grind))
  have b := NoiseRecords.damp_ceiling s (fun x => damp s cross x x)
    (damp_reading_compatible s hs)
  change normSq (total bits _) ≤ _ at a b
  rw [bits_total] at a b
  exact ⟨a, b⟩

/-- I tetti di lettura non limitano le porte, e viceversa. A `p = 1/5` la
porta X recupera 1 dopo il bit flip, sopra `4p(1 − p) = 16/25`. A
`s = 3/5` nessuna porta supera `9/25` dopo lo smorzamento, sotto
`1 − s² = 16/25`. -/
theorem reading_ceiling_not_gate :
    4 * (1/5 : Rat) * (1 - 1/5) < normSq (NoiseChannels.gain pauliX (bitFlip (1/5) cross)) ∧
    ∀ U : Op, Isometry bits U →
      normSq (NoiseChannels.gain U (damp (3/5) cross)) < 1 - (3/5 : Rat) * (3/5) := by
  refine ⟨?_, fun U hU => ?_⟩
  · rw [(NoiseChannels.copy_recovery _).1]; decide +kernel
  · have h := (copy_best_gain 0 0 (3/5) U hU).2.2
    have k : (3/5 : Rat) * (3/5) < 1 - (3/5 : Rat) * (3/5) := by decide +kernel
    grind

/-! Miscele di leggi classiche. -/

/-- `|y⟩⟨x|`. -/
def unitMat (y x : Bool) : Op := outer (ket y) (ket x)

/-- La legge classica `T y x`, probabilità di leggere `y` dato `x`, come
canale: misura il registro e riscrive l'esito. -/
def classical (T : Bool → Bool → Rat) : Kraus Bool :=
  [(T false false, unitMat false false), (T true false, unitMat true false),
    (T false true, unitMat false true), (T true true, unitMat true true)]

theorem classical_complete (T : Bool → Bool → Rat) (h : ∀ x, T false x + T true x = 1) :
    Complete bits (classical T) := by
  have a := h false
  have b := h true
  intro r _ c _
  simp only [classical, gram, bits_mul]
  cases r <;> cases c <;>
    simp [NoiseChannels.mul, dag, one, unitMat, outer, ket, real, Gauss.conj] <;> gring

/-- Una miscela di leggi classiche agisce sulla sola diagonale e cancella
tutto il resto. -/
theorem classical_entry (T : Bool → Bool → Rat) (M : Op) (r c : Bool) :
    apply bits (classical T) M r c =
      if r = c then real (T r false) * M false false + real (T r true) * M true true
      else 0 := by
  simp only [classical, apply, bits_conj]
  cases r <;> cases c <;>
    simp [NoiseChannels.conj, NoiseChannels.mul, NoiseChannels.dag, unitMat, outer, ket, real,
      Gauss.conj] <;> gring

/-- Dopo una miscela di leggi classiche nessuna porta, isometrica o no,
recupera coerenza da un blocco senza diagonale. -/
theorem classical_gain (T : Bool → Bool → Rat) (U C : Op) (h0 : C false false = 0)
    (h1 : C true true = 0) : NoiseChannels.gain U (apply bits (classical T) C) = 0 := by
  simp only [NoiseChannels.gain, NoiseChannels.tr, NoiseChannels.mul, classical_entry, h0, h1]
  simp
  gring

/-- La legge del bit flip: resta con `1 − p`, scambia con `p`. -/
def flipTable (p : Rat) (y x : Bool) : Rat := if y = x then 1 - p else p

/-- Che cosa distingue un canale fisico da una miscela di leggi classiche:
il bit flip e la miscela `flipTable` hanno la stessa lettura su ogni
operatore, ma dopo il bit flip la porta X recupera 1, dopo la miscela
nessuna porta recupera nulla. -/
theorem classical_same_reading (p : Rat) :
    (∀ (M : Op) (b : Bool), law (apply bits (classical (flipTable p)) M) b = law (bitFlip p M) b) ∧
    NoiseChannels.gain pauliX (bitFlip p cross) = 1 ∧
    ∀ U : Op, NoiseChannels.gain U (apply bits (classical (flipTable p)) cross) = 0 := by
  refine ⟨fun M b => ?_, (NoiseChannels.copy_recovery p).1, fun U =>
    classical_gain _ U cross NoiseChannels.cross_shape.1 NoiseChannels.cross_shape.2.1⟩
  simp only [law, classical_entry, NoiseChannels.bit_flip_entry, ite_true]
  cases b <;> simp [flipTable, real] <;> grind

/-- Rotazione razionale: unitaria, non diagonale. -/
def rotation : Op := fun r c => if r = c then (if r then real (-3/5) else real (3/5)) else real (4/5)

/-- `|+⟩⟨+|`. -/
def plus : Op := fun _ _ => real (1/2)

/-- Lo stato massimamente misto. -/
def mixed : Op := fun r c => if r = c then real (1/2) else 0

/-- Un canale fisico non agisce sulla sola legge di lettura: `plus` e
`mixed` hanno la stessa legge, ma dopo la rotazione si leggono `49/50` e
`1/2`. Nessuna miscela di leggi classiche lo riproduce. -/
theorem rotation_reads_coherence :
    Complete bits [(1, rotation)] ∧ (∀ b, law plus b = law mixed b) ∧
    law (apply bits [(1, rotation)] plus) false = 49/50 ∧
    law (apply bits [(1, rotation)] mixed) false = 1/2 := by
  refine ⟨fun r _ c _ => ?_, fun b => ?_, by decide +kernel, by decide +kernel⟩
  · cases r <;> cases c <;> decide +kernel
  · cases b <;> decide +kernel

/-- Il tetto dell'indice di Kraus dipende dalla rappresentazione. I due
elenchi danno lo stesso canale. Con `phaseKraus` l'indice ha la stessa
legge nei due rami e non distingue nulla: il tetto è 1. Con `phaseSplit`
le leggi si sovrappongono solo sul primo operatore: il tetto è
`(1 − 2p)²`, quello vero. -/
theorem phase_representations (p : Rat) :
    (∀ M : Op, apply bits (phaseKraus p) M = apply bits (phaseSplit p) M) ∧
    (phaseKraus p).map (weight bits (ket false)) = [1 - p, p] ∧
    (phaseKraus p).map (weight bits (ket true)) = [1 - p, p] ∧
    (phaseSplit p).map (weight bits (ket false)) = [1 - 2 * p, 2 * p, 0] ∧
    (phaseSplit p).map (weight bits (ket true)) = [1 - 2 * p, 0, 2 * p] := by
  refine ⟨fun M => by rw [phase_kraus, phase_split], ?_, ?_, ?_, ?_⟩ <;>
    simp [phaseKraus, phaseSplit, weight, norm, act, bits, sum, total, one, pauliZ,
      NoiseChannels.sgn, copy, NoiseChannels.outer, ket, normSq, Gauss.conj] <;> grind

end Qubit

/-! Due registri: rumore correlato. -/

section Records

open Universe.NoiseChannels (pauliX bitFlip copy cross ket flipLaw flipCoin)
open Universe.NoiseRecords (Reg diag copies crosses sites gainN power tensor unit damp dampLaw
  dampCoin)
open Universe.FiniteIdentifiability (run)

/-- Le quattro parole di due registri. -/
def two : List (List Bool) := words [false, true] 2

theorem two_nodup : two.Nodup := by decide

private theorem two_total (f : List Bool → Gauss) :
    total two f = f [false, false] + f [false, true] + f [true, false] + f [true, true] := by
  change f [false, false] + (f [false, true] + (f [true, false] + (f [true, true] + 0))) = _
  gring

private theorem two_cases {w : List Bool} (h : w ∈ two) :
    w = [false, false] ∨ w = [false, true] ∨ w = [true, false] ∨ w = [true, true] := by
  simpa [two, words] using h

/-- Flip congiunto: con probabilità `p` tutti i registri sono scambiati
insieme. Vale per ogni numero di registri. -/
def jointFlip (p : Rat) (M : Reg) : Reg :=
  fun r c => real (1 - p) * M r c + real p * M (r.map not) (c.map not)

/-- `X ⊗ X`, come matrice su parole. -/
def flipAll : Mat (List Bool) := fun r c => if c = r.map not then 1 else 0

def jointKraus (p : Rat) : Kraus (List Bool) := [(1 - p, one), (p, flipAll)]

theorem joint_kraus_complete (p : Rat) : Complete two (jointKraus p) := by
  intro r hr c hc
  simp only [jointKraus, gram, mul, two_total]
  rcases two_cases hr with rfl | rfl | rfl | rfl <;>
    rcases two_cases hc with rfl | rfl | rfl | rfl <;>
    simp [dag, one, flipAll, real, Gauss.conj] <;> gring

theorem joint_kraus_unital (p : Rat) : Unital two (jointKraus p) := by
  intro r hr c hc
  simp only [jointKraus, cogram, mul, two_total]
  rcases two_cases hr with rfl | rfl | rfl | rfl <;>
    rcases two_cases hc with rfl | rfl | rfl | rfl <;>
    simp [dag, one, flipAll, real, Gauss.conj] <;> gring

/-- Sui due registri il flip congiunto è il canale di Kraus `jointKraus`. -/
theorem joint_kraus (p : Rat) (M : Reg) (r c : List Bool) (hr : r ∈ two) (hc : c ∈ two) :
    apply two (jointKraus p) M r c = jointFlip p M r c := by
  simp only [jointKraus, apply, conj, mul, two_total, jointFlip]
  rcases two_cases hr with rfl | rfl | rfl | rfl <;>
    rcases two_cases hc with rfl | rfl | rfl | rfl <;>
    simp [dag, one, flipAll, real, Gauss.conj] <;> gring

/-- Il flip congiunto è il mescolamento simmetrico della legge congiunta
con la sua immagine speculare, per ogni operatore e ogni numero di
registri. I flip indipendenti non lo sono
(`Universe.NoiseChannels.independent_not_mixing`). -/
theorem correlated_reading (p : Rat) (M : Reg) (w : List Bool) :
    diag (jointFlip p M) w = mix p (diag M w) (diag M (w.map not)) := by
  simp [diag, jointFlip, mix, real]
  grind

/-- Leggi di due copie dopo il flip congiunto: solo le parole concordi. -/
theorem correlated_copies (p : Rat) (b : Bool) :
    diag (jointFlip p (copies b 2)) [b, b] = 1 - p ∧
    diag (jointFlip p (copies b 2)) [!b, !b] = p ∧
    diag (jointFlip p (copies b 2)) [b, !b] = 0 ∧
    diag (jointFlip p (copies b 2)) [!b, b] = 0 := by
  cases b <;>
    simp [diag, jointFlip, copies, power, tensor, unit, copy, NoiseChannels.outer, ket, real,
      Gauss.conj] <;> grind

/-- Che cosa cambia rispetto ai flip indipendenti. Dopo il flip congiunto
i due registri non sono mai in disaccordo, per ogni `p`. Dopo due flip
indipendenti lo sono con probabilità `2p(1 − p)`. -/
theorem correlated_parity (p : Rat) (b : Bool) :
    diag (jointFlip p (copies b 2)) [false, true] +
      diag (jointFlip p (copies b 2)) [true, false] = 0 ∧
    diag (sites (bitFlip p) 2 (copies b 2)) [false, true] +
      diag (sites (bitFlip p) 2 (copies b 2)) [true, false] = 2 * (p * (1 - p)) := by
  constructor
  · have h := correlated_copies p b
    cases b <;> simp only [Bool.not_false, Bool.not_true] at h <;>
      rw [h.2.2.1, h.2.2.2] <;> decide +kernel
  · rw [NoiseRecords.independent_flips, NoiseRecords.independent_flips]
    cases b <;> simp [flipLaw, run, flipCoin] <;> grind

/-- Due registri con flip congiunto, non accessibili: `V² ≤ 4p(1 − p)`,
lo stesso tetto di un registro solo. Il secondo registro non aggiunge
informazione. -/
theorem correlated_ceiling (p : Rat) (G : List Bool → Gauss)
    (hg : ∀ w ∈ two, normSq (G w) ≤
      diag (jointFlip p (copies false 2)) w * diag (jointFlip p (copies true 2)) w) :
    normSq (total two G) ≤ 4 * p * (1 - p) := by
  have f := correlated_copies p false
  have t := correlated_copies p true
  have a := hg [false, false] (by decide)
  have b := hg [false, true] (by decide)
  have c := hg [true, false] (by decide)
  have d := hg [true, true] (by decide)
  simp only [Bool.not_false, Bool.not_true] at f t
  rw [f.1, t.2.1] at a
  rw [f.2.2.1, Rat.zero_mul] at b
  rw [f.2.2.2, Rat.zero_mul] at c
  rw [f.2.1, t.1] at d
  have zb : G [false, true] = 0 := normSq_eq_zero (by
    have := normSq_nonneg (G [false, true]); grind)
  have zc : G [true, false] = 0 := normSq_eq_zero (by
    have := normSq_nonneg (G [true, false]); grind)
  rw [two_total, zb, zc]
  have par := Universe.LocalRecovery.parallelogram (G [false, false]) (G [true, true])
  have pos := normSq_nonneg (G [false, false] - G [true, true])
  have e : G [false, false] + 0 + 0 + G [true, true] = G [false, false] + G [true, true] := by
    gring
  rw [e]
  grind

/-- Il tetto è raggiunto a `p = 1/5` da un guadagno compatibile, `16/25`,
sopra il tetto prodotto `(4p(1 − p))² = 256/625` dei flip indipendenti
(`Universe.NoiseRecords.flipped_ceiling`): con rumore correlato il tetto
prodotto è falso. -/
theorem correlated_sharp :
    let G : List Bool → Gauss := fun w => if w = [false, true] ∨ w = [true, false] then 0
      else ⟨2/5, 0⟩
    (∀ w ∈ two, normSq (G w) ≤
      diag (jointFlip (1/5) (copies false 2)) w * diag (jointFlip (1/5) (copies true 2)) w) ∧
    normSq (total two G) = 16/25 ∧
    (4 * ((1/5 : Rat) * (1 - 1/5))) ^ 2 < 16/25 := by
  decide +kernel

/-- La porta `X ⊗ X` commuta con il flip congiunto e recupera tutto, come
con i flip indipendenti (`Universe.NoiseRecords.flipped_recovery`). -/
theorem correlated_recovery (p : Rat) :
    gainN 2 (power pauliX 2) (jointFlip p (crosses 2)) = 1 := by
  change total two (fun r => total two fun c => _) = 1
  simp only [two_total]
  simp [jointFlip, crosses, power, tensor, unit, pauliX, cross, NoiseChannels.outer, ket, real,
    Gauss.conj]
  gring

/-! Il caso non unitale: smorzamento congiunto. -/

/-- `diag(1, 1, 1, s)`: nessun decadimento. -/
def keepBoth (s : Rat) : Mat (List Bool) :=
  fun r c => if r = c then (if r = [true, true] then real s else 1) else 0

/-- `|00⟩⟨11|`: i due registri decadono insieme. -/
def dropBoth : Mat (List Bool) :=
  fun r c => if r = [false, false] ∧ c = [true, true] then 1 else 0

/-- Smorzamento congiunto: `K ρ K† + (1 − s²) L ρ L†`. -/
def jointDampKraus (s : Rat) : Kraus (List Bool) := [(1, keepBoth s), (1 - s * s, dropBoth)]

def jointDamp (s : Rat) (M : Reg) : Reg := apply two (jointDampKraus s) M

theorem joint_damp_complete (s : Rat) : Complete two (jointDampKraus s) := by
  intro r hr c hc
  simp only [jointDampKraus, gram, mul, two_total]
  rcases two_cases hr with rfl | rfl | rfl | rfl <;>
    rcases two_cases hc with rfl | rfl | rfl | rfl <;>
    simp [dag, one, keepBoth, dropBoth, real, Gauss.conj] <;> gring

/-- Non è unitale: l'identità va in un operatore con `s²` su `|11⟩`. -/
theorem joint_damp_not_unital (s : Rat) (hs : s * s ≠ 1) : ¬Unital two (jointDampKraus s) := by
  intro h
  have e := congrArg Gauss.re (h [true, true] (by decide) [true, true] (by decide))
  simp [jointDampKraus, cogram, mul, two_total, dag, one, keepBoth, dropBoth, real,
    Gauss.conj] at e
  exact hs (by grind)

/-- Leggi di due copie dopo lo smorzamento congiunto. -/
theorem joint_damp_copies (s : Rat) :
    (∀ w ∈ two, diag (jointDamp s (copies false 2)) w = if w = [false, false] then 1 else 0) ∧
    (∀ w ∈ two, diag (jointDamp s (copies true 2)) w =
      if w = [false, false] then 1 - s * s else if w = [true, true] then s * s else 0) := by
  constructor <;> intro w hw <;>
    simp only [diag, jointDamp, jointDampKraus, apply, conj, mul, two_total] <;>
    rcases two_cases hw with rfl | rfl | rfl | rfl <;>
    simp [dag, keepBoth, dropBoth, copies, power, tensor, unit, copy, NoiseChannels.outer, ket,
      real, Gauss.conj] <;> grind

/-- Anche lo smorzamento congiunto lascia la parità: i registri non sono
mai in disaccordo. Con due smorzamenti indipendenti, nel ramo 1, lo sono
con probabilità `2s²(1 − s²)`. -/
theorem joint_damp_parity (s : Rat) (b : Bool) :
    diag (jointDamp s (copies b 2)) [false, true] +
      diag (jointDamp s (copies b 2)) [true, false] = 0 ∧
    diag (sites (damp s) 2 (copies true 2)) [false, true] +
      diag (sites (damp s) 2 (copies true 2)) [true, false] = 2 * (s * s * (1 - s * s)) := by
  constructor
  · have h := joint_damp_copies s
    cases b
    · rw [h.1 _ (by decide), h.1 _ (by decide)]; decide +kernel
    · rw [h.2 _ (by decide), h.2 _ (by decide)]; simp; decide +kernel
  · rw [NoiseRecords.independent_damping, NoiseRecords.independent_damping]
    simp [dampLaw, run, dampCoin]
    grind

/-- Due registri con smorzamento congiunto, non accessibili: `V² ≤ 1 − s²`,
contro `(1 − s²)²` dei due smorzamenti indipendenti
(`Universe.NoiseRecords.damped_ceiling`). -/
theorem joint_damp_ceiling (s : Rat) (G : List Bool → Gauss)
    (hg : ∀ w ∈ two, normSq (G w) ≤
      diag (jointDamp s (copies false 2)) w * diag (jointDamp s (copies true 2)) w) :
    normSq (total two G) ≤ 1 - s * s := by
  have h := joint_damp_copies s
  have a := hg [false, false] (by decide)
  have b := hg [false, true] (by decide)
  have c := hg [true, false] (by decide)
  have d := hg [true, true] (by decide)
  rw [h.1 _ (by decide), h.2 _ (by decide)] at a b c d
  have z (g : Gauss) (k : normSq g ≤ 0) : g = 0 := normSq_eq_zero (by
    have := normSq_nonneg g; grind)
  have zb := z _ (by simpa using b)
  have zc := z _ (by simpa using c)
  have zd := z _ (by simpa using d)
  rw [two_total, zb, zc, zd]
  have e : G [false, false] + 0 + 0 + 0 = G [false, false] := by gring
  rw [e]
  simpa using a

/-- A `s = 3/5` il tetto congiunto è `16/25`, quello prodotto `256/625`. -/
theorem joint_damp_point :
    1 - (3/5 : Rat) * (3/5) = 16/25 ∧ (1 - (3/5 : Rat) * (3/5)) ^ 2 = 256/625 := by
  decide +kernel

/-! Il massimo su tutte le porte, su `n` registri. -/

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

private theorem total_split (n : Nat) (f : List Bool → Gauss) :
    total (words [false, true] (n + 1)) f =
      total (words [false, true] n) (fun w => f (false :: w)) +
        total (words [false, true] n) (fun w => f (true :: w)) := by
  change total ((words [false, true] n).map (false :: ·) ++
    ((words [false, true] n).map (true :: ·) ++ [])) f = _
  rw [total_append, total_append, total_map, total_map]
  change _ + (_ + 0) = _
  rw [Gauss.add_zero]

private theorem sum_split (n : Nat) (f : List Bool → Rat) :
    sum (words [false, true] (n + 1)) f =
      sum (words [false, true] n) (fun w => f (false :: w)) +
        sum (words [false, true] n) (fun w => f (true :: w)) := by
  change sum ((words [false, true] n).map (false :: ·) ++
    ((words [false, true] n).map (true :: ·) ++ [])) f = _
  rw [Universe.ReaderIndependence.sum_append, Universe.ReaderIndependence.sum_append,
    Universe.ReaderIndependence.sum_map, Universe.ReaderIndependence.sum_map]
  change _ + (_ + 0) = _
  grind

/-- Vettore di base: la parola con tutti i registri uguali a `b`. -/
def point (n : Nat) (b : Bool) : Vec (List Bool) :=
  fun w => if w = List.replicate n b then 1 else 0

private theorem sum_zero {α : Type} (s : List α) : sum s (fun _ => (0 : Rat)) = 0 := by
  induction s with
  | nil => rfl
  | cons i s ih => change (0 : Rat) + sum s _ = 0; rw [ih]; decide +kernel

theorem point_norm (n : Nat) (b : Bool) : norm (words [false, true] n) (point n b) = 1 := by
  unfold norm
  induction n with
  | zero => cases b <;> decide +kernel
  | succ n ih =>
    rw [sum_split]
    have same : (fun w => normSq (point (n + 1) b (b :: w))) =
        fun w => normSq (point n b w) := by
      funext w
      simp [point, List.replicate_succ]
    have other : (fun w => normSq (point (n + 1) b ((!b) :: w))) = fun _ => (0 : Rat) := by
      funext w
      cases b <;> simp [point, List.replicate_succ] <;> decide +kernel
    cases b
    · simp only [Bool.not_false] at other
      rw [same, other, ih, sum_zero]; decide +kernel
    · simp only [Bool.not_true] at other
      rw [same, other, ih, sum_zero]; decide +kernel

/-- Il blocco fuori diagonale di `n` copie è `|0…0⟩⟨1…1|`. -/
theorem crosses_outer (n : Nat) : crosses n = outer (point n false) (point n true) := by
  unfold crosses
  induction n with
  | zero =>
    funext r c
    cases r <;> cases c <;> simp [power, unit, outer, point, Gauss.conj] <;> gring
  | succ n ih =>
    funext r c
    cases r with
    | nil => simp [power, tensor, outer, point, List.replicate_succ]; gring
    | cons a rs =>
      cases c with
      | nil => simp [power, tensor, outer, point, List.replicate_succ, Gauss.conj]; gring
      | cons b cs =>
        change cross a b * power cross n rs cs = _
        rw [ih]
        cases a <;> cases b <;>
          simp [cross, NoiseChannels.outer, outer, ket, point, List.replicate_succ,
            Gauss.conj] <;> gring

theorem gain_words (n : Nat) (U C : Reg) : gainN n U C = gain (words [false, true] n) U C :=
  rfl

/-- Senza rumore nessuna porta isometrica su `n` registri, prodotto o no,
supera 1. -/
theorem records_gain_bound (n : Nat) (U : Reg) (hU : Isometry (words [false, true] n) U) :
    normSq (gainN n U (crosses n)) ≤ 1 := by
  rw [gain_words, crosses_outer, gain_outer]
  have c := cauchy (words [false, true] n) (act (words [false, true] n) U (point n true))
    (point n false)
  rw [hU, point_norm, point_norm] at c
  exact Rat.le_trans c (by decide +kernel)

private theorem power_scaled (c : Rat) (A : NoiseChannels.Op) (n : Nat) :
    power (fun r c' => real c * A r c') n = fun r c' => real (c ^ n) * power A n r c' := by
  induction n with
  | zero =>
    funext r c'
    rw [Rat.pow_zero]
    simp only [power, real]
    gring
  | succ n ih =>
    funext r c'
    cases r with
    | nil => exact (Gauss.mul_zero _).symm
    | cons a rs =>
      cases c' with
      | nil => exact (Gauss.mul_zero _).symm
      | cons b cs =>
        change real c * A a b * power (fun r c' => real c * A r c') n rs cs =
          real (c ^ (n + 1)) * (A a b * power A n rs cs)
        rw [ih, Rat.pow_succ]
        simp only [real]
        gring

private theorem gain_scaled (n : Nat) (U C : Reg) (k : Gauss) :
    gainN n U (fun r c => k * C r c) = k * gainN n U C := by
  unfold gainN
  rw [← total_mul]
  refine total_congr _ _ _ fun r _ => ?_
  rw [← total_mul]
  exact total_congr _ _ _ fun c _ => Gauss.mul_assoc _ _ _

private theorem scaled_records (n : Nat) (U : Reg) (hU : Isometry (words [false, true] n) U)
    (E : NoiseChannels.Op → NoiseChannels.Op) (hE : NoiseRecords.Homog E) (c : Rat)
    (h : E cross = fun r c' => real c * cross r c') :
    normSq (gainN n U (sites E n (crosses n))) ≤ c ^ n * c ^ n := by
  unfold crosses
  rw [NoiseRecords.sites_power hE, h, power_scaled, gain_scaled]
  exact scaled _ _ (records_gain_bound n U hU)

/-- Su `n` registri copia, dopo phase flip, depolarizzante o smorzamento
indipendenti, nessuna porta isometrica, prodotto o no, supera
`(1 − 2p)²ⁿ`, `(1 − q)²ⁿ`, `s²ⁿ`: i valori della porta `X ⊗ … ⊗ X`
(`Universe.NoiseRecords.dephased_recovery`,
`Universe.NoiseRecords.depolarized_recovery`,
`Universe.NoiseRecords.damped_recovery`). -/
theorem records_best_gain (p q s : Rat) (n : Nat) (U : Reg)
    (hU : Isometry (words [false, true] n) U) :
    normSq (gainN n U (sites (NoiseChannels.phaseFlip p) n (crosses n))) ≤
      (1 - 2 * p) ^ n * (1 - 2 * p) ^ n ∧
    normSq (gainN n U (sites (NoiseChannels.depolarize q) n (crosses n))) ≤
      (1 - q) ^ n * (1 - q) ^ n ∧
    normSq (gainN n U (sites (damp s) n (crosses n))) ≤ s ^ n * s ^ n := by
  refine ⟨scaled_records n U hU _ (NoiseRecords.phase_flip_homog p) _ ?_,
    scaled_records n U hU _ (NoiseRecords.depolarize_homog q) _ ?_,
    scaled_records n U hU _ (NoiseRecords.damp_homog s) _ ?_⟩
  · funext r c
    rw [NoiseChannels.phase_flip_entry]
    cases r <;> cases c <;> simp [cross, NoiseChannels.outer, ket, real, Gauss.conj] <;> gring
  · funext r c
    rw [NoiseChannels.depolarize_entry]
    cases r <;> cases c <;>
      simp [cross, NoiseChannels.outer, ket, real, NoiseChannels.tr, Gauss.conj] <;> gring
  · have e := NoiseRecords.damp_entry s cross
    funext r c
    cases r <;> cases c <;> simp only [e.1, e.2.1, e.2.2.1, e.2.2.2] <;>
      simp [cross, NoiseChannels.outer, ket, real, Gauss.conj] <;> gring

private theorem act_flip (n : Nat) (P : Reg) (v : Vec (List Bool)) (a : Bool)
    (rs : List Bool) :
    act (words [false, true] (n + 1)) (tensor pauliX P) v (a :: rs) =
      act (words [false, true] n) P (fun cs => v ((!a) :: cs)) rs := by
  unfold act
  rw [total_split]
  cases a
  · rw [total_zero _ (fun w => tensor pauliX P (false :: rs) (false :: w) * v (false :: w))
      fun w _ => by simp [tensor, pauliX] <;> gring, Gauss.zero_add]
    exact total_congr _ _ _ fun w _ => by simp [tensor, pauliX] <;> gring
  · rw [total_zero _ (fun w => tensor pauliX P (true :: rs) (true :: w) * v (true :: w))
      fun w _ => by simp [tensor, pauliX] <;> gring, Gauss.add_zero]
    exact total_congr _ _ _ fun w _ => by simp [tensor, pauliX] <;> gring

/-- La porta `X ⊗ … ⊗ X` è isometrica: i tetti di `records_best_gain` sono
raggiunti. -/
theorem flip_gate_isometry (n : Nat) : Isometry (words [false, true] n) (power pauliX n) := by
  induction n with
  | zero =>
    intro v
    have e : (1 * v [] + 0 : Gauss) = v [] := by gring
    simp [norm, act, words, sum, total, power, unit, e]
  | succ n ih =>
    intro v
    unfold norm
    rw [sum_split, sum_split]
    have f (a : Bool) : (fun w => normSq (act (words [false, true] (n + 1))
        (power pauliX (n + 1)) v (a :: w))) =
        fun w => normSq (act (words [false, true] n) (power pauliX n)
          (fun cs => v ((!a) :: cs)) w) := by
      funext w
      exact congrArg normSq (act_flip n (power pauliX n) v a w)
    rw [f false, f true]
    have a := ih (fun cs => v (true :: cs))
    have b := ih (fun cs => v (false :: cs))
    unfold norm at a b
    simp only [Bool.not_false, Bool.not_true]
    rw [a, b]
    grind

end Records

end Universe.KrausChannels
