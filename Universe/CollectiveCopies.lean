/-
Misure congiunte su `n` copie e con un numero qualunque di esiti: completa
`Universe.CollectiveMeasurements`, che tratta una e due copie con due esiti.

Una copia è `ρ_a = [[1, conj a], [a, 1]] / 2`. Un operatore su `n` copie è
una funzione di due liste di `n` bit; la testa è la prima copia. Un effetto
ha la forma quadratica fra 0 e la norma su ogni vettore razionale di Gauss.
`W` è la somma dei due errori.

* `n` copie di uguale modulo, effetto congiunto qualunque:
  `(1 − W)² ≤ 1 − (1 − κ)^n` con `κ = |a − b|² / 4` (`joint_copies`). È il
  limite di `AdaptivePhase.adaptive_sharp`, ora per ogni misura congiunta
  (`joint_sharp`). Ne segue `4 (1 − W)² ≤ n |a − b|²` (`joint_samples`).
* Modulo qualunque: `4 (1 − W)² ≤ n² |a − b|²` (`joint_linear`). Senza moduli
  uguali il limite lineare in `n` è falso (`linear_point`).
* Più di due esiti: una misura con regola di decisione ha la stessa somma di
  errori dell'effetto somma degli elementi su cui si decide `a`
  (`povm_error`, `povm_effect`). I limiti valgono quindi per ogni numero di
  esiti: `povm_single`, `povm_two`, `povm_copies`.
* Due copie: quando le direzioni sono razionali le quadrature adattive
  raggiungono il limite collettivo (`adaptive_two`), sono una misura
  collettiva (`adaptive_povm`) e nessun effetto fa meglio
  (`adaptive_joint_two`).

La prova su `n` copie non usa autovalori, radici né purificazioni. Con
`S = [[1, −conj δ/2], [−δ/2, 1]]`, `δ = a − b` e `|a| = |b|` vale
`S ρ_a S = (1 − κ) ρ_b` e `Tr(ρ_a S) = 1 − κ` (`gram_tt`, `gram_tr`). Il
blocco `[[ρ_a, ρ_a S], [S ρ_a, S ρ_a S]]` è non negativo e lo resta sulle
potenze tensoriali: la contrazione di una copia conserva la positività
(`kraus_good`, `phi_nonneg`). Per un effetto `E` le tracce danno una matrice
`2 × 2` non negativa, per `E` e per `I − E`; il resto è aritmetica razionale.
-/
import Universe.CollectiveMeasurements

namespace Universe.CollectiveCopies

open Universe.Ring Universe.FiniteIdentifiability
open Universe.JointReaders (sq_nonneg le_of_sq)
open Universe.LocalRecovery (normSq normSq_nonneg normSq_mul)
open Universe.EffectsGeneral (Herm Valid response)
open Universe.CollectiveMeasurements (half psd2 quarter mul_le)
open Universe.AdaptivePhase (survival)

/-! ## Operatori su `n` copie -/

abbrev Index := List Bool
abbrev Vec := Index → Gauss
abbrev Op := Index → Index → Gauss
abbrev M2 := Bool → Bool → Gauss

def sum2 (f : Bool → Gauss) : Gauss := f false + f true

/-- Somma sulle liste di lunghezza `n`. -/
def sumN : Nat → (Index → Gauss) → Gauss
  | 0, f => f []
  | n + 1, f => sum2 fun s => sumN n fun l => f (s :: l)

theorem sumN_add (n : Nat) (f g : Index → Gauss) :
    sumN n (fun l => f l + g l) = sumN n f + sumN n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [sumN, sum2, ih]
    ext <;> simp <;> grind

theorem sumN_mul (n : Nat) (c : Gauss) (f : Index → Gauss) :
    sumN n (fun l => c * f l) = c * sumN n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [sumN, sum2, ih]
    ext <;> simp <;> grind

theorem sumN_ext (n : Nat) (f g : Index → Gauss) (h : ∀ l, l.length = n → f l = g l) :
    sumN n f = sumN n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [sumN, sum2]
    rw [ih _ _ (fun l hl => h (false :: l) (by simp [hl])),
      ih _ _ (fun l hl => h (true :: l) (by simp [hl]))]

theorem sumN_zero (n : Nat) : sumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, sum2, ih]; exact Gauss.add_zero 0

/-- `⟨u, E v⟩`, antilineare a sinistra. -/
def form (n : Nat) (E : Op) (u v : Vec) : Gauss :=
  sumN n fun i => sumN n fun j => (u i).conj * (E i j * v j)

/-- `⟨v, v⟩`, razionale. -/
def norm2 (n : Nat) (v : Vec) : Rat := (sumN n fun i => (v i).conj * v i).re

/-- Il blocco `(t, s)` rispetto alla prima copia. -/
def sub (E : Op) (t s : Bool) : Op := fun i j => E (t :: i) (s :: j)

def tail (v : Vec) (t : Bool) : Vec := fun l => v (t :: l)

theorem form_succ (n : Nat) (E : Op) (u v : Vec) :
    form (n + 1) E u v =
      sum2 fun t => sum2 fun s => form n (sub E t s) (tail u t) (tail v s) := by
  simp only [form, sumN, sum2, sumN_add, sub, tail]

theorem form_add (n : Nat) (A B : Op) (u v : Vec) :
    form n (fun i j => A i j + B i j) u v = form n A u v + form n B u v := by
  simp only [form, ← sumN_add]
  congr 1; funext i; congr 1; funext j
  ext <;> simp <;> grind

theorem form_smul (n : Nat) (c : Gauss) (A : Op) (u v : Vec) :
    form n (fun i j => c * A i j) u v = c * form n A u v := by
  simp only [form, ← sumN_mul]
  congr 1; funext i; congr 1; funext j
  ext <;> simp <;> grind

theorem form_scale (n : Nat) (c d : Gauss) (E : Op) (u v : Vec) :
    form n E (fun l => c * u l) (fun l => d * v l) = c.conj * d * form n E u v := by
  simp only [form, ← sumN_mul]
  congr 1; funext i; congr 1; funext j
  ext <;> simp [Gauss.conj] <;> grind

theorem form_plus (n : Nat) (E : Op) (u u' v v' : Vec) :
    form n E (fun l => u l + u' l) (fun l => v l + v' l) =
      form n E u v + form n E u v' + form n E u' v + form n E u' v' := by
  simp only [form, ← sumN_add]
  congr 1; funext i; congr 1; funext j
  ext <;> simp [Gauss.conj] <;> grind

/-! ## Traccia contro uno stato prodotto -/

/-- `Tr₁[(R ⊗ I) E]`: contrazione della prima copia con `R`. -/
def contr (R : M2) (E : Op) : Op := fun i j =>
  sum2 fun s => sum2 fun t => R s t * E (t :: i) (s :: j)

/-- `Tr(R^{⊗n} E)`. -/
def trn (R : M2) : Nat → Op → Gauss
  | 0, E => E [] []
  | n + 1, E => trn R n (contr R E)

theorem form_contr (n : Nat) (R : M2) (E : Op) (u v : Vec) :
    form n (contr R E) u v = sum2 fun s => sum2 fun t => R s t * form n (sub E t s) u v := by
  have e : contr R E = fun i j =>
      (R false false * sub E false false i j + R false true * sub E true false i j) +
        (R true false * sub E false true i j + R true true * sub E true true i j) := rfl
  rw [e]
  simp only [sum2, form_add, form_smul]

theorem trn_add (R : M2) (n : Nat) (A B : Op) :
    trn R n (fun i j => A i j + B i j) = trn R n A + trn R n B := by
  induction n generalizing A B with
  | zero => rfl
  | succ n ih =>
    simp only [trn]
    rw [← ih]
    congr 1; funext i j
    simp only [contr, sum2]
    ext <;> simp <;> grind

theorem trn_smul (R : M2) (n : Nat) (c : Gauss) (A : Op) :
    trn R n (fun i j => c * A i j) = c * trn R n A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    simp only [trn]
    rw [← ih]
    congr 1; funext i j
    simp only [contr, sum2]
    ext <;> simp <;> grind

theorem trn_ext (R : M2) (n : Nat) (A B : Op)
    (h : ∀ i j, i.length = n → j.length = n → A i j = B i j) : trn R n A = trn R n B := by
  induction n generalizing A B with
  | zero => exact h [] [] rfl rfl
  | succ n ih =>
    simp only [trn]
    apply ih
    intro i j hi hj
    simp only [contr, sum2]
    rw [h (false :: i) (false :: j) (by simp [hi]) (by simp [hj]),
      h (true :: i) (false :: j) (by simp [hi]) (by simp [hj]),
      h (false :: i) (true :: j) (by simp [hi]) (by simp [hj]),
      h (true :: i) (true :: j) (by simp [hi]) (by simp [hj])]

/-- L'identità. -/
def one : Op := fun i j => if i = j then 1 else 0

def tr2 (R : M2) : Gauss := R false false + R true true

theorem contr_one (R : M2) : contr R one = fun i j => tr2 R * one i j := by
  funext i j
  by_cases h : i = j <;> simp [contr, sum2, one, tr2, h] <;> ext <;> simp <;> grind

theorem trn_one (R : M2) (k : Rat) (h : tr2 R = ⟨1 - k, 0⟩) (n : Nat) :
    trn R n one = ⟨survival k n, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [trn, contr_one, trn_smul, ih, h, survival]
    ext <;> simp <;> grind

theorem trn_scale (R : M2) (k : Rat) (n : Nat) (E : Op) :
    trn (fun s t => ⟨1 - k, 0⟩ * R s t) n E = ⟨survival k n, 0⟩ * trn R n E := by
  induction n generalizing E with
  | zero => simp only [trn, survival]; ext <;> simp <;> grind
  | succ n ih =>
    have e : contr (fun s t => ⟨1 - k, 0⟩ * R s t) E =
        fun i j => (⟨1 - k, 0⟩ : Gauss) * contr R E i j := by
      funext i j
      simp only [contr, sum2]
      ext <;> simp <;> grind
    simp only [trn, e, ih, trn_smul, survival]
    ext <;> simp <;> grind

theorem form_one (n : Nat) (u v : Vec) :
    form n one u v = sumN n fun i => (u i).conj * v i := by
  induction n generalizing u v with
  | zero => simp only [form, sumN, one]; ext <;> simp <;> grind
  | succ n ih =>
    have e1 : sub one false false = one := by funext i j; simp [sub, one]
    have e2 : sub one true true = one := by funext i j; simp [sub, one]
    have e3 : sub one false true = fun _ _ => 0 := by funext i j; simp [sub, one]
    have e4 : sub one true false = fun _ _ => 0 := by funext i j; simp [sub, one]
    have z (u v : Vec) : form n (fun _ _ => 0) u v = 0 := by
      have := form_smul n 0 one u v
      simp only [Gauss.zero_mul] at this
      exact this
    simp only [form_succ, sum2, e1, e2, e3, e4, ih, z, sumN, tail]
    ext <;> simp <;> grind

/-! ## Positività: blocchi con un'etichetta -/

/-- Blocco `2 × 2` di operatori: l'etichetta è un qubit in più. -/
abbrev Blk := Bool → Bool → Op

def bform (n : Nat) (B : Blk) (v : Bool → Vec) : Gauss :=
  sum2 fun β => sum2 fun α => form n (B β α) (v β) (v α)

/-- Forma quadratica non negativa sui vettori etichettati. -/
def Pos (n : Nat) (B : Blk) : Prop := ∀ v, 0 ≤ (bform n B v).re

/-- `Σ Tr(R_{αβ}^{⊗n} B_{βα})`. -/
def phi (R : Bool → Bool → M2) (n : Nat) (B : Blk) : Gauss :=
  sum2 fun β => sum2 fun α => trn (R α β) n (B β α)

def step (R : Bool → Bool → M2) (B : Blk) : Blk := fun β α => contr (R α β) (B β α)

/-- La contrazione della prima copia conserva la positività. -/
def Good (R : Bool → Bool → M2) : Prop := ∀ n B, Pos (n + 1) B → Pos n (step R B)

theorem phi_nonneg (R : Bool → Bool → M2) (hR : Good R) (n : Nat) (B : Blk)
    (h : Pos n B) : 0 ≤ (phi R n B).re := by
  induction n generalizing B with
  | zero =>
    have := h (fun _ _ => 1)
    simp [bform, form, sumN, sum2, Gauss.conj] at this
    simp [phi, trn, sum2]
    grind
  | succ n ih => exact ih (step R B) (hR n B h)

/-- `y ⊗ v`. -/
def cons (y : Bool → Gauss) (v : Vec) : Vec
  | [] => 0
  | s :: l => y s * v l

theorem tail_cons (y : Bool → Gauss) (v : Vec) (t : Bool) :
    tail (cons y v) t = fun l => y t * v l := rfl

/-- Due termini di Kraus con pesi non negativi. -/
def kraus (c d : Rat) (y z : Bool → Bool → Gauss) : Bool → Bool → M2 := fun α β s t =>
  ⟨c, 0⟩ * (y α s * (y β t).conj) + ⟨d, 0⟩ * (z α s * (z β t).conj)

theorem kraus_good (c d : Rat) (y z : Bool → Bool → Gauss) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Good (kraus c d y z) := by
  intro n B h v
  have e : bform n (step (kraus c d y z) B) v =
      ⟨c, 0⟩ * bform (n + 1) B (fun α => cons (y α) (v α)) +
        ⟨d, 0⟩ * bform (n + 1) B (fun α => cons (z α) (v α)) := by
    simp only [bform, step, form_contr, form_succ, tail_cons, form_scale, sum2, kraus]
    ext <;> simp [Gauss.conj] <;> grind
  have h1 := Rat.mul_nonneg hc (h fun α => cons (y α) (v α))
  have h2 := Rat.mul_nonneg hd (h fun α => cons (z α) (v α))
  rw [e]
  simp
  grind

/-- `|m⟩⟨m| ⊗ E` sull'etichetta. -/
def twist (m : Bool → Gauss) (E : Op) : Blk := fun β α i j => ((m β).conj * m α) * E i j

theorem twist_pos (n : Nat) (m : Bool → Gauss) (E : Op)
    (h : ∀ v, 0 ≤ (form n E v v).re) : Pos n (twist m E) := by
  intro v
  have t (β α : Bool) : twist m E β α = fun i j => ((m β).conj * m α) * E i j := rfl
  have e : bform n (twist m E) v =
      form n E (fun l => m false * v false l + m true * v true l)
        (fun l => m false * v false l + m true * v true l) := by
    simp only [bform, t, sum2, form_smul, form_plus, form_scale]
    ext <;> simp [Gauss.conj] <;> grind
  rw [e]
  exact h _

/-- La matrice `2 × 2` delle tracce `Tr(R_{αβ}^{⊗n} E)` è non negativa. -/
theorem quad (R : Bool → Bool → M2) (hR : Good R) (n : Nat) (E : Op)
    (h : ∀ v, 0 ≤ (form n E v v).re) (s t : Gauss) :
    0 ≤ normSq s * (trn (R false false) n E).re + normSq t * (trn (R true true) n E).re +
      (s.conj * t * (trn (R true false) n E + (trn (R false true) n E).conj)).re := by
  have p := phi_nonneg R hR n (twist (fun b => if b then t else s) E) (twist_pos n _ E h)
  have e (β α : Bool) : twist (fun b => if b then t else s) E β α =
      fun i j => (((if β then t else s : Gauss)).conj * (if α then t else s)) * E i j := rfl
  simp only [phi, sum2, e, trn_smul] at p
  simp [normSq, Gauss.conj] at p ⊢
  grind

/-! ## Stati e effetti -/

/-- `ρ_a = [[1, conj a], [a, 1]] / 2`, con indici `false = 0`, `true = 1`. -/
def copy (a : Gauss) : M2
  | false, false => ⟨1 / 2, 0⟩
  | false, true => half a.conj
  | true, false => half a
  | true, true => ⟨1 / 2, 0⟩

/-- `Tr(ρ_a^{⊗n} E)`. -/
def accept (a : Gauss) (n : Nat) (E : Op) : Rat := (trn (copy a) n E).re

/-- Somma dei due errori quando `E` accetta `a`, su `n` copie. -/
def errorSum (a b : Gauss) (n : Nat) (E : Op) : Rat := (1 - accept a n E) + accept b n E

/-- `0 ≤ E ≤ I` come forma quadratica sui vettori di `n` qubit. -/
structure Effect (n : Nat) (E : Op) : Prop where
  nonneg : ∀ v, 0 ≤ (form n E v v).re
  le_one : ∀ v, (form n E v v).re ≤ norm2 n v

/-- `I − E`. -/
def compl (E : Op) : Op := fun i j => one i j + (-1) * E i j

theorem compl_form (n : Nat) (E : Op) (v : Vec) :
    (form n (compl E) v v).re = norm2 n v - (form n E v v).re := by
  have e : compl E = fun i j => one i j + (-1) * E i j := rfl
  rw [e, form_add, form_smul, form_one]
  simp [norm2]
  grind

theorem compl_nonneg {n : Nat} {E : Op} (hE : Effect n E) (v : Vec) :
    0 ≤ (form n (compl E) v v).re := by
  have h := hE.le_one v
  rw [compl_form]
  grind

theorem trn_compl (R : M2) (n : Nat) (E : Op) :
    trn R n (compl E) = trn R n one + (-1) * trn R n E := by
  have e : compl E = fun i j => one i j + (-1) * E i j := rfl
  rw [e, trn_add, trn_smul]

theorem survival_zero (n : Nat) : survival 0 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [survival, ih]; grind

/-! ## Il certificato di fedeltà -/

/-- `x = (1, a)` e `S x`, con `S = [[1, −conj δ/2], [−δ/2, 1]]`, `δ = a − b`. -/
def kvec1 (a b : Gauss) : Bool → Bool → Gauss
  | false, false => 1
  | false, true => a
  | true, false => 1 - half ((a - b).conj * a)
  | true, true => half (a + b)

/-- `e = (0, 1)` e `S e`. -/
def kvec2 (a b : Gauss) : Bool → Bool → Gauss
  | false, false => 0
  | false, true => 1
  | true, false => -half (a - b).conj
  | true, true => 1

/-- Il blocco `[[ρ_a, ρ_a S], [S ρ_a, S ρ_a S]]`. -/
def gram (a b : Gauss) : Bool → Bool → M2 :=
  kraus (1 / 2) ((1 - normSq a) / 2) (kvec1 a b) (kvec2 a b)

theorem gram_good (a b : Gauss) (h : normSq a ≤ 1) : Good (gram a b) :=
  kraus_good _ _ _ _ (by decide +kernel) (by grind)

theorem gram_ff (a b : Gauss) : gram a b false false = copy a := by
  funext s t
  cases s <;> cases t <;> ext <;>
    simp [gram, kraus, kvec1, kvec2, copy, half, Gauss.conj, normSq] <;> grind

/-- `S ρ_a S = (1 − κ) ρ_b` quando `|a| = |b|`. -/
theorem gram_tt (a b : Gauss) (h : normSq a = normSq b) :
    gram a b true true = fun s t => ⟨1 - normSq (a - b) / 4, 0⟩ * copy b s t := by
  funext s t
  cases s <;> cases t <;> ext <;>
    simp [gram, kraus, kvec1, kvec2, copy, half, Gauss.conj, normSq] at h ⊢ <;> grind

/-- `Tr(ρ_a S) = 1 − κ` quando `|a| = |b|`. -/
theorem gram_tr (a b : Gauss) (h : normSq a = normSq b) :
    tr2 (gram a b true false) = ⟨1 - normSq (a - b) / 4, 0⟩ ∧
      tr2 (gram a b false true) = ⟨1 - normSq (a - b) / 4, 0⟩ := by
  constructor <;> ext <;>
    simp [tr2, gram, kraus, kvec1, kvec2, half, Gauss.conj, normSq] at h ⊢ <;> grind

theorem copy_tr (a : Gauss) : tr2 (copy a) = ⟨1 - 0, 0⟩ := by
  ext <;> simp [tr2, copy] <;> grind

private theorem fuchs (P Q F x y : Rat) (P0 : 0 ≤ P) (P1 : P ≤ 1) (Q0 : 0 ≤ Q) (Q1 : Q ≤ 1)
    (F0 : 0 ≤ F) (h1 : x * x + y * y ≤ 4 * (P * (F * Q)))
    (h2 : (2 * F - x) * (2 * F - x) + y * y ≤ 4 * ((1 - P) * (F * (1 - Q)))) :
    (P - Q) * (P - Q) ≤ 1 - F := by
  have y0 := sq_nonneg y
  rcases Rat.le_iff_lt_or_eq.mp F0 with pos | zero
  · have r2 : x / 2 * (x / 2) ≤ F * (P * Q) := by grind
    have s2 : (F - x / 2) * (F - x / 2) ≤ F * ((1 - P) * (1 - Q)) := by grind
    have pr := mul_le (sq_nonneg (x / 2)) (sq_nonneg (F - x / 2)) r2 s2
    have c0 : 0 ≤ F * (P * (1 - P) + Q * (1 - Q)) / 2 := by
      have := Rat.mul_nonneg F0 (Rat.add_nonneg (Rat.mul_nonneg P0 (show 0 ≤ 1 - P by grind))
        (Rat.mul_nonneg Q0 (show 0 ≤ 1 - Q by grind)))
      grind
    have d := Rat.mul_nonneg (sq_nonneg F) (sq_nonneg (P * (1 - P) - Q * (1 - Q)))
    have cross : x / 2 * (F - x / 2) ≤ F * (P * (1 - P) + Q * (1 - Q)) / 2 := by
      apply le_of_sq c0
      grind
    apply Rat.not_lt.mp
    intro lt
    have := Rat.mul_pos pos (show 0 < (P - Q) * (P - Q) - (1 - F) by grind)
    grind
  · have := Rat.mul_nonneg (show 0 ≤ 1 - (P - Q) by grind) (show 0 ≤ 1 + (P - Q) by grind)
    grind

/-- La probabilità di accettare è fra 0 e 1. -/
theorem accept_bounds (a : Gauss) (h : normSq a ≤ 1) (n : Nat) (E : Op) (hE : Effect n E) :
    0 ≤ accept a n E ∧ accept a n E ≤ 1 := by
  have q1 := psd2 _ _ _ (quad (gram a a) (gram_good a a h) n E hE.nonneg)
  have q2 := psd2 _ _ _ (quad (gram a a) (gram_good a a h) n (compl E) (compl_nonneg hE))
  rw [gram_ff] at q1 q2
  rw [trn_compl, trn_one _ 0 (copy_tr a), survival_zero] at q2
  have := q2.1
  simp at this
  exact ⟨q1.1, by simp only [accept]; grind⟩

/-- `n` copie di uguale modulo, effetto congiunto qualunque: Fuchs e van de
Graaf con la fedeltà `(1 − κ)^n`, `κ = |a − b|² / 4`. -/
theorem joint_copies (a b : Gauss) (h : normSq a = normSq b) (h1 : normSq a ≤ 1)
    (n : Nat) (E : Op) (hE : Effect n E) :
    let k := normSq (a - b) / 4
    let W := errorSum a b n E
    (1 - W) * (1 - W) ≤ 1 - survival k n := by
  intro k W
  have hR := gram_good a b h1
  have q1 := psd2 _ _ _ (quad (gram a b) hR n E hE.nonneg)
  have q2 := psd2 _ _ _ (quad (gram a b) hR n (compl E) (compl_nonneg hE))
  obtain ⟨t10, t01⟩ := gram_tr a b h
  obtain ⟨Q0, Q1⟩ := accept_bounds b (h ▸ h1) n E hE
  have k1 : k ≤ 1 := by
    have p := Universe.LocalRecovery.parallelogram a b
    have := normSq_nonneg (a + b)
    simp only [k]
    grind
  have F0 := AdaptivePhase.survival_nonneg k k1 n
  rw [gram_ff, gram_tt a b h, trn_scale] at q1 q2
  simp only [trn_compl, trn_one _ 0 (copy_tr a), trn_one _ k t10, trn_one _ k t01,
    trn_one _ 0 (copy_tr b), survival_zero] at q2
  simp only [accept] at Q0 Q1
  have e : 1 - W = (trn (copy a) n E).re - (trn (copy b) n E).re := by
    simp only [W, errorSum, accept]
    grind
  rw [e]
  change 0 ≤ survival (normSq (a - b) / 4) n at F0
  change _ ≤ 1 - survival (normSq (a - b) / 4) n
  generalize trn (gram a b true false) n E = X at q1 q2
  generalize trn (gram a b false true) n E = Y at q1 q2
  generalize trn (copy a) n E = P at q1 q2 ⊢
  generalize trn (copy b) n E = Q at q1 q2 Q0 Q1 ⊢
  generalize survival (normSq (a - b) / 4) n = F at q1 q2 F0 ⊢
  simp [normSq, Gauss.conj] at q1 q2
  obtain ⟨P0, -, l⟩ := q1
  obtain ⟨P1, -, r⟩ := q2
  exact fuchs P.re Q.re F (X.re + Y.re) (X.im - Y.im) P0 (by grind) Q0 Q1 F0 (by grind)
    (by grind)

/-- Forma lineare: `4 (1 − W)² ≤ n |a − b|²`, per ogni effetto congiunto. -/
theorem joint_samples (a b : Gauss) (h : normSq a = normSq b) (h1 : normSq a ≤ 1)
    (n : Nat) (E : Op) (hE : Effect n E) :
    let W := errorSum a b n E
    4 * ((1 - W) * (1 - W)) ≤ n * normSq (a - b) := by
  intro W
  have s := joint_copies a b h h1 n E hE
  have p := Universe.LocalRecovery.parallelogram a b
  have := normSq_nonneg (a + b)
  have := normSq_nonneg (a - b)
  have l := AdaptivePhase.survival_linear (normSq (a - b) / 4) (by grind) (by grind) n
  change (1 - W) * (1 - W) ≤ _ at s
  grind

/-- Forma di fase: lo stesso limite di `AdaptivePhase.adaptive_sharp`, ma per
ogni effetto congiunto sulle `n` copie. -/
theorem joint_sharp (g z w : Gauss) (hg : normSq g ≤ 1) (hz : normSq z = 1)
    (hw : normSq w = 1) (n : Nat) (E : Op) (hE : Effect n E) :
    let k := normSq g * normSq (z - w) / 4
    let W := errorSum (g * z) (g * w) n E
    (1 - W) * (1 - W) ≤ 1 - survival k n := by
  intro k W
  have d : g * z - g * w = g * (z - w) := by ext <;> simp <;> grind
  have s := joint_copies (g * z) (g * w) (by simp only [normSq_mul, hz, hw])
    (by simp only [normSq_mul, hz]; grind) n E hE
  rw [d, normSq_mul] at s
  exact s

/-- Il limite lineare di `AdaptivePhase.adaptive_samples` per ogni effetto
congiunto, con un maggiorante `T` di `V²`. -/
theorem joint_phase_samples (g z w : Gauss) (T : Rat) (hT : normSq g ≤ T)
    (hg : normSq g ≤ 1) (hz : normSq z = 1) (hw : normSq w = 1) (n : Nat) (E : Op)
    (hE : Effect n E) :
    let W := errorSum (g * z) (g * w) n E
    4 * ((1 - W) * (1 - W)) ≤ n * (T * normSq (z - w)) := by
  intro W
  have d : g * z - g * w = g * (z - w) := by ext <;> simp <;> grind
  have s := joint_samples (g * z) (g * w) (by simp only [normSq_mul, hz, hw])
    (by simp only [normSq_mul, hz]; grind) n E hE
  rw [d, normSq_mul] at s
  have b := Rat.mul_le_mul_of_nonneg_right hT (normSq_nonneg (z - w))
  have t := Rat.mul_le_mul_of_nonneg_left b (show 0 ≤ (n : Rat) from Rat.natCast_nonneg)
  exact Rat.le_trans s t

/-! ## Più di due esiti -/

section Rule
variable {α : Type} (add : α → α → α) (zero : α)

/-- Somma degli elementi con la decisione `g`. -/
def total : List (α × Bool) → Bool → α
  | [], _ => zero
  | p :: L, g => if p.2 = g then add p.1 (total L g) else total L g

/-- Somma di `f` sugli elementi con la decisione `g`. -/
def wsum (f : α → Rat) : List (α × Bool) → Bool → Rat
  | [], _ => 0
  | p :: L, g => (if p.2 = g then f p.1 else 0) + wsum f L g

theorem total_sum (f : α → Rat) (f0 : f zero = 0)
    (fa : ∀ x y, f (add x y) = f x + f y) (L : List (α × Bool)) (g : Bool) :
    f (total add zero L g) = wsum f L g := by
  induction L with
  | nil => simp [total, wsum, f0]
  | cons p L ih =>
    simp only [total, wsum]
    split
    · rw [fa, ih]
    · rw [ih]; grind

theorem wsum_nonneg (f : α → Rat) (L : List (α × Bool)) (h : ∀ p ∈ L, 0 ≤ f p.1)
    (g : Bool) : 0 ≤ wsum f L g := by
  induction L with
  | nil => simp [wsum]
  | cons p L ih =>
    have t := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    simp only [wsum]
    split <;> grind

theorem total_pred (P : α → Prop) (P0 : P zero) (Pa : ∀ x y, P x → P y → P (add x y))
    (L : List (α × Bool)) (h : ∀ p ∈ L, P p.1) (g : Bool) : P (total add zero L g) := by
  induction L with
  | nil => exact P0
  | cons p L ih =>
    have t := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [total]
    split
    · exact Pa _ _ (h p List.mem_cons_self) t
    · exact t

end Rule

def addOp (A B : Op) : Op := fun i j => A i j + B i j
def zeroOp : Op := fun _ _ => 0

theorem addOp_eq (A B : Op) : addOp A B = fun i j => A i j + B i j := rfl

/-- L'effetto a due esiti di una misura con regola di decisione: la somma
degli elementi su cui si decide `g`. -/
def merge (L : List (Op × Bool)) (g : Bool) : Op := total addOp zeroOp L g

/-- Una misura su `n` copie: elementi non negativi che sommano all'identità. -/
structure Povm (n : Nat) (L : List (Op × Bool)) : Prop where
  nonneg : ∀ p ∈ L, ∀ v, 0 ≤ (form n p.1 v v).re
  full : ∀ i j, i.length = n → j.length = n →
    merge L true i j + merge L false i j = one i j

/-- Somma dei due errori di una misura con regola: `true` decide per `a`. -/
def povmError (a b : Gauss) (n : Nat) (L : List (Op × Bool)) : Rat :=
  wsum (accept b n) L true + wsum (accept a n) L false

theorem form_ext (n : Nat) (A B : Op) (u v : Vec)
    (h : ∀ i j, i.length = n → j.length = n → A i j = B i j) :
    form n A u v = form n B u v := by
  apply sumN_ext
  intro i hi
  apply sumN_ext
  intro j hj
  rw [h i j hi hj]

theorem trn_zero (R : M2) (n : Nat) : trn R n zeroOp = 0 := by
  have := trn_smul R n 0 zeroOp
  have e : (fun i j => (0 : Gauss) * zeroOp i j) = zeroOp := by
    funext i j; exact Gauss.zero_mul _
  rw [e, Gauss.zero_mul] at this
  exact this

theorem form_zero (n : Nat) (u v : Vec) : form n zeroOp u v = 0 := by
  have := form_smul n 0 zeroOp u v
  have e : (fun i j => (0 : Gauss) * zeroOp i j) = zeroOp := by
    funext i j; exact Gauss.zero_mul _
  rw [e, Gauss.zero_mul] at this
  exact this

/-- La riduzione: l'effetto è un effetto. -/
theorem povm_effect (n : Nat) (L : List (Op × Bool)) (hL : Povm n L) :
    Effect n (merge L true) := by
  have s (v : Vec) (g : Bool) : (form n (merge L g) v v).re =
      wsum (fun E => (form n E v v).re) L g :=
    total_sum addOp zeroOp (fun E => (form n E v v).re)
      (by show (form n zeroOp v v).re = 0; rw [form_zero]; rfl)
      (fun x y => by simp only [addOp_eq, form_add, Gauss.re_add]) L g
  have p (v : Vec) (g : Bool) : 0 ≤ (form n (merge L g) v v).re := by
    rw [s]
    exact wsum_nonneg _ L (fun q hq => hL.nonneg q hq v) g
  refine ⟨fun v => p v true, fun v => ?_⟩
  have e := form_ext n (addOp (merge L true) (merge L false)) one v v hL.full
  simp only [addOp_eq, form_add, form_one] at e
  have := congrArg Gauss.re e
  have := p v false
  simp [norm2] at *
  grind

/-- La riduzione: stessa somma degli errori. -/
theorem povm_error (a b : Gauss) (n : Nat) (L : List (Op × Bool)) (hL : Povm n L) :
    povmError a b n L = errorSum a b n (merge L true) := by
  have s (c : Gauss) (g : Bool) : accept c n (merge L g) = wsum (accept c n) L g :=
    total_sum addOp zeroOp (accept c n) (by show (trn (copy c) n zeroOp).re = 0; rw [trn_zero]; rfl)
      (fun x y => by simp only [accept, addOp_eq, trn_add, Gauss.re_add]) L g
  have e := trn_ext (copy a) n (addOp (merge L true) (merge L false)) one hL.full
  simp only [addOp_eq, trn_add, trn_one _ 0 (copy_tr a), survival_zero] at e
  have := congrArg Gauss.re e
  simp only [povmError, errorSum, ← s]
  simp [accept] at *
  grind

/-- Il limite su `n` copie vale per ogni misura con un numero qualunque di
esiti e ogni regola di decisione. -/
theorem povm_copies (a b : Gauss) (h : normSq a = normSq b) (h1 : normSq a ≤ 1)
    (n : Nat) (L : List (Op × Bool)) (hL : Povm n L) :
    let k := normSq (a - b) / 4
    let W := povmError a b n L
    (1 - W) * (1 - W) ≤ 1 - survival k n := by
  intro k W
  simp only [W, povm_error a b n L hL]
  exact joint_copies a b h h1 n _ (povm_effect n L hL)

/-! ### Una copia -/

/-- `E ≥ 0` per una matrice hermitiana `2 × 2`. -/
def PosH (E : Herm) : Prop :=
  0 ≤ E.p ∧ 0 ≤ E.q ∧ E.re * E.re + E.im * E.im ≤ E.p * E.q

def zeroH : Herm := ⟨0, 0, 0, 0⟩

theorem posH_add (x y : Herm) (hx : PosH x) (hy : PosH y) : PosH (x + y) := by
  obtain ⟨p1, q1, d1⟩ := hx
  obtain ⟨p2, q2, d2⟩ := hy
  refine ⟨by simp; grind, by simp; grind, ?_⟩
  have n1 : 0 ≤ x.re * x.re + x.im * x.im := Rat.add_nonneg (sq_nonneg _) (sq_nonneg _)
  have n2 : 0 ≤ y.re * y.re + y.im * y.im := Rat.add_nonneg (sq_nonneg _) (sq_nonneg _)
  have m := mul_le n1 n2 d1 d2
  have cs := sq_nonneg (x.re * y.im - x.im * y.re)
  have am := sq_nonneg (x.p * y.q - y.p * x.q)
  have c0 : 0 ≤ (x.p * y.q + y.p * x.q) / 2 := by
    have := Rat.add_nonneg (Rat.mul_nonneg p1 q2) (Rat.mul_nonneg p2 q1)
    grind
  have cross : x.re * y.re + x.im * y.im ≤ (x.p * y.q + y.p * x.q) / 2 := by
    apply le_of_sq c0
    grind
  simp
  grind

def mergeH (L : List (Herm × Bool)) (g : Bool) : Herm := total (· + ·) zeroH L g

/-- Una misura su una copia. -/
structure PovmH (L : List (Herm × Bool)) : Prop where
  nonneg : ∀ p ∈ L, PosH p.1
  full : mergeH L true + mergeH L false = EffectsGeneral.unit

def povmErrorH (a b : Gauss) (L : List (Herm × Bool)) : Rat :=
  wsum (CollectiveMeasurements.accept b) L true +
    wsum (CollectiveMeasurements.accept a) L false

theorem povmH_valid (L : List (Herm × Bool)) (hL : PovmH L) : Valid (mergeH L true) := by
  have p (g : Bool) : PosH (mergeH L g) :=
    total_pred (· + ·) zeroH PosH (by simp [PosH, zeroH]; grind) posH_add L hL.nonneg g
  obtain ⟨p1, q1, d1⟩ := p true
  obtain ⟨p2, q2, d2⟩ := p false
  have f := hL.full
  have fp := congrArg Herm.p f
  have fq := congrArg Herm.q f
  have fr := congrArg Herm.re f
  have fi := congrArg Herm.im f
  simp [EffectsGeneral.unit] at fp fq fr fi
  refine ⟨p1, by grind, q1, by grind, d1, ?_⟩
  have e1 : 1 - (mergeH L true).p = (mergeH L false).p := by grind
  have e2 : 1 - (mergeH L true).q = (mergeH L false).q := by grind
  have e3 : (mergeH L true).re = -(mergeH L false).re := by grind
  have e4 : (mergeH L true).im = -(mergeH L false).im := by grind
  rw [e1, e2, e3, e4]
  grind

theorem povmH_error (a b : Gauss) (L : List (Herm × Bool)) (hL : PovmH L) :
    povmErrorH a b L = CollectiveMeasurements.errorSum a b (mergeH L true) := by
  have s (c : Gauss) (g : Bool) : CollectiveMeasurements.accept c (mergeH L g) =
      wsum (CollectiveMeasurements.accept c) L g :=
    total_sum (· + ·) zeroH (CollectiveMeasurements.accept c)
      (by simp [CollectiveMeasurements.accept, response, zeroH]; grind)
      (fun x y => by simp [CollectiveMeasurements.accept, response]; grind) L g
  have f := congrArg (CollectiveMeasurements.accept a) hL.full
  simp only [povmErrorH, CollectiveMeasurements.errorSum, ← s]
  simp [CollectiveMeasurements.accept, response, EffectsGeneral.unit] at f ⊢
  grind

/-- Una copia, misura con un numero qualunque di esiti. -/
theorem povm_single (a b : Gauss) (L : List (Herm × Bool)) (hL : PovmH L) :
    let W := povmErrorH a b L
    4 * ((1 - W) * (1 - W)) ≤ normSq (a - b) := by
  intro W
  simp only [W, povmH_error a b L hL]
  exact CollectiveMeasurements.single_copy a b _ (povmH_valid L hL)

/-! ### Due copie, anche correlate -/

section Two
open Universe.CollectiveMeasurements (Mat)

def addM (A B : Mat) : Mat := fun i j => A i j + B i j
def zeroM : Mat := fun _ _ => 0
def oneM : Mat := fun i j => if i = j then 1 else 0

theorem addM_eq (A B : Mat) : addM A B = fun i j => A i j + B i j := rfl

def mergeM (L : List (Mat × Bool)) (g : Bool) : Mat := total addM zeroM L g

/-- Una misura su due copie. -/
structure PovmM (L : List (Mat × Bool)) : Prop where
  nonneg : ∀ p ∈ L, ∀ v, 0 ≤ (CollectiveMeasurements.form p.1 v v).re
  full : addM (mergeM L true) (mergeM L false) = oneM

def povmErrorM (ρ σ : Mat) (L : List (Mat × Bool)) : Rat :=
  wsum (CollectiveMeasurements.tr σ) L true + wsum (CollectiveMeasurements.tr ρ) L false

theorem povmM_effect (L : List (Mat × Bool)) (hL : PovmM L) :
    CollectiveMeasurements.Effect (mergeM L true) := by
  have s (v : CollectiveMeasurements.Vec) (g : Bool) :
      (CollectiveMeasurements.form (mergeM L g) v v).re =
        wsum (fun E => (CollectiveMeasurements.form E v v).re) L g :=
    total_sum addM zeroM (fun E => (CollectiveMeasurements.form E v v).re)
      (by simp [CollectiveMeasurements.form, CollectiveMeasurements.dot,
        CollectiveMeasurements.apply, CollectiveMeasurements.sum4, zeroM]; grind)
      (fun x y => by
        simp [CollectiveMeasurements.form, CollectiveMeasurements.dot,
          CollectiveMeasurements.apply, CollectiveMeasurements.sum4, addM]
        grind) L g
  have p (v : CollectiveMeasurements.Vec) (g : Bool) :
      0 ≤ (CollectiveMeasurements.form (mergeM L g) v v).re := by
    rw [s]
    exact wsum_nonneg _ L (fun q hq => hL.nonneg q hq v) g
  refine ⟨fun v => p v true, fun v => ?_⟩
  have e : (CollectiveMeasurements.form (addM (mergeM L true) (mergeM L false)) v v).re =
      CollectiveMeasurements.norm2 v := by
    rw [hL.full]
    simp [CollectiveMeasurements.form, CollectiveMeasurements.dot,
      CollectiveMeasurements.apply, CollectiveMeasurements.sum4, oneM,
      CollectiveMeasurements.norm2]
    grind
  have a : (CollectiveMeasurements.form (addM (mergeM L true) (mergeM L false)) v v).re =
      (CollectiveMeasurements.form (mergeM L true) v v).re +
        (CollectiveMeasurements.form (mergeM L false) v v).re := by
    simp [CollectiveMeasurements.form, CollectiveMeasurements.dot,
      CollectiveMeasurements.apply, CollectiveMeasurements.sum4, addM]
    grind
  have := p v false
  grind

theorem povmM_error (ρ σ : Mat) (hρ : CollectiveMeasurements.tr ρ oneM = 1)
    (L : List (Mat × Bool)) (hL : PovmM L) :
    povmErrorM ρ σ L = CollectiveMeasurements.errorSum2 ρ σ (mergeM L true) := by
  have s (τ : Mat) (g : Bool) : CollectiveMeasurements.tr τ (mergeM L g) =
      wsum (CollectiveMeasurements.tr τ) L g :=
    total_sum addM zeroM (CollectiveMeasurements.tr τ)
      (by simp [CollectiveMeasurements.tr, CollectiveMeasurements.sum4, zeroM]; grind)
      (fun x y => by
        simp [CollectiveMeasurements.tr, CollectiveMeasurements.sum4, addM]
        grind) L g
  have a : CollectiveMeasurements.tr ρ (addM (mergeM L true) (mergeM L false)) =
      CollectiveMeasurements.tr ρ (mergeM L true) +
        CollectiveMeasurements.tr ρ (mergeM L false) := by
    simp [CollectiveMeasurements.tr, CollectiveMeasurements.sum4, addM]
    grind
  rw [hL.full, hρ] at a
  simp only [povmErrorM, CollectiveMeasurements.errorSum2, ← s]
  grind

theorem pair_trace (a : Gauss) :
    CollectiveMeasurements.tr (CollectiveMeasurements.pair a) oneM = 1 := by
  simp [CollectiveMeasurements.tr, CollectiveMeasurements.pair, CollectiveMeasurements.kron,
    CollectiveMeasurements.qubit, CollectiveMeasurements.sum4, oneM,
    CollectiveMeasurements.hi, CollectiveMeasurements.lo]
  grind

/-- Due copie di uguale modulo, misura collettiva con un numero qualunque di
esiti. -/
theorem povm_two (a b : Gauss) (h : normSq a = normSq b) (L : List (Mat × Bool))
    (hL : PovmM L) :
    let W := povmErrorM (CollectiveMeasurements.pair a) (CollectiveMeasurements.pair b) L
    16 * ((1 - W) * (1 - W)) ≤ normSq (a - b) * (4 + normSq (a + b)) := by
  intro W
  simp only [W, povmM_error _ _ (pair_trace a) L hL]
  exact CollectiveMeasurements.collective_two a b h _ (povmM_effect L hL)

end Two

/-! ## Due copie: le quadrature adattive raggiungono il limite collettivo -/

private theorem cancel {r x y : Rat} (hr : 0 < r) (h : r * x = r * y) : x = y := by
  apply Rat.le_antisymm
  · apply Rat.not_lt.mp
    intro lt
    have := Rat.mul_pos hr (show 0 < x - y by grind)
    grind
  · apply Rat.not_lt.mp
    intro lt
    have := Rat.mul_pos hr (show 0 < y - x by grind)
    grind

private theorem adaptive_algebra (a1 a2 b1 b2 c1 c2 u1 u2 d1 d2 r m : Rat)
    (hr : 0 < r) (hm : 0 < m) (hab : a1 * a1 + a2 * a2 = b1 * b1 + b2 * b2)
    (hc : c1 * c1 + c2 * c2 = 1) (hu : u1 * u1 + u2 * u2 = 1)
    (c1e : r * c1 = a1 - b1) (c2e : r * c2 = a2 - b2)
    (u1e : r * m * u1 = a1 - b1 + r / 2 * (a1 + b1))
    (u2e : r * m * u2 = a2 - b2 + r / 2 * (a2 + b2))
    (d1e : r * m * d1 = a1 - b1 - r / 2 * (a1 + b1))
    (d2e : r * m * d2 = a2 - b2 - r / 2 * (a2 + b2)) :
    r * r = (a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2) ∧
      4 * (m * m) = 4 + ((a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2)) ∧
      1 - ((1 - (c1 * a1 + c2 * a2)) / 2 * ((1 - (d1 * a1 + d2 * a2)) / 2) +
          (1 + (c1 * a1 + c2 * a2)) / 2 * ((1 - (u1 * a1 + u2 * a2)) / 2) +
          ((1 - (c1 * b1 + c2 * b2)) / 2 * ((1 + (d1 * b1 + d2 * b2)) / 2) +
            (1 + (c1 * b1 + c2 * b2)) / 2 * ((1 + (u1 * b1 + u2 * b2)) / 2))) = r * m / 2 := by
  have r2 : r * r = (a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2) := by
    have : r * r * (c1 * c1 + c2 * c2) = (r * c1) * (r * c1) + (r * c2) * (r * c2) := by grind
    rw [hc, c1e, c2e] at this
    grind
  have m2 : 4 * (m * m) = 4 + ((a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2)) := by
    have e : r * r * (m * m) * (u1 * u1 + u2 * u2) =
        (r * m * u1) * (r * m * u1) + (r * m * u2) * (r * m * u2) := by grind
    rw [hu, u1e, u2e] at e
    apply cancel (Rat.mul_pos hr hr)
    grind
  refine ⟨r2, m2, ?_⟩
  have A1 : c1 * a1 + c2 * a2 = r / 2 := by
    apply cancel hr
    have : r * (c1 * a1 + c2 * a2) = (r * c1) * a1 + (r * c2) * a2 := by grind
    rw [this, c1e, c2e]
    grind
  have B1 : c1 * b1 + c2 * b2 = -(r / 2) := by
    apply cancel hr
    have : r * (c1 * b1 + c2 * b2) = (r * c1) * b1 + (r * c2) * b2 := by grind
    rw [this, c1e, c2e]
    grind
  have Au : r * m * (u1 * a1 + u2 * a2) =
      r * (r / 2 + ((a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2)) / 4) := by
    have : r * m * (u1 * a1 + u2 * a2) = (r * m * u1) * a1 + (r * m * u2) * a2 := by grind
    rw [this, u1e, u2e]
    grind
  have Bu : r * m * (u1 * b1 + u2 * b2) =
      r * (-(r / 2) + ((a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2)) / 4) := by
    have : r * m * (u1 * b1 + u2 * b2) = (r * m * u1) * b1 + (r * m * u2) * b2 := by grind
    rw [this, u1e, u2e]
    grind
  have Ad : r * m * (d1 * a1 + d2 * a2) =
      r * (r / 2 - ((a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2)) / 4) := by
    have : r * m * (d1 * a1 + d2 * a2) = (r * m * d1) * a1 + (r * m * d2) * a2 := by grind
    rw [this, d1e, d2e]
    grind
  have Bd : r * m * (d1 * b1 + d2 * b2) =
      r * (-(r / 2) - ((a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2)) / 4) := by
    have : r * m * (d1 * b1 + d2 * b2) = (r * m * d1) * b1 + (r * m * d2) * b2 := by grind
    rw [this, d1e, d2e]
    grind
  rw [A1, B1]
  generalize u1 * a1 + u2 * a2 = au at Au ⊢
  generalize u1 * b1 + u2 * b2 = bu at Bu ⊢
  generalize d1 * a1 + d2 * a2 = ad at Ad ⊢
  generalize d1 * b1 + d2 * b2 = bd at Bd ⊢
  generalize (a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2) = S at m2 Au Bu Ad Bd
  have Au' : m * au = r / 2 + S / 4 := cancel hr (by grind)
  have Bu' : m * bu = -(r / 2) + S / 4 := cancel hr (by grind)
  have Ad' : m * ad = r / 2 - S / 4 := cancel hr (by grind)
  have Bd' : m * bd = -(r / 2) - S / 4 := cancel hr (by grind)
  clear hab hc hu c1e c2e u1e u2e d1e d2e r2 A1 B1 Au Bu Ad Bd hr
  apply cancel hm
  have key : m * (1 - ((1 - r / 2) / 2 * ((1 - ad) / 2) + (1 + r / 2) / 2 * ((1 - au) / 2) +
      ((1 - -(r / 2)) / 2 * ((1 + bd) / 2) + (1 + -(r / 2)) / 2 * ((1 + bu) / 2)))) =
      -(1 / 4) * ((1 - r / 2) * (m * bu - m * ad) + (1 + r / 2) * (m * bd - m * au)) := by
    grind
  rw [key, Au', Bu', Ad', Bd']
  grind

/-- Per `|a| = |b|` due quadrature adattive raggiungono il limite collettivo,
quando le direzioni sono razionali: `r = |a − b|` e `m = √(1 + |a + b|²/4)`.
La prima direzione è `(a − b)/r`; la seconda è `((a − b) ± r (a + b)/2)/(r m)`
con il segno del primo esito. -/
theorem adaptive_two (g z w : Gauss) (hz : normSq z = 1) (hw : normSq w = 1)
    (r m : Rat) (hr : 0 < r) (hm : 0 < m) (first up down : Quadrature)
    (h1 : CollectiveMeasurements.scale r first.1 = g * z - g * w)
    (h2 : CollectiveMeasurements.scale (r * m) up.1 =
      g * z - g * w + CollectiveMeasurements.scale (r / 2) (g * z + g * w))
    (h3 : CollectiveMeasurements.scale (r * m) down.1 =
      g * z - g * w - CollectiveMeasurements.scale (r / 2) (g * z + g * w)) :
    let choose : List Bool → Quadrature := fun h =>
      if h == [] then first else if h == [true] then up else down
    let W := AdaptivePhase.risk choose g z w
      (fun h => h == [false, false] || h == [true, false]) 2 [] 1 1
    1 - W = r * m / 2 ∧
      16 * ((1 - W) * (1 - W)) =
        normSq (g * z - g * w) * (4 + normSq (g * z + g * w)) := by
  intro choose W
  have hab : normSq (g * z) = normSq (g * w) := by simp only [normSq_mul, hz, hw]
  have e : 1 - W = r * m / 2 ∧ r * r = normSq (g * z - g * w) ∧
      4 * (m * m) = 4 + normSq (g * z + g * w) := by
    simp only [W, choose, AdaptivePhase.risk, mean, coin]
    generalize g * z = a at *
    generalize g * w = b at *
    obtain ⟨c, hc⟩ := first
    obtain ⟨u, hu⟩ := up
    obtain ⟨d, hd⟩ := down
    have k := adaptive_algebra a.re a.im b.re b.im c.re c.im u.re u.im d.re d.im r m hr hm
      (by simpa [normSq] using hab) (by simpa [normSq] using hc) (by simpa [normSq] using hu)
      (by simpa [CollectiveMeasurements.scale] using congrArg Gauss.re h1)
      (by simpa [CollectiveMeasurements.scale] using congrArg Gauss.im h1)
      (by simpa [CollectiveMeasurements.scale] using congrArg Gauss.re h2)
      (by simpa [CollectiveMeasurements.scale] using congrArg Gauss.im h2)
      (by simpa [CollectiveMeasurements.scale] using congrArg Gauss.re h3)
      (by simpa [CollectiveMeasurements.scale] using congrArg Gauss.im h3)
    simp [normSq, Gauss.conj] at k ⊢
    grind
  obtain ⟨e1, e2, e3⟩ := e
  refine ⟨e1, ?_⟩
  rw [e1, ← e2]
  grind

/-- Uguaglianza fra ottimo adattivo e ottimo collettivo su due copie: sotto
le stesse ipotesi nessun effetto collettivo fa meglio della strategia
adattiva di `adaptive_two`. -/
theorem adaptive_optimal_two (g z w : Gauss) (hz : normSq z = 1) (hw : normSq w = 1)
    (r m : Rat) (hr : 0 < r) (hm : 0 < m) (first up down : Quadrature)
    (h1 : CollectiveMeasurements.scale r first.1 = g * z - g * w)
    (h2 : CollectiveMeasurements.scale (r * m) up.1 =
      g * z - g * w + CollectiveMeasurements.scale (r / 2) (g * z + g * w))
    (h3 : CollectiveMeasurements.scale (r * m) down.1 =
      g * z - g * w - CollectiveMeasurements.scale (r / 2) (g * z + g * w))
    (E : CollectiveMeasurements.Mat) (hE : CollectiveMeasurements.Effect E) :
    let choose : List Bool → Quadrature := fun h =>
      if h == [] then first else if h == [true] then up else down
    AdaptivePhase.risk choose g z w
        (fun h => h == [false, false] || h == [true, false]) 2 [] 1 1 ≤
      CollectiveMeasurements.errorSum2 (CollectiveMeasurements.pair (g * z))
        (CollectiveMeasurements.pair (g * w)) E := by
  intro choose
  obtain ⟨e1, e2⟩ := adaptive_two g z w hz hw r m hr hm first up down h1 h2 h3
  have c := CollectiveMeasurements.collective_two (g * z) (g * w)
    (by simp only [normSq_mul, hz, hw]) E hE
  change 1 - AdaptivePhase.risk choose g z w _ 2 [] 1 1 = _ at e1
  change 16 * ((1 - AdaptivePhase.risk choose g z w _ 2 [] 1 1) *
    (1 - AdaptivePhase.risk choose g z w _ 2 [] 1 1)) = _ at e2
  change 16 * ((1 - CollectiveMeasurements.errorSum2 _ _ E) * _) ≤ _ at c
  rw [e1] at e2
  have rm : 0 ≤ r * m / 2 := by
    have := Rat.mul_pos hr hm
    grind
  generalize normSq (g * z - g * w) * (4 + normSq (g * z + g * w)) = N at e2 c
  generalize CollectiveMeasurements.errorSum2 (CollectiveMeasurements.pair (g * z))
    (CollectiveMeasurements.pair (g * w)) E = WE at c ⊢
  generalize AdaptivePhase.risk choose g z w
    (fun h => h == [false, false] || h == [true, false]) 2 [] 1 1 = WA at e1 ⊢
  clear h1 h2 h3 hE hz hw hr hm choose
  have := le_of_sq (a := 1 - WE) rm (by grind)
  grind

/-! ### La strategia adattiva è una misura collettiva -/

section Product
open Universe.CollectiveMeasurements (Mat)

/-- Somma di tutti gli elementi, qualunque sia la decisione. -/
def allM : List (Mat × Bool) → Mat
  | [] => zeroM
  | p :: L => addM p.1 (allM L)

theorem merge_all (L : List (Mat × Bool)) :
    addM (mergeM L true) (mergeM L false) = allM L := by
  induction L with
  | nil => funext i j; simp [mergeM, total, addM, zeroM, allM]; exact Gauss.add_zero 0
  | cons p L ih =>
    obtain ⟨E, d⟩ := p
    funext i j
    have := congrFun (congrFun ih i) j
    cases d <;> simp [mergeM, total, addM, allM] at this ⊢ <;> rw [← this] <;>
      ext <;> simp <;> grind

/-- Esito `o` della quadratura `c`: il vettore `(1, ±c)`. -/
def qvec (c : Gauss) (o : Bool) : Gauss := if o then c else -c

/-- Esiti `o₁`, `o₂` di due quadrature, una per copia. -/
def prodVec (c1 c2 : Gauss) (o1 o2 : Bool) : CollectiveMeasurements.Vec :=
  CollectiveMeasurements.vec 1 (qvec c2 o2) (qvec c1 o1) (qvec c1 o1 * qvec c2 o2)

/-- Due quadrature adattive come misura a quattro esiti su due copie:
`first`, poi `up` o `down` secondo l'esito; `rule` decide per `a`. -/
def adaptivePovm (first up down : Gauss) (rule : Bool → Bool → Bool) : List (Mat × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)].map fun o =>
    (CollectiveMeasurements.proj (prodVec first (if o.1 then up else down) o.1 o.2) 4,
      rule o.1 o.2)

private theorem fin4 (P : Fin 4 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  intro i
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3

theorem adaptive_povm (first up down : Quadrature) (rule : Bool → Bool → Bool) :
    PovmM (adaptivePovm first.1 up.1 down.1 rule) := by
  obtain ⟨c, hc⟩ := first
  obtain ⟨u, hu⟩ := up
  obtain ⟨d, hd⟩ := down
  constructor
  · intro p hp v
    simp only [adaptivePovm, List.mem_map] at hp
    obtain ⟨o, -, rfl⟩ := hp
    rw [CollectiveMeasurements.proj_form]
    have := normSq_nonneg (CollectiveMeasurements.dot
      (prodVec c (if o.1 then u else d) o.1 o.2) v)
    grind
  · rw [merge_all]
    simp only [normSq] at hc hu hd
    funext i j
    revert j
    revert i
    refine fin4 _ ?_ ?_ ?_ ?_ <;> refine fin4 _ ?_ ?_ ?_ ?_ <;> ext <;>
      simp [adaptivePovm, allM, addM, zeroM, oneM, CollectiveMeasurements.proj, prodVec,
        qvec, CollectiveMeasurements.vec, Gauss.conj] <;> grind

/-- Probabilità di un esito prodotto su due copie indipendenti. -/
theorem product_accept (c1 c2 a : Gauss) (h1 : normSq c1 = 1) (h2 : normSq c2 = 1)
    (o1 o2 : Bool) :
    CollectiveMeasurements.tr (CollectiveMeasurements.pair a)
        (CollectiveMeasurements.proj (prodVec c1 c2 o1 o2) 4) =
      coin (c1.conj * a).re o1 * coin (c2.conj * a).re o2 := by
  simp only [normSq] at h1 h2
  cases o1 <;> cases o2 <;>
    simp [CollectiveMeasurements.tr, CollectiveMeasurements.pair, CollectiveMeasurements.kron,
      CollectiveMeasurements.qubit, CollectiveMeasurements.half, CollectiveMeasurements.sum4,
      CollectiveMeasurements.proj, prodVec, qvec, CollectiveMeasurements.vec, coin,
      Gauss.conj] <;> grind

/-- La strategia adattiva con la regola «decide `a` se il secondo esito è
`+1`» ha la stessa somma di errori della sua misura a quattro esiti. -/
theorem adaptive_povm_error (first up down : Quadrature) (g z w : Gauss) :
    let choose : List Bool → Quadrature := fun h =>
      if h == [] then first else if h == [true] then up else down
    povmErrorM (CollectiveMeasurements.pair (g * z)) (CollectiveMeasurements.pair (g * w))
        (adaptivePovm first.1 up.1 down.1 fun _ o => o) =
      AdaptivePhase.risk choose g z w
        (fun h => h == [false, false] || h == [true, false]) 2 [] 1 1 := by
  obtain ⟨c, hc⟩ := first
  obtain ⟨u, hu⟩ := up
  obtain ⟨d, hd⟩ := down
  simp [povmErrorM, adaptivePovm, wsum, product_accept, hc, hu, hd, AdaptivePhase.risk, mean]
  grind

/-- Su due copie di uguale modulo l'ottimo collettivo è raggiunto da una
misura adattiva, quando le direzioni sono razionali: il suo effetto è un
effetto collettivo, vale `W = 1 − r m / 2` e nessun altro effetto fa meglio. -/
theorem adaptive_joint_two (g z w : Gauss) (hz : normSq z = 1) (hw : normSq w = 1)
    (r m : Rat) (hr : 0 < r) (hm : 0 < m) (first up down : Quadrature)
    (h1 : CollectiveMeasurements.scale r first.1 = g * z - g * w)
    (h2 : CollectiveMeasurements.scale (r * m) up.1 =
      g * z - g * w + CollectiveMeasurements.scale (r / 2) (g * z + g * w))
    (h3 : CollectiveMeasurements.scale (r * m) down.1 =
      g * z - g * w - CollectiveMeasurements.scale (r / 2) (g * z + g * w)) :
    let E := mergeM (adaptivePovm first.1 up.1 down.1 fun _ o => o) true
    let W := CollectiveMeasurements.errorSum2 (CollectiveMeasurements.pair (g * z))
      (CollectiveMeasurements.pair (g * w))
    CollectiveMeasurements.Effect E ∧ W E = 1 - r * m / 2 ∧
      ∀ E', CollectiveMeasurements.Effect E' → W E ≤ W E' := by
  intro E W
  have hL := adaptive_povm first up down fun _ o => o
  have e : W E = AdaptivePhase.risk
      (fun h => if h == [] then first else if h == [true] then up else down) g z w
      (fun h => h == [false, false] || h == [true, false]) 2 [] 1 1 := by
    rw [← adaptive_povm_error]
    exact (povmM_error _ _ (pair_trace _) _ hL).symm
  have t := (adaptive_two g z w hz hw r m hr hm first up down h1 h2 h3).1
  refine ⟨povmM_effect _ hL, ?_, fun E' hE' => ?_⟩
  · rw [e]
    change 1 - AdaptivePhase.risk _ g z w _ 2 [] 1 1 = _ at t
    grind
  · rw [e]
    exact adaptive_optimal_two g z w hz hw r m hr hm first up down h1 h2 h3 E' hE'

end Product

/-! ## Modulo qualunque: il limite telescopico -/

theorem contr_copy_form (a : Gauss) (n : Nat) (E : Op) (u v : Vec) :
    form n (contr (copy a) E) u v =
      ⟨1 / 2, 0⟩ * form (n + 1) E (cons (fun s => if s then a else 1) u)
          (cons (fun s => if s then a else 1) v) +
        ⟨(1 - normSq a) / 2, 0⟩ * form (n + 1) E (cons (fun s => if s then 1 else 0) u)
          (cons (fun s => if s then 1 else 0) v) := by
  simp only [form_contr, form_succ, tail_cons, form_scale, sum2]
  ext <;> simp [copy, half, Gauss.conj, normSq] <;> grind

theorem contr_compl (a : Gauss) (E : Op) :
    contr (copy a) (compl E) = compl (contr (copy a) E) := by
  funext i j
  by_cases h : i = j <;> simp [contr, sum2, compl, one, copy, h] <;> ext <;> simp <;> grind

/-- Contrarre la prima copia con `ρ_a` manda effetti in effetti. -/
theorem contr_effect (a : Gauss) (h : normSq a ≤ 1) (n : Nat) (E : Op)
    (hE : Effect (n + 1) E) : Effect n (contr (copy a) E) := by
  have p (G : Op) (hG : ∀ v, 0 ≤ (form (n + 1) G v v).re) (v : Vec) :
      0 ≤ (form n (contr (copy a) G) v v).re := by
    have h1 := hG (cons (fun s => if s then a else 1) v)
    have h2 := Rat.mul_nonneg (show 0 ≤ (1 - normSq a) / 2 by grind)
      (hG (cons (fun s => if s then 1 else 0) v))
    rw [contr_copy_form]
    simp
    grind
  refine ⟨p E hE.nonneg, fun v => ?_⟩
  have c := p (compl E) (fun v => compl_nonneg hE v) v
  rw [contr_compl, compl_form] at c
  grind

/-- Stesso stato su ogni etichetta. -/
theorem copy_good (b : Gauss) (h : normSq b ≤ 1) : Good (fun _ _ => copy b) := by
  have e : (fun _ _ => copy b) = kraus (1 / 2) ((1 - normSq b) / 2)
      (fun _ s => if s then b else 1) (fun _ s => if s then 1 else 0) := by
    funext α β s t
    cases s <;> cases t <;> ext <;> simp [kraus, copy, half, Gauss.conj, normSq] <;> grind
  rw [e]
  exact kraus_good _ _ _ _ (by decide +kernel) (by grind)

/-- I blocchi della prima copia, pesati con `|m⟩⟨m|`. -/
def slice (m : Bool → Gauss) (E : Op) : Blk := fun β α i j =>
  ((m β).conj * m α) * E (β :: i) (α :: j)

theorem slice_pos (n : Nat) (m : Bool → Gauss) (E : Op)
    (h : ∀ v, 0 ≤ (form (n + 1) E v v).re) : Pos n (slice m E) := by
  intro v
  have t (β α : Bool) : slice m E β α = fun i j => ((m β).conj * m α) * sub E β α i j := rfl
  have c (y : Bool → Gauss) (w : Bool → Vec) (s : Bool) :
      tail (fun l => match l with | [] => 0 | x :: l' => y x * w x l') s =
        fun l => y s * w s l := rfl
  have e : bform n (slice m E) v =
      form (n + 1) E (fun l => match l with | [] => 0 | x :: l' => m x * v x l')
        (fun l => match l with | [] => 0 | x :: l' => m x * v x l') := by
    simp only [bform, t, sum2, form_smul, form_succ, c, form_scale]
  rw [e]
  exact h _

/-- I quattro blocchi contratti con `ρ_b^{⊗n}` formano una matrice non negativa. -/
theorem slice_quad (b : Gauss) (hb : normSq b ≤ 1) (n : Nat) (E : Op)
    (h : ∀ v, 0 ≤ (form (n + 1) E v v).re) (s t : Gauss) :
    0 ≤ normSq s * (trn (copy b) n (sub E false false)).re +
      normSq t * (trn (copy b) n (sub E true true)).re +
      (s.conj * t * (trn (copy b) n (sub E false true) +
        (trn (copy b) n (sub E true false)).conj)).re := by
  have p := phi_nonneg _ (copy_good b hb) n (slice (fun x => if x then t else s) E)
    (slice_pos n _ E h)
  have e (β α : Bool) : slice (fun x => if x then t else s) E β α =
      fun i j => (((if β then t else s : Gauss)).conj * (if α then t else s)) *
        sub E β α i j := rfl
  simp only [phi, sum2, e, trn_smul] at p
  simp [normSq, Gauss.conj] at p ⊢
  grind

theorem sub_compl (E : Op) (β α : Bool) :
    sub (compl E) β α =
      fun i j => (if β = α then one i j else zeroOp i j) + (-1) * sub E β α i j := by
  funext i j
  cases β <;> cases α <;> simp [sub, compl, one, zeroOp]

private theorem telescope (D x y : Rat) (n : Nat) (D0 : 0 ≤ D) (hx : 4 * (x * x) ≤ D)
    (hy : 4 * (y * y) ≤ n * n * D) :
    4 * ((y + x) * (y + x)) ≤ ((n + 1 : Nat) : Rat) * ((n + 1 : Nat) : Rat) * D := by
  have n0 : 0 ≤ (n : Rat) := Rat.natCast_nonneg
  rw [Rat.natCast_add]
  have m := mul_le (sq_nonneg x) (sq_nonneg y) (show x * x ≤ D / 4 by grind)
    (show y * y ≤ n * n * D / 4 by grind)
  have c0 : 0 ≤ (n : Rat) * D / 4 := by
    have := Rat.mul_nonneg n0 D0
    grind
  have cross : x * y ≤ (n : Rat) * D / 4 := by
    apply le_of_sq c0
    grind
  have one : ((1 : Nat) : Rat) = 1 := rfl
  rw [one]
  grind

/-- Il passo: sostituire lo stato della prima copia costa al più `|a − b| / 2`. -/
theorem swap_first (a b : Gauss) (hb : normSq b ≤ 1) (n : Nat) (E : Op)
    (hE : Effect (n + 1) E) :
    let x := (trn (copy b) n (contr (copy a) E)).re - (trn (copy b) n (contr (copy b) E)).re
    4 * (x * x) ≤ normSq (a - b) := by
  intro x
  have q1 := psd2 _ _ _ (slice_quad b hb n E hE.nonneg)
  have q2 := psd2 _ _ _ (slice_quad b hb n (compl E) (fun v => compl_nonneg hE v))
  simp only [sub_compl, trn_add, trn_smul] at q2
  have z : trn (copy b) n (fun i j => zeroOp i j) = 0 := trn_zero _ n
  have o : trn (copy b) n (fun i j => one i j) = ⟨1, 0⟩ := by
    have := trn_one _ 0 (copy_tr b) n
    rw [survival_zero] at this
    exact this
  simp [z, o] at q2
  have e : x = ((half (a - b).conj * trn (copy b) n (sub E true false)).re +
      (half (a - b) * trn (copy b) n (sub E false true)).re) := by
    have c (R : M2) : contr R E = fun i j =>
        (R false false * sub E false false i j + R false true * sub E true false i j) +
          (R true false * sub E false true i j + R true true * sub E true true i j) := rfl
    simp only [x, c, trn_add, trn_smul]
    simp [copy, half, Gauss.conj]
    grind
  rw [e]
  generalize trn (copy b) n (sub E false false) = T00 at q1 q2
  generalize trn (copy b) n (sub E true true) = T11 at q1 q2
  generalize trn (copy b) n (sub E false true) = T01 at q1 q2 ⊢
  generalize trn (copy b) n (sub E true false) = T10 at q1 q2 ⊢
  simp [normSq, Gauss.conj, half] at q1 q2 ⊢
  obtain ⟨P0, Q0, l⟩ := q1
  obtain ⟨P1, Q1, r⟩ := q2
  have qt := quarter T00.re T11.re (((T01.re + T10.re) * (T01.re + T10.re) +
    (T01.im - T10.im) * (T01.im - T10.im)) / 4) P0 (by grind) Q0 (by grind) (by grind)
    (by grind)
  have cs := sq_nonneg ((a.re - b.re) * (T01.im - T10.im) + (a.im - b.im) * (T01.re + T10.re))
  have n0 : 0 ≤ (a.re - b.re) * (a.re - b.re) + (a.im - b.im) * (a.im - b.im) :=
    Rat.add_nonneg (sq_nonneg _) (sq_nonneg _)
  have m := Rat.mul_nonneg n0 (show 0 ≤ 1 - ((T01.re + T10.re) * (T01.re + T10.re) +
    (T01.im - T10.im) * (T01.im - T10.im)) by grind)
  grind

/-- `n` copie, modulo qualunque, effetto congiunto qualunque:
`1 − W ≤ n |a − b| / 2`, al quadrato. -/
theorem joint_linear (a b : Gauss) (ha : normSq a ≤ 1) (hb : normSq b ≤ 1)
    (n : Nat) (E : Op) (hE : Effect n E) :
    let W := errorSum a b n E
    4 * ((1 - W) * (1 - W)) ≤ n * n * normSq (a - b) := by
  intro W
  have e : 1 - W = accept a n E - accept b n E := by simp only [W, errorSum]; grind
  rw [e]
  clear e W
  induction n generalizing E with
  | zero => simp [accept, trn]; grind
  | succ n ih =>
    have y := ih (contr (copy a) E) (contr_effect a ha n E hE)
    have x := swap_first a b hb n E hE
    have t := telescope (normSq (a - b)) _ _ n (normSq_nonneg _) x y
    simp only [accept, trn] at y t ⊢
    grind

/-! ## Accordo con le due copie di `CollectiveMeasurements` -/

section Bridge
open Universe.CollectiveMeasurements (Mat)

def idx : Bool → Bool → Fin 4
  | false, false => 0
  | false, true => 1
  | true, false => 2
  | true, true => 3

/-- Una matrice `4 × 4` come operatore su due copie: l'indice è `2 · primo + secondo`. -/
def ofMat (E : Mat) : Op
  | [s1, s2], [t1, t2] => E (idx s1 s2) (idx t1 t2)
  | _, _ => 0

def toVec (v : Vec) : CollectiveMeasurements.Vec :=
  CollectiveMeasurements.vec (v [false, false]) (v [false, true]) (v [true, false])
    (v [true, true])

theorem ofMat_form (E : Mat) (v : Vec) :
    form 2 (ofMat E) v v = CollectiveMeasurements.form E (toVec v) (toVec v) := by
  simp [form, sumN, sum2, ofMat, idx, toVec, CollectiveMeasurements.form,
    CollectiveMeasurements.dot, CollectiveMeasurements.apply, CollectiveMeasurements.sum4,
    CollectiveMeasurements.vec]
  ext <;> simp <;> grind

theorem ofMat_effect (E : Mat) (hE : CollectiveMeasurements.Effect E) :
    Effect 2 (ofMat E) := by
  have n (v : Vec) : norm2 2 v = CollectiveMeasurements.norm2 (toVec v) := by
    simp [norm2, sumN, sum2, toVec, CollectiveMeasurements.norm2,
      CollectiveMeasurements.dot, CollectiveMeasurements.sum4, CollectiveMeasurements.vec]
    grind
  refine ⟨fun v => ?_, fun v => ?_⟩
  · rw [ofMat_form]; exact hE.nonneg _
  · rw [ofMat_form, n]; exact hE.le_one _

theorem ofMat_error (a b : Gauss) (E : Mat) :
    errorSum a b 2 (ofMat E) =
      CollectiveMeasurements.errorSum2 (CollectiveMeasurements.pair a)
        (CollectiveMeasurements.pair b) E := by
  simp [errorSum, accept, trn, contr, sum2, ofMat, idx, copy, half,
    CollectiveMeasurements.errorSum2, CollectiveMeasurements.tr, CollectiveMeasurements.pair,
    CollectiveMeasurements.kron, CollectiveMeasurements.qubit, CollectiveMeasurements.half,
    CollectiveMeasurements.sum4, Gauss.conj]
  grind

end Bridge

/-! ## Punti di controllo -/

instance : DecidablePred PosH := fun E => by unfold PosH; infer_instance

/-- Quattro esiti su una copia: metà del tempo Y, metà X. -/
def fourOutcomes : List (Herm × Bool) :=
  [(⟨1 / 4, 1 / 4, 0, -(1 / 4)⟩, true), (⟨1 / 4, 1 / 4, 0, 1 / 4⟩, false),
    (⟨1 / 4, 1 / 4, 1 / 4, 0⟩, true), (⟨1 / 4, 1 / 4, -(1 / 4), 0⟩, false)]

theorem fourOutcomes_povm : PovmH fourOutcomes :=
  ⟨by decide +kernel, by apply Herm.ext <;> decide +kernel⟩

/-- `a = (3 + i)/4`, `b = (3 − i)/4`: la misura a quattro esiti dà `W = 7/8`,
sopra l'ottimo `3/4` di `single_attained`. -/
theorem povm_point :
    let a : Gauss := ⟨3/4, 1/4⟩
    let b : Gauss := ⟨3/4, -1/4⟩
    let W := povmErrorH a b fourOutcomes
    W = 7/8 ∧ 4 * ((1 - W) * (1 - W)) < normSq (a - b) := by
  decide +kernel

theorem sumN_conj (n : Nat) (f : Index → Gauss) :
    (sumN n f).conj = sumN n fun l => (f l).conj := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [sumN, sum2, ← ih]
    ext <;> simp [Gauss.conj] <;> grind

/-- `c |x⟩⟨x|`. -/
def rank1 (c : Rat) (x : Vec) : Op := fun i j => ⟨c, 0⟩ * (x i * (x j).conj)

theorem rank1_form (n : Nat) (c : Rat) (x u v : Vec) :
    form n (rank1 c x) u v =
      ⟨c, 0⟩ * ((sumN n fun i => (u i).conj * x i) * (sumN n fun j => (x j).conj * v j)) := by
  have inner (i : Index) : sumN n (fun j => (u i).conj * (rank1 c x i j * v j)) =
      (⟨c, 0⟩ * ((u i).conj * x i)) * sumN n (fun j => (x j).conj * v j) := by
    rw [← sumN_mul]
    congr 1; funext j
    simp only [rank1]
    ext <;> simp <;> grind
  simp only [form, inner]
  generalize sumN n (fun j => (x j).conj * v j) = S
  have outer : (fun i => (⟨c, 0⟩ * ((u i).conj * x i)) * S) =
      fun i => (S * ⟨c, 0⟩) * ((u i).conj * x i) := by
    funext i
    ext <;> simp <;> grind
  rw [outer, sumN_mul]
  ext <;> simp <;> grind

/-- Un multiplo non negativo di un proiettore di rango uno è non negativo. -/
theorem rank1_nonneg (n : Nat) (c : Rat) (x : Vec) (hc : 0 ≤ c) (v : Vec) :
    0 ≤ (form n (rank1 c x) v v).re := by
  have e : (sumN n fun i => (v i).conj * x i) = (sumN n fun j => (x j).conj * v j).conj := by
    rw [sumN_conj]
    congr 1; funext j
    ext <;> simp [Gauss.conj] <;> grind
  rw [rank1_form, e]
  generalize sumN n (fun j => (x j).conj * v j) = D
  have := Rat.mul_nonneg hc (normSq_nonneg D)
  simp [normSq, Gauss.conj] at this ⊢
  grind

/-- Vettore prodotto nella base X: `true` è l'esito `+1`. -/
def xvec : List Bool → Vec
  | [], [] => 1
  | o :: os, s :: l => (if s && !o then -1 else 1) * xvec os l
  | _, _ => 0

/-- X su ognuna di tre copie, poi voto a maggioranza. -/
def vote : List (Op × Bool) :=
  [[true, true, true], [true, true, false], [true, false, true], [false, true, true],
    [true, false, false], [false, true, false], [false, false, true],
    [false, false, false]].map fun o => (rank1 (1 / 8) (xvec o), decide (2 ≤ o.count true))

private theorem len3 (i : Index) (h : i.length = 3) : ∃ a b c, i = [a, b, c] := by
  match i, h with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

theorem vote_povm : Povm 3 vote := by
  constructor
  · intro p hp v
    simp only [vote, List.mem_map] at hp
    obtain ⟨o, -, rfl⟩ := hp
    exact rank1_nonneg 3 _ _ (by decide +kernel) v
  · intro i j hi hj
    obtain ⟨s1, s2, s3, rfl⟩ := len3 i hi
    obtain ⟨t1, t2, t3, rfl⟩ := len3 j hj
    cases s1 <;> cases s2 <;> cases s3 <;> cases t1 <;> cases t2 <;> cases t3 <;>
      decide +kernel

/-- Tre copie antipodali, `a = 3/5`, `b = −3/5`: il voto a maggioranza dà
`1 − W = 99/125`. Supera `3/5`, che è il limite con una e con due copie, e
resta sotto il limite `1 − (1 − κ)³`. -/
theorem three_copies_point :
    let a : Gauss := ⟨3/5, 0⟩
    let W := povmError a (-a) 3 vote
    W = 26/125 ∧ normSq a < (1 - W) * (1 - W) ∧
      (1 - W) * (1 - W) < 1 - survival (normSq (a - -a) / 4) 3 := by
  decide +kernel

/-- Modulo diverso su due copie, `a = 1`, `b = 0`, effetto `|++⟩⟨++|`: il
limite lineare in `n` è falso, quello telescopico vale. -/
theorem linear_point :
    let W := errorSum 1 0 2 (ofMat CollectiveMeasurements.bothPlus)
    W = 1/4 ∧ 2 * normSq ((1 : Gauss) - 0) < 4 * ((1 - W) * (1 - W)) ∧
      4 * ((1 - W) * (1 - W)) ≤ 2 * 2 * normSq ((1 : Gauss) - 0) := by
  decide +kernel

/-- `a, b = 5/12 ± i/2`: la strategia adattiva di `adaptive_two` dà `W = 11/24`
e nessun effetto collettivo su due copie fa meglio. -/
theorem adaptive_two_point :
    let first : Quadrature := ⟨Gauss.i, by decide +kernel⟩
    let up : Quadrature := ⟨⟨5/13, 12/13⟩, by decide +kernel⟩
    let down : Quadrature := ⟨⟨-5/13, 12/13⟩, by decide +kernel⟩
    let gain : Gauss := ⟨5/12, 1/2⟩
    let w : Gauss := ⟨-11/61, -60/61⟩
    let choose : List Bool → Quadrature := fun h =>
      if h == [] then first else if h == [true] then up else down
    AdaptivePhase.risk choose gain 1 w
        (fun h => h == [false, false] || h == [true, false]) 2 [] 1 1 = 11/24 ∧
      ∀ E, CollectiveMeasurements.Effect E →
        11/24 ≤ CollectiveMeasurements.errorSum2 (CollectiveMeasurements.pair ⟨5/12, 1/2⟩)
          (CollectiveMeasurements.pair ⟨5/12, -1/2⟩) E := by
  intro first up down gain w choose
  have v : AdaptivePhase.risk choose gain 1 w
      (fun h => h == [false, false] || h == [true, false]) 2 [] 1 1 = 11/24 := by
    decide +kernel
  refine ⟨v, fun E hE => ?_⟩
  have h := adaptive_optimal_two gain 1 w (by decide +kernel) (by decide +kernel) 1 (13/12)
    (by decide +kernel) (by decide +kernel) first up down (by decide +kernel)
    (by decide +kernel) (by decide +kernel) E hE
  have ea : gain * 1 = ⟨5/12, 1/2⟩ := by decide +kernel
  have eb : gain * w = ⟨5/12, -1/2⟩ := by decide +kernel
  rw [ea, eb] at h
  exact v ▸ h

end Universe.CollectiveCopies
