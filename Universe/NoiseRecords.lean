/-
Rumore su più registri, smorzamento d'ampiezza, rumore durante l'interazione.

Più qubit. Un operatore su un registro di qubit è una matrice `Reg` a indici
parola (`List Bool`). `sites E n` applica il canale `E` a ciascuno dei primi
`n` qubit; `tensor` e `power` sono il prodotto tensoriale. Per un canale
omogeneo (`Homog`) il canale prodotto agisce fattore per fattore
(`sites_tensor`, `sites_power`). Ne segue `independent_flips`: la diagonale
della matrice densità di `n` copie dopo `n` bit flip indipendenti è
`NoiseChannels.flipLaw`, che là era una definizione. `flips_reading` è la
riduzione generale: la lettura dopo i flip dipende solo dalla diagonale di
partenza, attraverso il nucleo classico `flipKernel`.

Recupero su più registri. `gainN` è `tr(C U†)` su `n` qubit e fattorizza sui
prodotti (`gain_tensor`). La porta `X⊗…⊗X` recupera tutto dopo i bit flip
(`flipped_recovery`); un solo registro lasciato senza porta azzera la
coerenza (`one_lost_record`). Phase flip, depolarizzante e smorzamento
attenuano di `(1 − 2p)ⁿ`, `(1 − q)ⁿ`, `sⁿ`.

Smorzamento d'ampiezza. `damp s` ha parametro razionale `s`, con `γ = 1 − s²`:
operatori di Kraus `diag(1, s)` e `|0⟩⟨1|` con peso `γ`, senza radici.
Conserva la traccia e la positività, non è unitale. La lettura è
asimmetrica (`damp_copy_laws`). Il tetto giusto è l'affinità al quadrato,
`V² ≤ 1 − s²` (`damp_ceiling`), più stretto di quello del decodificatore,
`(1 − s²)(1 + s²)` (`damp_decoder_ceiling`), e raggiunto con l'ambiente
accessibile (`damp_sharp`). Con `n` registri `V² ≤ (1 − s²)ⁿ`.

Durante l'interazione. Un bit flip sul sistema fra due scritture lascia i
due registri in disaccordo con probabilità `p` (`interaction_flip`,
`records_disagree`); dopo le due scritture non li tocca (`late_flip`).
-/
import Universe.NoiseChannels

namespace Universe.NoiseRecords

open Universe.Ring Universe.NoiseChannels
open Universe.JointReaders hiding gain
open Universe.RationalRecovery (Col inner signal)
open Universe.Recoverability (total total_congr total_zero total_mul total_add)
open Universe.LocalRecovery (normSq normSq_nonneg normSq_mul)
open Universe.DecoderRobustness (mix wrongMass error_ceiling)
open Universe.ReaderIndependence (words)
open Universe.FiniteIdentifiability (run Quadrature)

/-! Operatori su un registro di più qubit. -/

/-- Operatore su un registro di qubit: righe e colonne sono parole. -/
abbrev Reg := List Bool → List Bool → Gauss

/-- Il resto del registro, fissati gli indici del primo qubit. -/
def rest (M : Reg) (a b : Bool) : Reg := fun rs cs => M (a :: rs) (b :: cs)

/-- Il primo qubit, fissati gli indici del resto. -/
def slice (M : Reg) (rs cs : List Bool) : Op := fun a b => M (a :: rs) (b :: cs)

/-- Un canale su un qubit, applicato al primo qubit del registro. -/
def onHead (E : Op → Op) (M : Reg) : Reg
  | a :: rs, b :: cs => E (slice M rs cs) a b
  | _, _ => 0

/-- Una mappa sul resto del registro, con il primo qubit intatto. -/
def onTail (F : Reg → Reg) (M : Reg) : Reg
  | a :: rs, b :: cs => F (rest M a b) rs cs
  | _, _ => 0

/-- Il canale `E`, indipendente, su ciascuno dei primi `n` qubit. -/
def sites (E : Op → Op) : Nat → Reg → Reg
  | 0, M => M
  | n + 1, M => onHead E (onTail (sites E n) M)

/-- Registro senza qubit. -/
def unit : Reg
  | [], [] => 1
  | _, _ => 0

/-- `A ⊗ B`, con `A` sul primo qubit. -/
def tensor (A : Op) (B : Reg) : Reg
  | a :: rs, b :: cs => A a b * B rs cs
  | _, _ => 0

/-- `A ⊗ … ⊗ A`, `n` fattori. -/
def power (A : Op) : Nat → Reg
  | 0 => unit
  | n + 1 => tensor A (power A n)

/-- Un canale che commuta con la moltiplicazione per uno scalare. -/
def Homog (E : Op → Op) : Prop :=
  ∀ (k : Gauss) (M : Op), E (fun r c => k * M r c) = fun r c => k * E M r c

theorem bit_flip_homog (p : Rat) : Homog (bitFlip p) := by
  intro k M
  funext r c
  rw [bit_flip_entry, bit_flip_entry]
  ext <;> simp [real] <;> grind

theorem phase_flip_homog (p : Rat) : Homog (phaseFlip p) := by
  intro k M
  funext r c
  rw [phase_flip_entry, phase_flip_entry]
  cases r <;> cases c <;> simp [real] <;> ext <;> simp <;> grind

theorem depolarize_homog (q : Rat) : Homog (depolarize q) := by
  intro k M
  funext r c
  rw [depolarize_entry, depolarize_entry]
  cases r <;> cases c <;> simp [real, tr] <;> ext <;> simp <;> grind

theorem sites_smul {E : Op → Op} (hE : Homog E) (n : Nat) (k : Gauss) (M : Reg) :
    sites E n (fun r c => k * M r c) = fun r c => k * sites E n M r c := by
  induction n generalizing M with
  | zero => rfl
  | succ n ih =>
    funext r c
    cases r with
    | nil => exact (Gauss.mul_zero k).symm
    | cons a rs =>
      cases c with
      | nil => exact (Gauss.mul_zero k).symm
      | cons b cs =>
        have e : slice (onTail (sites E n) (fun r c => k * M r c)) rs cs =
            fun a b => k * slice (onTail (sites E n) M) rs cs a b := by
          funext a b
          exact congrFun (congrFun (ih (rest M a b)) rs) cs
        change E (slice (onTail (sites E n) (fun r c => k * M r c)) rs cs) a b =
          k * E (slice (onTail (sites E n) M) rs cs) a b
        rw [e, hE]

/-- Il canale prodotto agisce fattore per fattore su un operatore prodotto. -/
theorem sites_tensor {E : Op → Op} (hE : Homog E) (n : Nat) (A : Op) (B : Reg) :
    sites E (n + 1) (tensor A B) = tensor (E A) (sites E n B) := by
  funext r c
  cases r with
  | nil => rfl
  | cons a rs =>
    cases c with
    | nil => rfl
    | cons b cs =>
      have e : slice (onTail (sites E n) (tensor A B)) rs cs =
          fun a b => sites E n B rs cs * A a b := by
        funext a b
        change sites E n (fun rs cs => A a b * B rs cs) rs cs = _
        rw [sites_smul hE, Gauss.mul_comm]
      change E (slice (onTail (sites E n) (tensor A B)) rs cs) a b = E A a b * sites E n B rs cs
      rw [e, hE, Gauss.mul_comm]

theorem sites_power {E : Op → Op} (hE : Homog E) (n : Nat) (A : Op) :
    sites E n (power A n) = power (E A) n := by
  induction n with
  | zero => rfl
  | succ n ih => change sites E (n + 1) (tensor A (power A n)) = _; rw [sites_tensor hE, ih]; rfl

/-! Lettura di più registri dopo flip indipendenti. -/

/-- Legge di lettura nella base computazionale: la diagonale. -/
def diag (M : Reg) (w : List Bool) : Rat := (M w w).re

/-- Stato di `n` registri copia nel ramo `b`. -/
def copies (b : Bool) (n : Nat) : Reg := power (copy b) n

/-- Blocco fuori diagonale fra i due rami, su `n` registri copia. -/
def crosses (n : Nat) : Reg := power cross n

/-- Flip classico indipendente sui primi `n` bit di una legge. -/
def flipKernel (p : Rat) : Nat → (List Bool → Rat) → List Bool → Rat
  | 0, L, w => L w
  | _ + 1, _, [] => 0
  | n + 1, L, x :: w =>
    mix p (flipKernel p n (fun v => L (x :: v)) w) (flipKernel p n (fun v => L ((!x) :: v)) w)

/-- Riduzione al caso classico: la lettura dopo `n` bit flip indipendenti
dipende solo dalla diagonale di partenza, ed è il flip classico. Per ogni
operatore, anche non diagonale. -/
theorem flips_reading (p : Rat) (n : Nat) (M : Reg) (w : List Bool) :
    diag (sites (bitFlip p) n M) w = flipKernel p n (diag M) w := by
  induction n generalizing M w with
  | zero => rfl
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons x w =>
      have h1 := ih (rest M x x) w
      have h2 := ih (rest M (!x) (!x)) w
      have e : flipKernel p (n + 1) (diag M) (x :: w) =
          mix p (diag (sites (bitFlip p) n (rest M x x)) w)
            (diag (sites (bitFlip p) n (rest M (!x) (!x))) w) := by
        rw [h1, h2]; rfl
      rw [e]
      change (bitFlip p (slice (onTail (sites (bitFlip p) n) M) w w) x x).re = _
      rw [bit_flip_entry]
      simp [diag, mix, real, slice, onTail]
      grind

private theorem sites_zero (p : Rat) (n : Nat) (M : Reg) (h : ∀ r c, M r c = 0) (r c : List Bool) :
    sites (bitFlip p) n M r c = 0 := by
  induction n generalizing M r c with
  | zero => exact h r c
  | succ n ih =>
    cases r with
    | nil => rfl
    | cons a rs =>
      cases c with
      | nil => rfl
      | cons b cs =>
        change bitFlip p (slice (onTail (sites (bitFlip p) n) M) rs cs) a b = 0
        rw [bit_flip_entry]
        change real (1 - p) * sites (bitFlip p) n (rest M a b) rs cs +
          real p * sites (bitFlip p) n (rest M (!a) (!b)) rs cs = 0
        rw [ih (rest M a b) (fun r c => h _ _), ih (rest M (!a) (!b)) (fun r c => h _ _)]
        ext <;> simp <;> grind

/-- I bit flip indipendenti mandano operatori diagonali in operatori
diagonali. -/
theorem flips_diagonal (p : Rat) (n : Nat) (M : Reg) (h : ∀ r c, r ≠ c → M r c = 0)
    (r c : List Bool) (hrc : r ≠ c) : sites (bitFlip p) n M r c = 0 := by
  induction n generalizing M r c with
  | zero => exact h r c hrc
  | succ n ih =>
    cases r with
    | nil => rfl
    | cons a rs =>
      cases c with
      | nil => rfl
      | cons b cs =>
        change bitFlip p (slice (onTail (sites (bitFlip p) n) M) rs cs) a b = 0
        rw [bit_flip_entry]
        change real (1 - p) * sites (bitFlip p) n (rest M a b) rs cs +
          real p * sites (bitFlip p) n (rest M (!a) (!b)) rs cs = 0
        by_cases hab : a = b
        · subst hab
          have ne : rs ≠ cs := fun k => hrc (by rw [k])
          rw [ih (rest M a a) (fun r c k => h _ _ (by simpa using k)) rs cs ne,
            ih (rest M (!a) (!a)) (fun r c k => h _ _ (by simpa using k)) rs cs ne]
          ext <;> simp <;> grind
        · rw [sites_zero p n (rest M a b) (fun r c => h _ _ (by simp [hab])),
            sites_zero p n (rest M (!a) (!b)) (fun r c => h _ _ (by simp [hab]))]
          ext <;> simp <;> grind

private theorem real_mul (a b : Rat) : real a * real b = real (a * b) := by
  ext <;> simp [real] <;> grind

/-- Diagonale di una potenza tensoriale con diagonale reale: legge prodotto. -/
theorem power_reading (A : Op) (f : Bool → Rat) (h : ∀ x, A x x = real (f x)) (n : Nat)
    (w : List Bool) :
    power A n w w = real (run (fun _ : Unit => f) (List.replicate n ()) w) := by
  induction n generalizing w with
  | zero => cases w <;> rfl
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons x w =>
      change A x x * power A n w w = real (f x * run (fun _ : Unit => f) (List.replicate n ()) w)
      rw [h, ih, real_mul]

/-- Fuori diagonale una potenza tensoriale di un operatore diagonale è zero. -/
theorem power_diagonal (A : Op) (h0 : A false true = 0) (h1 : A true false = 0) (n : Nat)
    (r c : List Bool) (hrc : r ≠ c) : power A n r c = 0 := by
  induction n generalizing r c with
  | zero =>
    cases r with
    | nil =>
      cases c with
      | nil => exact absurd rfl hrc
      | cons b cs => rfl
    | cons a rs => rfl
  | succ n ih =>
    cases r with
    | nil => rfl
    | cons a rs =>
      cases c with
      | nil => rfl
      | cons b cs =>
        change A a b * power A n rs cs = 0
        by_cases hab : a = b
        · subst hab
          rw [ih rs cs (fun k => hrc (by rw [k])), Gauss.mul_zero]
        · have z : A a b = 0 := by
            cases a <;> cases b <;> first | exact absurd rfl hab | assumption
          rw [z, Gauss.zero_mul]

private theorem flip_coin (p : Rat) (b x : Bool) :
    bitFlip p (copy b) x x = real (flipCoin p b x) := by
  rw [bit_flip_entry]
  cases b <;> cases x <;> simp [copy, outer, ket, real, flipCoin, Gauss.conj] <;>
    ext <;> simp <;> grind

/-- La matrice densità di `n` copie del ramo `b`, dopo un bit flip
indipendente su ciascun qubit, ha per diagonale `flipLaw p b n`. -/
theorem independent_flips (p : Rat) (b : Bool) (n : Nat) (w : List Bool) :
    diag (sites (bitFlip p) n (copies b n)) w = flipLaw p b n w := by
  unfold diag copies
  rw [sites_power (bit_flip_homog p), power_reading _ _ (flip_coin p b)]
  rfl

/-- La stessa matrice, elemento per elemento: è diagonale. -/
theorem flipped_copies (p : Rat) (b : Bool) (n : Nat) (r c : List Bool) :
    sites (bitFlip p) n (copies b n) r c = if r = c then real (flipLaw p b n r) else 0 := by
  unfold copies
  rw [sites_power (bit_flip_homog p)]
  split
  · next h => subst h; exact power_reading _ _ (flip_coin p b) n r
  · next h =>
    refine power_diagonal _ ?_ ?_ n r c h <;> rw [bit_flip_entry] <;> cases b <;>
      simp [copy, outer, ket, real, Gauss.conj] <;> ext <;> simp <;> grind

/-- Il flip classico della legge di `n` copie è la legge prodotto. -/
theorem kernel_copies (p : Rat) (b : Bool) (n : Nat) (w : List Bool) :
    flipKernel p n (diag (copies b n)) w = flipLaw p b n w := by
  rw [← flips_reading, independent_flips]

/-- Il tetto prodotto di `NoiseChannels.independent_ceiling`, con le leggi
lette sulla matrice densità di `n` qubit. -/
theorem flipped_ceiling (p : Rat) (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : Nat) (G : List Bool → Gauss)
    (hg : ∀ w, normSq (G w) ≤ diag (sites (bitFlip p) n (copies false n)) w *
      diag (sites (bitFlip p) n (copies true n)) w) :
    normSq (total (words [false, true] n) G) ≤ (4 * (p * (1 - p))) ^ n := by
  refine independent_ceiling p h0 h1 n G fun w => ?_
  have h := hg w
  rwa [independent_flips, independent_flips] at h

/-! Il recupero su più registri. -/

/-- `tr(C U†)` su `n` qubit. -/
def gainN (n : Nat) (U C : Reg) : Gauss :=
  total (words [false, true] n) fun r => total (words [false, true] n) fun c =>
    C r c * (U r c).conj

/-- Prodotto tensoriale di una lista di porte su un qubit. -/
def gates : List Op → Reg
  | [] => unit
  | V :: Vs => tensor V (gates Vs)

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
  | cons i s ih =>
    change f (g i) + total (s.map g) f = f (g i) + total s fun i => f (g i)
    rw [ih]

private theorem total_words (n : Nat) (f : List Bool → Gauss) :
    total (words [false, true] (n + 1)) f =
      total (words [false, true] n) (fun w => f (false :: w)) +
        total (words [false, true] n) (fun w => f (true :: w)) := by
  change total ((words [false, true] n).map (false :: ·) ++
    ((words [false, true] n).map (true :: ·) ++ [])) f = _
  rw [total_append, total_append, total_map, total_map]
  change _ + (_ + 0) = _
  rw [Gauss.add_zero]

private theorem block (n : Nat) (U C : Reg) (k h : Gauss) :
    (total (words [false, true] n) fun r => total (words [false, true] n) fun c =>
      k * C r c * (h * U r c).conj) = k * h.conj * gainN n U C := by
  unfold gainN
  rw [← total_mul]
  apply total_congr
  intro r _
  rw [← total_mul]
  apply total_congr
  intro c _
  ext <;> simp [Gauss.conj] <;> grind

/-- Il guadagno di una porta prodotto su un blocco prodotto fattorizza. -/
theorem gain_tensor (n : Nat) (V B : Op) (U C : Reg) :
    gainN (n + 1) (tensor V U) (tensor B C) = gain V B * gainN n U C := by
  have e : gainN (n + 1) (tensor V U) (tensor B C) =
      (B false false * (V false false).conj * gainN n U C +
        B false true * (V false true).conj * gainN n U C) +
      (B true false * (V true false).conj * gainN n U C +
        B true true * (V true true).conj * gainN n U C) := by
    rw [← block, ← block, ← block, ← block, ← total_add, ← total_add]
    unfold gainN
    rw [total_words]
    simp only [total_words, tensor]
  rw [e]
  ext <;> simp [gain, tr, mul, dag, Gauss.conj] <;> grind

theorem gain_unit : gainN 0 unit unit = 1 := by decide +kernel

/-- Se ogni fattore ha guadagno reale `c`, `n` fattori hanno guadagno `cⁿ`. -/
theorem gain_power (V B : Op) (c : Rat) (h : gain V B = real c) (n : Nat) :
    gainN n (power V n) (power B n) = real (c ^ n) := by
  induction n with
  | zero => rw [Rat.pow_zero]; exact gain_unit
  | succ n ih =>
    change gainN (n + 1) (tensor V (power V n)) (tensor B (power B n)) = _
    rw [gain_tensor, ih, h, real_mul, Rat.pow_succ, Rat.mul_comm]

/-- Dopo `n` bit flip indipendenti la porta `X⊗…⊗X` recupera tutta la
coerenza: guadagno 1, il massimo possibile. -/
theorem flipped_recovery (p : Rat) (n : Nat) :
    gainN n (power pauliX n) (sites (bitFlip p) n (crosses n)) = 1 := by
  unfold crosses
  rw [sites_power (bit_flip_homog p)]
  induction n with
  | zero => exact gain_unit
  | succ n ih =>
    change gainN (n + 1) (tensor pauliX (power pauliX n))
      (tensor (bitFlip p cross) (power (bitFlip p cross) n)) = 1
    rw [gain_tensor, ih, (copy_recovery p).1, Gauss.mul_one]

/-- Basta un registro senza porta, cioè non accessibile, per azzerare la
coerenza, qualunque porta agisca sugli altri. -/
theorem one_lost_record (p : Rat) (Vs : List Op) (h : identity ∈ Vs) :
    gainN Vs.length (gates Vs) (sites (bitFlip p) Vs.length (crosses Vs.length)) = 0 := by
  unfold crosses
  rw [sites_power (bit_flip_homog p)]
  induction Vs with
  | nil => simp at h
  | cons V Vs ih =>
    change gainN (Vs.length + 1) (tensor V (gates Vs))
      (tensor (bitFlip p cross) (power (bitFlip p cross) Vs.length)) = 0
    rw [gain_tensor]
    rcases List.mem_cons.mp h with k | k
    · have z : gain identity (bitFlip p cross) = 0 := by
        simp only [gain, tr, mul, dag, bit_flip_entry, real, identity, cross, outer, ket]
        ext <;> simp [Gauss.conj] <;> grind
      rw [← k, z, Gauss.zero_mul]
    · rw [ih k, Gauss.mul_zero]

/-- Con `n` phase flip indipendenti la porta `X⊗…⊗X` recupera `(1 − 2p)ⁿ`. -/
theorem dephased_recovery (p : Rat) (n : Nat) :
    gainN n (power pauliX n) (sites (phaseFlip p) n (crosses n)) = real ((1 - 2 * p) ^ n) := by
  unfold crosses
  rw [sites_power (phase_flip_homog p)]
  exact gain_power _ _ _ (copy_recovery p).2.1 n

/-- Con `n` canali depolarizzanti indipendenti: `(1 − q)ⁿ`. -/
theorem depolarized_recovery (q : Rat) (n : Nat) :
    gainN n (power pauliX n) (sites (depolarize q) n (crosses n)) = real ((1 - q) ^ n) := by
  unfold crosses
  rw [sites_power (depolarize_homog q)]
  exact gain_power _ _ _ (copy_recovery q).2.2 n

/-! Smorzamento d'ampiezza: un canale non unitale. -/

/-- `diag(1, s)`: l'operatore di Kraus senza decadimento. -/
def keep (s : Rat) : Op := fun r c => if r = c then (if r then real s else 1) else 0

/-- Smorzamento d'ampiezza con `γ = 1 − s²`: `K ρ K† + γ L ρ L†`, con
`K = diag(1, s)` e `L = |0⟩⟨1|`. L'operatore di Kraus usuale è `√γ L`. -/
def damp (s : Rat) (M : Op) : Op :=
  fun r c => conj (keep s) M r c + real (1 - s * s) * conj cross M r c

theorem damp_entry (s : Rat) (M : Op) :
    damp s M false false = M false false + real (1 - s * s) * M true true ∧
    damp s M false true = real s * M false true ∧
    damp s M true false = real s * M true false ∧
    damp s M true true = real (s * s) * M true true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [damp, conj, mul, dag, keep, cross, outer, ket, real, Gauss.conj] <;>
    ext <;> simp <;> grind

/-- Completezza: `K†K + γ L†L = 1`. -/
theorem damp_complete (s : Rat) (r c : Bool) :
    mul (dag (keep s)) (keep s) r c + real (1 - s * s) * mul (dag cross) cross r c =
      identity r c := by
  cases r <;> cases c <;>
    simp [mul, dag, keep, cross, outer, ket, real, identity, Gauss.conj] <;>
    ext <;> simp <;> grind

theorem damp_trace (s : Rat) (M : Op) : tr (damp s M) = tr M := by
  have h := damp_entry s M
  simp only [tr, h.1, h.2.2.2, real]
  ext <;> simp <;> grind

theorem damp_homog (s : Rat) : Homog (damp s) := by
  intro k M
  have h := damp_entry s M
  have h' := damp_entry s (fun r c => k * M r c)
  funext r c
  cases r <;> cases c <;> simp only [h.1, h.2.1, h.2.2.1, h.2.2.2, h'.1, h'.2.1, h'.2.2.1,
    h'.2.2.2, real] <;> ext <;> simp <;> grind

/-- Il canale non è unitale: manda l'identità in `diag(2 − s², s²)`. -/
theorem damp_identity (s : Rat) :
    damp s identity false false = real (2 - s * s) ∧
    damp s identity true true = real (s * s) ∧
    damp s identity false true = 0 ∧ damp s identity true false = 0 := by
  have h := damp_entry s identity
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [h.1, h.2.1, h.2.2.1, h.2.2.2, real, identity] <;> ext <;> simp <;> grind

theorem damp_not_unital (s : Rat) (hs : s * s ≠ 1) : damp s identity ≠ identity := by
  intro k
  have e := congrArg Gauss.re (congrFun (congrFun k true) true)
  rw [(damp_identity s).2.1] at e
  exact hs e

/-- I canali di Pauli sono invece unitali. -/
theorem pauli_unital (p : Rat) :
    bitFlip p identity = identity ∧ phaseFlip p identity = identity ∧
    depolarize p identity = identity := by
  refine ⟨?_, ?_, ?_⟩ <;> funext r c
  · rw [bit_flip_entry]; cases r <;> cases c <;> simp [identity, real] <;> ext <;> simp <;> grind
  · rw [phase_flip_entry]; cases r <;> cases c <;> simp [identity] <;> exact Gauss.mul_zero _
  · rw [depolarize_entry]
    cases r <;> cases c <;> simp [identity, real, tr] <;> ext <;> simp <;> grind

/-- Stato positivo di un qubit: hermitiano, diagonale non negativa,
determinante non negativo. -/
def Positive (M : Op) : Prop :=
  (M false false).im = 0 ∧ (M true true).im = 0 ∧ M true false = (M false true).conj ∧
  0 ≤ (M false false).re ∧ 0 ≤ (M true true).re ∧
  normSq (M false true) ≤ (M false false).re * (M true true).re

/-- Lo smorzamento conserva la positività, per `s² ≤ 1`. -/
theorem damp_positive (s : Rat) (hs : s * s ≤ 1) (M : Op) (h : Positive M) :
    Positive (damp s M) := by
  obtain ⟨i0, i1, herm, a0, d0, det⟩ := h
  have e := damp_entry s M
  have g0 : 0 ≤ 1 - s * s := by grind
  have ss := sq_nonneg s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e.1]; simp [real, i0, i1]; grind
  · rw [e.2.2.2]; simp [real, i1]; grind
  · rw [e.2.1, e.2.2.1, herm]; ext <;> simp [real, Gauss.conj] <;> grind
  · rw [e.1]
    have := Rat.mul_nonneg g0 d0
    simp [real, i1]; grind
  · rw [e.2.2.2]
    have := Rat.mul_nonneg ss d0
    simp [real, i1]; grind
  · rw [e.1, e.2.1, e.2.2.2, normSq_mul]
    have k1 := Rat.mul_le_mul_of_nonneg_left det ss
    have k2 := Rat.mul_nonneg (Rat.mul_nonneg g0 ss) (sq_nonneg (M true true).re)
    simp [normSq, real, i1] at k1 ⊢
    grind

/-- Lettura dopo lo smorzamento: la popolazione di `|1⟩` decade verso `|0⟩`. -/
theorem damp_reading (s : Rat) (M : Op) :
    law (damp s M) false = law M false + (1 - s * s) * law M true ∧
    law (damp s M) true = s * s * law M true := by
  have e := damp_entry s M
  simp [law, e.1, e.2.2.2, real]
  grind

/-- Leggi del registro copia dopo lo smorzamento: asimmetriche. -/
theorem damp_copy_laws (s : Rat) :
    law (damp s (copy false)) false = 1 ∧ law (damp s (copy false)) true = 0 ∧
    law (damp s (copy true)) false = 1 - s * s ∧ law (damp s (copy true)) true = s * s := by
  have a := damp_reading s (copy false)
  have b := damp_reading s (copy true)
  rw [a.1, a.2, b.1, b.2]
  simp [law, copy, outer, ket, Gauss.conj]
  grind

/-- Il lettore che crede al registro sbaglia solo nel ramo 1, con
probabilità `γ`: a priori uguali l'errore è `γ/2`. -/
theorem damp_error (s : Rat) :
    wrongMass [false, true] (law (damp s (copy false))) (law (damp s (copy true))) id =
      1 - s * s := by
  have h := damp_copy_laws s
  simp [wrongMass, sum, h.2.1, h.2.2.1]
  grind

/-- Tetto esatto dopo lo smorzamento del registro: `V² ≤ γ = 1 − s²`, che è
l'affinità al quadrato delle due leggi. -/
theorem damp_ceiling (s : Rat) (G : Bool → Gauss)
    (hg : ∀ x, normSq (G x) ≤ law (damp s (copy false)) x * law (damp s (copy true)) x) :
    normSq (total [false, true] G) ≤ 1 - s * s := by
  have h := damp_copy_laws s
  have a := hg false
  have b := hg true
  rw [h.1, h.2.2.1] at a
  rw [h.2.1, h.2.2.2] at b
  have z : G true = 0 := Universe.LocalRecovery.normSq_eq_zero (by
    have := normSq_nonneg (G true)
    grind)
  have t : total [false, true] G = G false := by
    change G false + (G true + 0) = G false
    rw [z]; ext <;> simp <;> grind
  rw [t]
  grind

/-- Il teorema sui decodificatori si applica, con errore `γ/2`, ma dà un
tetto più largo: `(1 − s²)(1 + s²)`. -/
theorem damp_decoder_ceiling (s : Rat) (hs : s * s ≤ 1) (G : Bool → Gauss)
    (hg : ∀ x, normSq (G x) ≤ law (damp s (copy false)) x * law (damp s (copy true)) x) :
    normSq (total [false, true] G) ≤ (1 - s * s) * (1 + s * s) := by
  have h := damp_copy_laws s
  have ss := sq_nonneg s
  have k := error_ceiling [false, true] _ _ id G ?_ ?_ ?_ ?_ (fun x _ => hg x)
    ((1 - s * s) / 2) (by grind) (by rw [damp_error]; grind)
  · grind
  · intro x; cases x
    · rw [h.1]; decide +kernel
    · rw [h.2.1]; decide +kernel
  · intro x; cases x
    · rw [h.2.2.1]; grind
    · rw [h.2.2.2]; exact ss
  · simp [sum, h.1, h.2.1]; grind
  · simp [sum, h.2.2.1, h.2.2.2]; grind

/-- La lettura smorzata non è un mescolamento simmetrico: a `s = 3/5` il
ramo 0 chiederebbe `δ = 0` e il ramo 1 `δ = 16/25`. -/
theorem damp_not_mixing (δ : Rat) :
    ¬ (law (damp (3/5) (copy false)) false =
        mix δ (law (copy false) false) (law (copy true) false) ∧
      law (damp (3/5) (copy true)) false =
        mix δ (law (copy true) false) (law (copy false) false)) := by
  have h := damp_copy_laws (3/5)
  rw [h.1, h.2.2.1]
  simp [law, copy, outer, ket, Gauss.conj, mix]
  grind

/-- Su un blocco senza diagonale, come quello della copia, lo smorzamento
moltiplica per `s` il guadagno di ogni porta. -/
theorem damp_gain (s : Rat) (U C : Op) (h0 : C false false = 0) (h1 : C true true = 0) :
    gain U (damp s C) = real s * gain U C := by
  have e := damp_entry s C
  simp only [gain, tr, mul, dag, e.1, e.2.1, e.2.2.1, e.2.2.2, real, h0, h1]
  ext <;> simp [Gauss.conj] <;> grind

/-- Con il registro accessibile la porta X recupera `s`. -/
theorem damp_recovery (s : Rat) : gain pauliX (damp s cross) = real s := by
  rw [damp_gain s _ _ cross_shape.1 cross_shape.2.1, copy_gain.1, Gauss.mul_one]

/-- Con `n` registri smorzati la porta `X⊗…⊗X` recupera `sⁿ`. -/
theorem damped_recovery (s : Rat) (n : Nat) :
    gainN n (power pauliX n) (sites (damp s) n (crosses n)) = real (s ^ n) := by
  unfold crosses
  rw [sites_power (damp_homog s)]
  exact gain_power _ _ _ (damp_recovery s) n

/-! L'ambiente dello smorzamento. -/

/-- Ramo 0: registro `|0⟩`, ambiente `|0⟩`. Indice esterno: esito del
registro; colonna: stato dell'ambiente. -/
def dampU (x : Fin 2) : Col 2 := fun j => if x.val = 0 ∧ j.val = 0 then 1 else 0

/-- Ramo 1: `s |1⟩|0⟩ + t |0⟩|1⟩`, con `s² + t² = 1`. -/
def dampV (s t : Rat) (x : Fin 2) : Col 2 := fun j =>
  if x.val = 0 then (if j.val = 0 then 0 else ⟨t, 0⟩) else (if j.val = 0 then ⟨s, 0⟩ else 0)

private theorem ip (x y : Col 2) :
    inner x y = (x 0).conj * y 0 + ((x 1).conj * y 1 + 0) := rfl

private theorem sig (s t : Fin 2 → Col 2) :
    signal s t = inner (s 0) (t 0) + (inner (s 1) (t 1) + 0) := rfl

/-- Tracciato l'ambiente, i tre blocchi del registro sono quelli dello
smorzamento sulla copia. -/
theorem purified_damp (s t : Rat) (h : s * s + t * t = 1) :
    reducedBlock dampU dampU = damp s (copy false) ∧
    reducedBlock (dampV s t) (dampV s t) = damp s (copy true) ∧
    reducedBlock dampU (dampV s t) = damp s cross := by
  have e : t * t = 1 - s * s := by grind
  have a := damp_entry s (copy false)
  have b := damp_entry s (copy true)
  have c := damp_entry s cross
  refine ⟨?_, ?_, ?_⟩ <;> funext r c <;> cases r <;> cases c <;>
    simp only [a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2.1, b.2.2.1, b.2.2.2, c.1, c.2.1, c.2.2.1,
      c.2.2.2] <;>
    simp [reducedBlock, ip, idx, dampU, dampV, copy, cross, outer, ket, real, Gauss.conj] <;>
    ext <;> simp [e] <;> grind

/-- Con l'ambiente accessibile e il registro intatto, scambiare i due stati
dell'ambiente dà guadagno `t`. -/
theorem purified_damp_gain (s t : Rat) :
    signal dampU (NoiseChannels.swap ∘ dampV s t) = real t := by
  rw [sig]
  simp only [Function.comp, ip]
  simp [dampU, dampV, NoiseChannels.swap, real, Gauss.conj]
  ext <;> simp <;> grind

/-- Il tetto `1 − s²` di `damp_ceiling` è raggiunto da una porta unitaria
sull'ambiente del rumore. -/
theorem damp_sharp (s t : Rat) (h : s * s + t * t = 1) :
    normSq (signal dampU (NoiseChannels.swap ∘ dampV s t)) = 1 - s * s := by
  rw [purified_damp_gain]
  simp [normSq, real]
  grind

/-! Più registri smorzati. -/

def dampCoin (s : Rat) (b x : Bool) : Rat :=
  if b then (if x then s * s else 1 - s * s) else (if x then 0 else 1)

/-- Legge di `n` copie del ramo `b`, ognuna con il suo smorzamento. -/
def dampLaw (s : Rat) (b : Bool) (n : Nat) : List Bool → Rat :=
  run (fun _ : Unit => dampCoin s b) (List.replicate n ())

private theorem damp_coin (s : Rat) (b x : Bool) :
    damp s (copy b) x x = real (dampCoin s b x) := by
  have e := damp_entry s (copy b)
  cases b <;> cases x <;> simp only [e.1, e.2.2.2] <;>
    simp [copy, outer, ket, real, dampCoin, Gauss.conj] <;> ext <;> simp <;> grind

/-- La matrice densità di `n` copie, smorzate una per una, ha per
diagonale la legge prodotto `dampLaw`. -/
theorem independent_damping (s : Rat) (b : Bool) (n : Nat) (w : List Bool) :
    diag (sites (damp s) n (copies b n)) w = dampLaw s b n w := by
  unfold diag copies
  rw [sites_power (damp_homog s), power_reading _ _ (damp_coin s b)]
  rfl

private theorem damp_law_off (s : Rat) (n : Nat) (w : List Bool)
    (h : w ≠ List.replicate n false) : dampLaw s false n w = 0 := by
  unfold dampLaw
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => exact absurd rfl h
    | cons x w => rfl
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons x w =>
      simp only [List.replicate_succ, run]
      cases x with
      | true => simp [dampCoin]
      | false =>
        rw [ih w (fun k => h (by rw [k, List.replicate_succ])), Rat.mul_zero]

private theorem damp_law_point (s : Rat) (n : Nat) :
    dampLaw s false n (List.replicate n false) = 1 ∧
    dampLaw s true n (List.replicate n false) = (1 - s * s) ^ n := by
  unfold dampLaw
  induction n with
  | zero => exact ⟨rfl, by rw [Rat.pow_zero]; rfl⟩
  | succ n ih =>
    simp only [List.replicate_succ, run]
    rw [ih.1, ih.2, Rat.pow_succ]
    simp [dampCoin]
    grind

private theorem total_point (n : Nat) (G : List Bool → Gauss)
    (h : ∀ w, w ≠ List.replicate n false → G w = 0) :
    total (words [false, true] n) G = G (List.replicate n false) := by
  induction n generalizing G with
  | zero => exact Gauss.add_zero _
  | succ n ih =>
    have z : total (words [false, true] n) (fun w => G (true :: w)) = 0 :=
      total_zero _ _ (fun w _ => h _ (by simp [List.replicate_succ]))
    rw [total_words, z, ih (fun w => G (false :: w))
      (fun w hw => h _ (by simpa [List.replicate_succ] using hw)), Gauss.add_zero]
    rfl

/-- `n` registri copia smorzati e non accessibili: `V² ≤ (1 − s²)ⁿ`. Le due
leggi si sovrappongono solo sulla parola di tutti zeri. -/
theorem damped_ceiling (s : Rat) (n : Nat) (G : List Bool → Gauss)
    (hg : ∀ w, normSq (G w) ≤ diag (sites (damp s) n (copies false n)) w *
      diag (sites (damp s) n (copies true n)) w) :
    normSq (total (words [false, true] n) G) ≤ (1 - s * s) ^ n := by
  have z : ∀ w, w ≠ List.replicate n false → G w = 0 := by
    intro w hw
    have k := hg w
    rw [independent_damping, independent_damping, damp_law_off s n w hw, Rat.zero_mul] at k
    exact Universe.LocalRecovery.normSq_eq_zero (by
      have := normSq_nonneg (G w)
      grind)
  have k := hg (List.replicate n false)
  rw [independent_damping, independent_damping, (damp_law_point s n).1,
    (damp_law_point s n).2, Rat.one_mul] at k
  rwa [total_point n G z]

/-! Smorzamento del qubit di sistema. -/

/-- Lo smorzamento moltiplica la coerenza per `s`. -/
theorem damp_coherence (s : Rat) (M : Op) :
    damp s M false true = real s * M false true := (damp_entry s M).2.1

private theorem scaled_norm (g : Gauss) (s : Rat) :
    normSq (real s * g) = s * s * normSq g := by
  rw [normSq_mul]
  simp [normSq, real]
  grind

/-- Limite necessario sui campioni con smorzamento noto del sistema: `V²`
diventa `s² V² = (1 − γ) V²`. -/
theorem damped_samples (choose : List Bool → Quadrature) (g z w : Gauss) (s T : Rat)
    (hs : s * s ≤ 1) (hT : normSq g ≤ T) (hg : normSq g ≤ 1)
    (hz : normSq z = 1) (hw : normSq w = 1) (guess : List Bool → Bool) (n : Nat) :
    let W := Universe.AdaptivePhase.risk choose (real s * g) z w guess n [] 1 1
    4 * ((1 - W) * (1 - W)) ≤ n * (s * s * T * normSq (z - w)) := by
  have s0 := sq_nonneg s
  have a := Rat.mul_le_mul_of_nonneg_left hT s0
  have b := Rat.mul_le_mul_of_nonneg_left hg s0
  exact Universe.AdaptivePhase.adaptive_samples choose _ z w _
    (by rw [scaled_norm]; exact a) (by rw [scaled_norm]; grind) hz hw guess n

/-- Rischio esatto dello stimatore calibrato sul guadagno smorzato. -/
theorem damped_risk (g z : Gauss) (s : Rat) (n : Nat) (hs : s ≠ 0)
    (hg : normSq g ≠ 0) (hn : (n : Rat) ≠ 0) (hz : normSq z = 1) :
    let g' := real s * g
    sum (Universe.ReaderIndependence.pairs (Universe.PhaseEstimator.outcomes n)
        (Universe.PhaseEstimator.outcomes n)) (fun o =>
      Universe.PhaseEstimator.joint (g' * z).re (g' * z).im n o *
        normSq (Universe.PhaseEstimator.estimate g' n o - z)) =
      (2 - s * s * normSq g) / ((n : Rat) * (s * s * normSq g)) := by
  intro g'
  have e : normSq g' = s * s * normSq g := scaled_norm g s
  have ne : normSq g' ≠ 0 := by
    rw [e]
    intro k
    rcases Rat.mul_eq_zero.mp k with k | k
    · rcases Rat.mul_eq_zero.mp k with k | k <;> exact hs k
    · exact hg k
  rw [← e]
  exact Universe.PhaseEstimator.phase_risk g' z n ne hn hz

/-! Rumore durante l'interazione. -/

/-- CNOT dal sistema (primo qubit) al primo registro. -/
def cnotFirst : List Bool → List Bool
  | s :: a :: w => s :: (a ^^ s) :: w
  | w => w

/-- CNOT dal sistema al secondo registro. -/
def cnotSecond : List Bool → List Bool
  | s :: a :: b :: w => s :: a :: (b ^^ s) :: w
  | w => w

/-- Coniugazione con una permutazione involutiva della base. -/
def permute (π : List Bool → List Bool) (M : Reg) : Reg := fun r c => M (π r) (π c)

/-- Sistema nello stato `A`, due registri vuoti. -/
def start (A : Op) : Reg := tensor A (tensor (copy false) (tensor (copy false) unit))

/-- Prima scrittura, bit flip sul sistema, seconda scrittura. -/
def during (p : Rat) (A : Op) : Reg :=
  permute cnotSecond (onHead (bitFlip p) (permute cnotFirst (start A)))

/-- Le due scritture, poi il bit flip sul sistema. -/
def late (p : Rat) (A : Op) : Reg :=
  onHead (bitFlip p) (permute cnotSecond (permute cnotFirst (start A)))

/-- Legge congiunta di sistema e registri con il flip fra le due
scritture: il primo registro porta il ramo `a`, il secondo segue il
sistema dopo il flip. -/
theorem interaction_flip (p : Rat) (A : Op) (s a b : Bool) :
    during p A [s, a, b] [s, a, b] = if s = b then real (flipCoin p a b) * A a a else 0 := by
  cases s <;> cases a <;> cases b <;>
    simp [during, permute, onHead, slice, bit_flip_entry, cnotFirst, cnotSecond, start, tensor,
      unit, copy, outer, ket, flipCoin, real, Gauss.conj] <;>
    ext <;> simp <;> grind

/-- I due registri sono in disaccordo con probabilità `p`. -/
theorem records_disagree (p : Rat) (A : Op) :
    during p A [false, false, true] [false, false, true] +
      during p A [true, false, true] [true, false, true] +
      during p A [false, true, false] [false, true, false] +
      during p A [true, true, false] [true, true, false] = real p * tr A := by
  simp only [interaction_flip, flipCoin, tr]
  ext <;> simp <;> grind

/-- Se il flip arriva dopo le due scritture i registri sono sempre
d'accordo; sbaglia solo il sistema. -/
theorem late_flip (p : Rat) (A : Op) (s a b : Bool) :
    late p A [s, a, b] [s, a, b] = if a = b then real (flipCoin p a s) * A a a else 0 := by
  cases s <;> cases a <;> cases b <;>
    simp [late, permute, onHead, slice, bit_flip_entry, cnotFirst, cnotSecond, start, tensor,
      unit, copy, outer, ket, flipCoin, real, Gauss.conj] <;>
    ext <;> simp <;> grind

/-! Punti di regressione. -/

/-- Due registri, `p = 1/10` e `p = 1/5`: la diagonale della matrice densità
di due qubit, calcolata dal canale, e il guadagno della porta `X ⊗ X`. -/
theorem flip_points :
    diag (sites (bitFlip (1/10)) 2 (copies false 2)) [false, true] = 9/100 ∧
    diag (sites (bitFlip (1/10)) 2 (copies true 2)) [false, true] = 9/100 ∧
    diag (sites (bitFlip (1/5)) 2 (copies false 2)) [false, true] = 4/25 ∧
    diag (sites (bitFlip (1/5)) 2 (copies false 2)) [true, true] = 1/25 ∧
    gainN 2 (power pauliX 2) (sites (bitFlip (1/5)) 2 (crosses 2)) = 1 ∧
    gainN 2 (power pauliX 2) (sites (phaseFlip (1/5)) 2 (crosses 2)) = real (9/25) := by
  decide +kernel

/-- Smorzamento a `s = 3/5` (`γ = 16/25`) e `s = 4/5` (`γ = 9/25`): leggi,
tetto esatto, tetto del decodificatore, guadagno con registro accessibile. -/
theorem damp_points :
    (law (damp (3/5) (copy true)) false = 16/25 ∧ law (damp (3/5) (copy true)) true = 9/25 ∧
      law (damp (4/5) (copy true)) false = 9/25 ∧ law (damp (4/5) (copy true)) true = 16/25) ∧
    ((1 - (3/5 : Rat) * (3/5)) * (1 + (3/5) * (3/5)) = 544/625 ∧
      (1 - (4/5 : Rat) * (4/5)) * (1 + (4/5) * (4/5)) = 369/625) ∧
    (normSq (signal dampU (NoiseChannels.swap ∘ dampV (3/5) (4/5))) = 16/25 ∧
      normSq (signal dampU (NoiseChannels.swap ∘ dampV (4/5) (3/5))) = 9/25) ∧
    (normSq (gain pauliX (damp (3/5) cross)) = 9/25 ∧
      normSq (gain pauliX (damp (4/5) cross)) = 16/25) ∧
    diag (sites (damp (3/5)) 2 (copies true 2)) [false, true] = 144/625 := by
  decide +kernel

/-- Flip `p = 1/5` fra le due scritture, sistema in `|+⟩⟨+|`: disaccordo
`1/5`. -/
theorem interaction_point :
    let A : Op := fun _ _ => ⟨1/2, 0⟩
    during (1/5) A [true, false, true] [true, false, true] = ⟨1/10, 0⟩ ∧
    during (1/5) A [false, true, false] [false, true, false] = ⟨1/10, 0⟩ ∧
    during (1/5) A [false, false, false] [false, false, false] = ⟨2/5, 0⟩ ∧
    late (1/5) A [true, false, false] [true, false, false] = ⟨1/10, 0⟩ := by
  decide +kernel

end Universe.NoiseRecords
