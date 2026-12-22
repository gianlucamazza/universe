/-
Canali di rumore espliciti: che cosa fanno alla lettura e al recupero.

Un operatore su un qubit è una matrice `Op` a indici booleani. I canali sono
miscele razionali di coniugazioni di Pauli: `bitFlip` (X), `phaseFlip` (Z),
`depolarize` (X, Y, Z in parti uguali). Nessuna radice: si lavora sugli
operatori, non sui vettori di Kraus.

Lettura. `bit_flip_mixing`: la legge di lettura dopo un bit flip di
probabilità `p` è il mescolamento `DecoderRobustness.mix p` della legge e
della sua immagine speculare. Per un registro che copia il ramo
(`bit_flip_copy`) è il mescolamento simmetrico delle due leggi, quindi
`bit_flip_ceiling`: `V² ≤ 4p(1 − p)`. Il phase flip non cambia la lettura;
il depolarizzante di parametro `q` si legge come un bit flip `q/2`.

Recupero. Con il registro accessibile, `gain U C` è la coerenza dopo la
porta `U` controllata dal sistema, `C` il blocco fuori diagonale. Sulla
copia il phase flip moltiplica ogni guadagno per `1 − 2p`, il depolarizzante
per `1 − q`; il bit flip lascia intatto il guadagno della porta X.
`mixture_perturbation` è il limite generale: una miscela `(1 − p) id + p K`
sposta il guadagno di al più `2p ‖u‖ ‖v‖`.

Ambiente del rumore. `purified_flip` scrive il bit flip come interazione
con un'ancella: se l'ancella è accessibile, scambiarla raggiunge il tetto
`4p(1 − p)`; se non lo è, la coerenza è zero (`bit_flip_silent`).

Più registri. Flip indipendenti danno la legge prodotto `flipLaw`, non il
mescolamento simmetrico della legge congiunta: `independent_not_mixing`.
Il prodotto delle due leggi è costante (`flip_product`), da cui il tetto
`(4p(1 − p))ⁿ` (`independent_ceiling`).

Sistema. Lo sfasamento del qubit di sistema moltiplica la coerenza per
`1 − 2p` (`phase_flip_coherence`): è un guadagno attenuato ma noto, e i
limiti sui campioni valgono con `(1 − 2p)² V²` (`dephased_samples`,
`dephased_risk`). Se `p` è ignoto, guadagno e rumore non si separano
(`attenuation_witness`) e oltre `1/2` la fase cambia segno (`sign_witness`).
-/
import Universe.DecoderRobustness
import Universe.UnknownGain

namespace Universe.NoiseChannels

open Universe.Ring Universe.JointReaders
open Universe.RationalRecovery (Col inner Unitary signal)
open Universe.Recoverability (total)
open Universe.LocalRecovery (normSq normSq_nonneg normSq_mul parallelogram)
open Universe.DecoderRobustness (mix wrongMass error_ceiling)
open Universe.ReaderIndependence (words sum_append sum_map)
open Universe.FiniteIdentifiability (run run_nonneg run_total mean Quadrature)

/-! Operatori su un qubit e canali di Pauli. -/

/-- Operatore su un qubit: `M r c` è l'elemento di riga `r` e colonna `c`. -/
abbrev Op := Bool → Bool → Gauss

def mul (A B : Op) : Op := fun r c => A r false * B false c + A r true * B true c

def dag (A : Op) : Op := fun r c => (A c r).conj

def tr (A : Op) : Gauss := A false false + A true true

/-- `K M K†`. -/
def conj (K M : Op) : Op := mul (mul K M) (dag K)

def real (x : Rat) : Gauss := ⟨x, 0⟩

def sgn (b : Bool) : Gauss := if b then -1 else 1

def pauliX : Op := fun r c => if r = c then 0 else 1

def pauliY : Op := fun r c => if r = c then 0 else if r then Gauss.i else -Gauss.i

def pauliZ : Op := fun r c => if r = c then sgn r else 0

/-- Bit flip: `ρ ↦ (1 − p) ρ + p XρX`. -/
def bitFlip (p : Rat) (M : Op) : Op :=
  fun r c => real (1 - p) * M r c + real p * conj pauliX M r c

/-- Phase flip: `ρ ↦ (1 − p) ρ + p ZρZ`. -/
def phaseFlip (p : Rat) (M : Op) : Op :=
  fun r c => real (1 - p) * M r c + real p * conj pauliZ M r c

/-- Depolarizzante: con probabilità `q` lo stato è sostituito da quello
massimamente misto, scritto come miscela di Pauli con pesi `q/4`. -/
def depolarize (q : Rat) (M : Op) : Op :=
  fun r c => real (1 - 3 * q / 4) * M r c + real (q / 4) *
    (conj pauliX M r c + conj pauliY M r c + conj pauliZ M r c)

theorem conj_x (M : Op) (r c : Bool) : conj pauliX M r c = M (!r) (!c) := by
  cases r <;> cases c <;> simp [conj, mul, dag, pauliX, Gauss.conj] <;>
    ext <;> simp <;> grind

theorem conj_z (M : Op) (r c : Bool) : conj pauliZ M r c = sgn r * sgn c * M r c := by
  cases r <;> cases c <;> simp [conj, mul, dag, pauliZ, sgn, Gauss.conj] <;>
    ext <;> simp <;> grind

theorem conj_y (M : Op) (r c : Bool) :
    conj pauliY M r c = sgn r * sgn c * M (!r) (!c) := by
  cases r <;> cases c <;> simp [conj, mul, dag, pauliY, sgn, Gauss.conj] <;>
    ext <;> simp <;> grind

theorem bit_flip_entry (p : Rat) (M : Op) (r c : Bool) :
    bitFlip p M r c = real (1 - p) * M r c + real p * M (!r) (!c) := by
  rw [bitFlip, conj_x]

theorem phase_flip_entry (p : Rat) (M : Op) (r c : Bool) :
    phaseFlip p M r c = if r = c then M r c else real (1 - 2 * p) * M r c := by
  rw [phaseFlip, conj_z]
  cases r <;> cases c <;> simp [sgn, real] <;> ext <;> simp <;> grind

/-- Il depolarizzante è `(1 − q) ρ + q tr(ρ) 1/2`. -/
theorem depolarize_entry (q : Rat) (M : Op) (r c : Bool) :
    depolarize q M r c =
      real (1 - q) * M r c + if r = c then real (q / 2) * tr M else 0 := by
  rw [depolarize, conj_x, conj_y, conj_z]
  cases r <;> cases c <;> simp [sgn, real, tr] <;> ext <;> simp <;> grind

theorem bit_flip_trace (p : Rat) (M : Op) : tr (bitFlip p M) = tr M := by
  simp only [tr, bit_flip_entry, real]
  ext <;> simp <;> grind

theorem phase_flip_trace (p : Rat) (M : Op) : tr (phaseFlip p M) = tr M := by
  simp [tr, phase_flip_entry]

theorem depolarize_trace (q : Rat) (M : Op) : tr (depolarize q M) = tr M := by
  simp only [tr, depolarize_entry, real]
  ext <;> simp <;> grind

/-! La lettura nella base computazionale. -/

/-- Probabilità dell'esito `b`: l'elemento diagonale. -/
def law (M : Op) (b : Bool) : Rat := (M b b).re

/-- Il bit flip mescola la legge di lettura con la sua immagine speculare:
è il mescolamento di `DecoderRobustness`, ottenuto da un canale. -/
theorem bit_flip_mixing (p : Rat) (M : Op) (b : Bool) :
    law (bitFlip p M) b = mix p (law M b) (law M (!b)) := by
  simp [law, mix, bit_flip_entry, real]
  grind

theorem phase_flip_reading (p : Rat) (M : Op) (b : Bool) :
    law (phaseFlip p M) b = law M b := by
  simp [law, phase_flip_entry]

/-- Il depolarizzante `q` si legge come un bit flip di probabilità `q/2`. -/
theorem depolarize_mixing (q : Rat) (M : Op) (b : Bool) :
    law (depolarize q M) b = mix (q / 2) (law M b) (law M (!b)) := by
  cases b <;> simp [law, mix, depolarize_entry, real, tr] <;> grind

/-! Il registro che copia il ramo. -/

def ket (b : Bool) : Bool → Gauss := fun x => if x = b then 1 else 0

/-- `|u⟩⟨v|`. -/
def outer (u v : Bool → Gauss) : Op := fun r c => u r * (v c).conj

/-- Stato del registro nel ramo `b`. -/
def copy (b : Bool) : Op := outer (ket b) (ket b)

/-- Blocco fuori diagonale fra i due rami: `|0⟩⟨1|`. -/
def cross : Op := outer (ket false) (ket true)

/-- Per la copia le due leggi dopo il bit flip sono il mescolamento
simmetrico delle due leggi senza rumore. -/
theorem bit_flip_copy (p : Rat) (x : Bool) :
    law (bitFlip p (copy false)) x = mix p (law (copy false) x) (law (copy true) x) ∧
    law (bitFlip p (copy true)) x = mix p (law (copy true) x) (law (copy false) x) := by
  rw [bit_flip_mixing, bit_flip_mixing]
  cases x <;> simp [law, copy, outer, ket, Gauss.conj]

theorem copy_laws (p : Rat) :
    law (bitFlip p (copy false)) false = 1 - p ∧ law (bitFlip p (copy false)) true = p ∧
    law (bitFlip p (copy true)) false = p ∧ law (bitFlip p (copy true)) true = 1 - p := by
  simp [law, bit_flip_entry, real, copy, outer, ket, Gauss.conj]
  grind

/-- Il lettore che crede al registro sbaglia con probabilità esattamente `p`. -/
theorem bit_flip_error (p : Rat) :
    wrongMass [false, true] (law (bitFlip p (copy false))) (law (bitFlip p (copy true))) id =
      2 * p := by
  have h := copy_laws p
  simp [wrongMass, sum, h.2.1, h.2.2.1]
  grind

/-- Un registro copia, letto dopo un bit flip `p ≤ 1/2` e non accessibile,
lascia `V² ≤ 4p(1 − p)` a qualunque guadagno compatibile. -/
theorem bit_flip_ceiling (p : Rat) (h0 : 0 ≤ p) (h1 : 2 * p ≤ 1) (G : Bool → Gauss)
    (hg : ∀ x, normSq (G x) ≤
      law (bitFlip p (copy false)) x * law (bitFlip p (copy true)) x) :
    normSq (total [false, true] G) ≤ 4 * p * (1 - p) := by
  have h := copy_laws p
  refine error_ceiling [false, true] _ _ id G ?_ ?_ ?_ ?_ (fun x _ => hg x) p h1
    (by rw [bit_flip_error]; exact Rat.le_refl)
  · intro x; cases x
    · rw [h.1]; grind
    · rw [h.2.1]; exact h0
  · intro x; cases x
    · rw [h.2.2.1]; exact h0
    · rw [h.2.2.2]; grind
  · simp [sum, h.1, h.2.1]; grind
  · simp [sum, h.2.2.1, h.2.2.2]; grind

/-! Il recupero con il registro accessibile. -/

/-- Coerenza del sistema dopo la porta `U` sul registro, controllata dal
ramo: `tr(C U†)`, con `C` il blocco fuori diagonale. -/
def gain (U C : Op) : Gauss := tr (mul C (dag U))

def identity : Op := fun r c => if r = c then 1 else 0

/-- Senza rumore la porta X recupera tutta la coerenza della copia. -/
theorem copy_gain : gain pauliX cross = 1 ∧ gain identity cross = 0 := by
  decide +kernel

/-- La porta X commuta con il bit flip: il suo guadagno non cambia, per
ogni blocco e ogni `p`. -/
theorem bit_flip_gain (p : Rat) (C : Op) :
    gain pauliX (bitFlip p C) = gain pauliX C := by
  simp only [gain, tr, mul, dag, bit_flip_entry, real, pauliX]
  ext <;> simp [Gauss.conj] <;> grind

/-- Senza porta, e quindi con il registro non accessibile, la coerenza
della copia resta zero dopo il bit flip. -/
theorem bit_flip_silent (p : Rat) : tr (bitFlip p cross) = 0 := by
  rw [bit_flip_trace]; decide +kernel

/-- Su un blocco senza diagonale, come quello della copia, il phase flip
moltiplica per `1 − 2p` il guadagno di ogni porta. -/
theorem phase_flip_gain (p : Rat) (U C : Op) (h0 : C false false = 0)
    (h1 : C true true = 0) :
    gain U (phaseFlip p C) = real (1 - 2 * p) * gain U C := by
  simp only [gain, tr, mul, dag, phase_flip_entry, real, h0, h1]
  ext <;> simp [Gauss.conj] <;> grind

/-- Su un blocco a traccia nulla, cioè rami con registri ortogonali, il
depolarizzante moltiplica per `1 − q` il guadagno di ogni porta. -/
theorem depolarize_gain (q : Rat) (U C : Op) (h : tr C = 0) :
    gain U (depolarize q C) = real (1 - q) * gain U C := by
  have hr : (C false false).re + (C true true).re = 0 := congrArg Gauss.re h
  have hi : (C false false).im + (C true true).im = 0 := congrArg Gauss.im h
  simp only [gain, tr, mul, dag, depolarize_entry, real]
  ext <;> simp [Gauss.conj, hr, hi] <;> grind

theorem cross_shape : cross false false = 0 ∧ cross true true = 0 ∧ tr cross = 0 := by
  decide +kernel

/-- I tre canali sulla copia, con la porta X: 1, `1 − 2p`, `1 − q`. -/
theorem copy_recovery (p : Rat) :
    gain pauliX (bitFlip p cross) = 1 ∧
    gain pauliX (phaseFlip p cross) = real (1 - 2 * p) ∧
    gain pauliX (depolarize p cross) = real (1 - p) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bit_flip_gain, copy_gain.1]
  · rw [phase_flip_gain p _ _ cross_shape.1 cross_shape.2.1, copy_gain.1, Gauss.mul_one]
  · rw [depolarize_gain p _ _ cross_shape.2.2, copy_gain.1, Gauss.mul_one]

/-- Sulla copia con la porta X il phase flip sposta il guadagno di `2p`
esatti: il limite di `mixture_perturbation` è raggiunto. -/
theorem perturbation_tight (p : Rat) :
    normSq (gain pauliX (phaseFlip p cross) - gain pauliX cross) = 4 * (p * p) := by
  rw [(copy_recovery p).2.1, copy_gain.1]
  simp [normSq, real]
  grind

/-! Limite di perturbazione per una miscela di due unitari. -/

/-- Il registro ha stati `u`, `v` nei due rami. Il canale lascia lo stato
con peso `1 − p` e applica l'isometria `K` con peso `p`; poi agisce la
porta `U`. Il guadagno si sposta di al più `2p ‖u‖ ‖v‖` e non supera mai
`‖u‖ ‖v‖`. Vale in ogni dimensione, per ogni porta. -/
theorem mixture_perturbation {n : Nat} (u v : Col n) (U K : Col n → Col n)
    (hU : Unitary U) (hK : ∀ x y, inner (K x) (K y) = inner x y) (p : Rat) :
    let clean := inner u (U v)
    let noisy := real (1 - p) * clean + real p * inner (K u) (U (K v))
    normSq (noisy - clean) ≤ 4 * (p * p) * ((inner u u).re * (inner v v).re) ∧
    (0 ≤ p → p ≤ 1 → normSq noisy ≤ (inner u u).re * (inner v v).re) := by
  intro clean noisy
  have ha : normSq clean ≤ (inner u u).re * (inner v v).re := by
    have := cauchy u (U v)
    rwa [hU.1] at this
  have hb : normSq (inner (K u) (U (K v))) ≤ (inner u u).re * (inner v v).re := by
    have := cauchy (K u) (U (K v))
    rwa [hU.1, hK, hK] at this
  change normSq (real (1 - p) * clean + real p * inner (K u) (U (K v)) - clean) ≤ _ ∧
    (0 ≤ p → p ≤ 1 → normSq (real (1 - p) * clean + real p * inner (K u) (U (K v))) ≤ _)
  generalize inner (K u) (U (K v)) = b at hb ⊢
  generalize clean = a at ha ⊢
  generalize (inner u u).re * (inner v v).re = T at ha hb ⊢
  constructor
  · have e : real (1 - p) * a + real p * b - a = real p * (b - a) := by
      ext <;> simp [real] <;> grind
    have par := parallelogram b a
    have pos := normSq_nonneg (b + a)
    have k : normSq (b - a) ≤ 4 * T := by grind
    have := Rat.mul_le_mul_of_nonneg_left k (sq_nonneg p)
    rw [e, normSq_mul]
    simp only [normSq, real] at this ⊢
    grind
  · intro h0 h1
    have id : normSq (real (1 - p) * a + real p * b) =
        (1 - p) * normSq a + p * normSq b - p * (1 - p) * normSq (b - a) := by
      simp [normSq, real]; grind
    have k := Rat.mul_nonneg (Rat.mul_nonneg h0 (show 0 ≤ 1 - p by grind))
      (normSq_nonneg (b - a))
    have k1 := Rat.mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 - p by grind)
    have k2 := Rat.mul_le_mul_of_nonneg_left hb h0
    rw [id]
    grind

/-! Il bit flip come interazione con un'ancella. -/

/-- Ramo 0: il registro vale `x` e l'ancella anche, con ampiezza `a` se
`x = 0` e `b` se `x = 1`. L'indice esterno è l'esito del registro, la
colonna è lo stato dell'ancella. -/
def flipU (a b : Rat) (x : Fin 2) : Col 2 := fun j =>
  if x ≠ j then 0 else if x.val = 0 then ⟨a, 0⟩ else ⟨b, 0⟩

/-- Ramo 1: il registro vale `x` e l'ancella il contrario. -/
def flipV (a b : Rat) (x : Fin 2) : Col 2 := fun j =>
  if x = j then 0 else if x.val = 0 then ⟨b, 0⟩ else ⟨a, 0⟩

/-- Scambio dei due stati dell'ancella. -/
def swap (y : Col 2) : Col 2 := fun j => if j.val = 0 then y 1 else y 0

def idx (b : Bool) : Fin 2 := if b then 1 else 0

/-- Blocco del registro dopo la traccia sull'ancella. -/
def reducedBlock (s t : Fin 2 → Col 2) : Op := fun r c => inner (t (idx c)) (s (idx r))

private theorem ip (x y : Col 2) :
    inner x y = (x 0).conj * y 0 + ((x 1).conj * y 1 + 0) := rfl

private theorem sig (s t : Fin 2 → Col 2) :
    signal s t = inner (s 0) (t 0) + (inner (s 1) (t 1) + 0) := rfl

theorem swap_unitary : Unitary swap := by
  constructor
  · intro x y
    rw [ip, ip]
    change (x 1).conj * y 1 + ((x 0).conj * y 0 + 0) = _
    ext <;> simp <;> grind
  · intro y
    refine ⟨swap y, ?_⟩
    funext j
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl <;> rfl

/-- Tracciata l'ancella, i tre blocchi del registro sono quelli del bit
flip di probabilità `b²` sulla copia. -/
theorem purified_flip (a b : Rat) (h : a * a + b * b = 1) :
    reducedBlock (flipU a b) (flipU a b) = bitFlip (b * b) (copy false) ∧
    reducedBlock (flipV a b) (flipV a b) = bitFlip (b * b) (copy true) ∧
    reducedBlock (flipU a b) (flipV a b) = bitFlip (b * b) cross := by
  have e : a * a = 1 - b * b := by grind
  refine ⟨?_, ?_, ?_⟩ <;> funext r c <;> rw [bit_flip_entry] <;> cases r <;> cases c <;>
    simp [reducedBlock, ip, idx, flipU, flipV, copy, cross, outer, ket, real, Gauss.conj] <;>
    ext <;> simp [e] <;> grind

/-- Con l'ancella accessibile, scambiarla dà guadagno `2ab`. -/
theorem purified_gain (a b : Rat) :
    signal (flipU a b) (swap ∘ flipV a b) = real (2 * a * b) := by
  rw [sig]
  simp only [Function.comp, ip]
  simp [flipU, flipV, swap, real, Gauss.conj]
  ext <;> simp <;> grind

/-- Il tetto `4p(1 − p)` di `bit_flip_ceiling` è raggiunto, con `p = b²`,
da una porta unitaria sull'ambiente del rumore. -/
theorem purified_sharp (a b : Rat) (h : a * a + b * b = 1) :
    normSq (signal (flipU a b) (swap ∘ flipV a b)) = 4 * (b * b) * (1 - b * b) := by
  have e : a * a = 1 - b * b := by grind
  rw [purified_gain, ← e]
  simp [normSq, real]
  grind

/-! Più registri, un flip indipendente su ciascuno. -/

def flipCoin (p : Rat) (b x : Bool) : Rat := if x = b then 1 - p else p

/-- Legge di `n` copie del ramo `b`, ognuna con il suo bit flip `p`. -/
def flipLaw (p : Rat) (b : Bool) (n : Nat) : List Bool → Rat :=
  run (fun _ : Unit => flipCoin p b) (List.replicate n ())

/-- Con un solo registro è la legge del canale. -/
theorem flip_law_single (p : Rat) (b x : Bool) :
    flipLaw p b 1 [x] = law (bitFlip p (copy b)) x := by
  cases b <;> cases x <;>
    simp [flipLaw, run, flipCoin, law, bit_flip_entry, real, copy, outer, ket, Gauss.conj] <;>
    grind

theorem flip_law_nonneg (p : Rat) (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) (n : Nat)
    (w : List Bool) : 0 ≤ flipLaw p b n w := by
  apply run_nonneg
  intro _ x
  unfold flipCoin
  split <;> grind

theorem flip_law_total (p : Rat) (b : Bool) (n : Nat) :
    sum (words [false, true] n) (flipLaw p b n) = 1 := by
  have h := run_total [false, true] (fun _ : Unit => flipCoin p b) (List.replicate n ())
    (fun _ _ => by cases b <;> simp [sum, flipCoin] <;> grind)
  rwa [List.length_replicate] at h

private theorem pow_nonneg (c : Rat) (hc : 0 ≤ c) (n : Nat) : 0 ≤ c ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero]; decide +kernel
  | succ n ih => rw [Rat.pow_succ]; exact Rat.mul_nonneg ih hc

/-- Su ogni parola di lunghezza `n` il prodotto delle due leggi è lo
stesso: `(p(1 − p))ⁿ`. -/
theorem flip_product (p : Rat) (n : Nat) (w : List Bool) (hw : w.length = n) :
    flipLaw p false n w * flipLaw p true n w = (p * (1 - p)) ^ n := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => rw [Rat.pow_zero]; exact (show (1 * 1 : Rat) = 1 by decide +kernel)
    | cons x w => simp at hw
  | succ n ih =>
    cases w with
    | nil => simp at hw
    | cons x w =>
      have h := ih w (by simpa using hw)
      unfold flipLaw at h ⊢
      simp only [List.replicate_succ, run]
      rw [Rat.pow_succ, ← h]
      cases x <;> simp [flipCoin] <;> grind

private theorem flip_product_le (p : Rat) (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : Nat) (w : List Bool) :
    flipLaw p false n w * flipLaw p true n w ≤ (p * (1 - p)) ^ n := by
  have c0 : 0 ≤ p * (1 - p) := Rat.mul_nonneg h0 (by grind)
  by_cases hw : w.length = n
  · rw [flip_product p n w hw]; exact Rat.le_refl
  · have z : flipLaw p false n w = 0 := by
      unfold flipLaw
      induction n generalizing w with
      | zero =>
        cases w with
        | nil => simp at hw
        | cons x w => rfl
      | succ n ih =>
        cases w with
        | nil => rfl
        | cons x w =>
          simp only [List.replicate_succ, run]
          rw [ih w (by simpa using hw)]
          grind
    rw [z, Rat.zero_mul]
    exact pow_nonneg _ c0 n

private theorem count_words (n : Nat) :
    sum (words [false, true] n) (fun _ => (1 : Rat)) = 2 ^ n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    change sum ((words [false, true] n).map (false :: ·) ++
      ((words [false, true] n).map (true :: ·) ++ [])) _ = _
    rw [sum_append, sum_append, sum_map, sum_map, ih, Rat.pow_succ]
    simp [sum]
    grind

private theorem total_square {α : Type} (xs : List α) (G : α → Gauss) (c : Rat) (hc : 0 ≤ c)
    (h : ∀ x ∈ xs, normSq (G x) ≤ c) :
    normSq (total xs G) ≤ sum xs (fun _ => (1 : Rat)) * (sum xs (fun _ => (1 : Rat)) * c) := by
  induction xs with
  | nil => exact (show normSq 0 ≤ 0 * (0 * c) by simp [normSq]; grind)
  | cons x xs ih =>
    have n0 : 0 ≤ sum xs (fun _ => (1 : Rat)) := sum_nonneg _ _ fun _ _ => by decide +kernel
    have hx : normSq (G x) ≤ 1 * c := by
      have := h x (List.mem_cons_self ..)
      grind
    have s := schwarz_add (G x) (total xs G) 1 c _ _ (by decide +kernel) hc n0
      (Rat.mul_nonneg n0 hc) hx (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
    change normSq (G x + total xs G) ≤ (1 + sum xs _) * ((1 + sum xs _) * c)
    grind

private theorem pow_four (c : Rat) (n : Nat) : 2 ^ n * (2 ^ n * c ^ n) = (4 * c) ^ n := by
  induction n with
  | zero => simp only [Rat.pow_zero]; decide +kernel
  | succ n ih => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ← ih]; grind

/-- `n` registri copia, ciascuno con il suo bit flip, non accessibili:
`V² ≤ (4p(1 − p))ⁿ` per ogni guadagno compatibile. -/
theorem independent_ceiling (p : Rat) (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : Nat)
    (G : List Bool → Gauss)
    (hg : ∀ w, normSq (G w) ≤ flipLaw p false n w * flipLaw p true n w) :
    normSq (total (words [false, true] n) G) ≤ (4 * (p * (1 - p))) ^ n := by
  have c0 : 0 ≤ (p * (1 - p)) ^ n := pow_nonneg _ (Rat.mul_nonneg h0 (by grind)) n
  have h := total_square (words [false, true] n) G _ c0
    fun w _ => Rat.le_trans (hg w) (flip_product_le p h0 h1 n w)
  rwa [count_words, pow_four] at h

/-- Voto di maggioranza. -/
def majority (w : List Bool) : Bool := decide (w.length < 2 * w.count true)

/-- Con tre registri la maggioranza sbaglia con probabilità `p²(3 − 2p)`. -/
theorem majority_error (p : Rat) :
    wrongMass (words [false, true] 3) (flipLaw p false 3) (flipLaw p true 3) majority =
      2 * (p * p * (3 - 2 * p)) := by
  simp [words, wrongMass, sum, flipLaw, run, flipCoin, majority]
  grind

/-- Il tetto del decodificatore a maggioranza, per `p ≤ 1/2`. -/
theorem majority_ceiling (p : Rat) (h0 : 0 ≤ p) (h1 : 2 * p ≤ 1) (G : List Bool → Gauss)
    (hg : ∀ w, normSq (G w) ≤ flipLaw p false 3 w * flipLaw p true 3 w) :
    let e := p * p * (3 - 2 * p)
    normSq (total (words [false, true] 3) G) ≤ 4 * e * (1 - e) := by
  intro e
  have he : 2 * e ≤ 1 := by
    have k := Rat.mul_nonneg (show 0 ≤ 1 - 2 * p by grind)
      (show 0 ≤ 1 + 2 * (p * (1 - p)) by
        have := Rat.mul_nonneg h0 (show 0 ≤ 1 - p by grind)
        grind)
    dsimp only [e]
    grind
  exact error_ceiling _ _ _ majority G
    (flip_law_nonneg p h0 (by grind) false 3) (flip_law_nonneg p h0 (by grind) true 3)
    (flip_law_total p false 3) (flip_law_total p true 3) (fun w _ => hg w) e he
    (by rw [majority_error]; exact Rat.le_refl)

/-- Flip indipendenti non sono un mescolamento simmetrico delle leggi
congiunte: la parola `01` ha peso zero in ogni mescolamento delle due
leggi senza rumore, e peso `4/25` con `p = 1/5`. -/
theorem independent_not_mixing :
    (∀ δ : Rat, mix δ (flipLaw 0 false 2 [false, true]) (flipLaw 0 true 2 [false, true]) = 0) ∧
    flipLaw (1/5) false 2 [false, true] = 4/25 := by
  refine ⟨fun δ => ?_, by decide +kernel⟩
  have a : flipLaw 0 false 2 [false, true] = 0 := by decide +kernel
  have b : flipLaw 0 true 2 [false, true] = 0 := by decide +kernel
  rw [a, b]
  unfold mix
  grind

/-! Rumore sul qubit di sistema. -/

/-- Lo sfasamento moltiplica la coerenza per `1 − 2p`. -/
theorem phase_flip_coherence (p : Rat) (M : Op) :
    phaseFlip p M false true = real (1 - 2 * p) * M false true := by
  simp [phase_flip_entry]

theorem depolarize_coherence (q : Rat) (M : Op) :
    depolarize q M false true = real (1 - q) * M false true := by
  simp [depolarize_entry]
  ext <;> simp <;> grind

/-- Il bit flip sul sistema mescola la coerenza con la sua trasposta. -/
theorem bit_flip_coherence (p : Rat) (M : Op) :
    bitFlip p M false true = real (1 - p) * M false true + real p * M true false := by
  simp [bit_flip_entry]

/-- La media di ogni quadratura è quella di un guadagno `(1 − 2p) g`. -/
theorem dephased_mean (c g z : Gauss) (p : Rat) :
    mean c (real (1 - 2 * p) * g) z = (1 - 2 * p) * mean c g z := by
  simp [mean, real, Gauss.conj]
  grind

private theorem dephased_norm (g : Gauss) (p : Rat) :
    normSq (real (1 - 2 * p) * g) = (1 - 2 * p) * (1 - 2 * p) * normSq g := by
  rw [normSq_mul]
  simp [normSq, real]
  grind

/-- Limite necessario sui campioni con sfasamento noto: `V²` diventa
`(1 − 2p)² V²`. -/
theorem dephased_samples (choose : List Bool → Quadrature) (g z w : Gauss) (p T : Rat)
    (h0 : 0 ≤ p) (h1 : p ≤ 1) (hT : normSq g ≤ T) (hg : normSq g ≤ 1)
    (hz : normSq z = 1) (hw : normSq w = 1) (guess : List Bool → Bool) (n : Nat) :
    let W := Universe.AdaptivePhase.risk choose (real (1 - 2 * p) * g) z w guess n [] 1 1
    4 * ((1 - W) * (1 - W)) ≤ n * ((1 - 2 * p) * (1 - 2 * p) * T * normSq (z - w)) := by
  have s0 := sq_nonneg (1 - 2 * p)
  have s1 : (1 - 2 * p) * (1 - 2 * p) ≤ 1 := by
    have := Rat.mul_nonneg h0 (show 0 ≤ 1 - p by grind)
    grind
  have a := Rat.mul_le_mul_of_nonneg_left hT s0
  have b := Rat.mul_le_mul_of_nonneg_left hg s0
  exact Universe.AdaptivePhase.adaptive_samples choose _ z w _
    (by rw [dephased_norm]; exact a) (by rw [dephased_norm]; grind) hz hw guess n

/-- Rischio esatto dello stimatore calibrato sul guadagno attenuato. -/
theorem dephased_risk (g z : Gauss) (p : Rat) (n : Nat) (hp : 1 - 2 * p ≠ 0)
    (hg : normSq g ≠ 0) (hn : (n : Rat) ≠ 0) (hz : normSq z = 1) :
    let g' := real (1 - 2 * p) * g
    sum (Universe.ReaderIndependence.pairs (Universe.PhaseEstimator.outcomes n)
        (Universe.PhaseEstimator.outcomes n)) (fun o =>
      Universe.PhaseEstimator.joint (g' * z).re (g' * z).im n o *
        normSq (Universe.PhaseEstimator.estimate g' n o - z)) =
      (2 - (1 - 2 * p) * (1 - 2 * p) * normSq g) /
        ((n : Rat) * ((1 - 2 * p) * (1 - 2 * p) * normSq g)) := by
  intro g'
  have e : normSq g' = (1 - 2 * p) * (1 - 2 * p) * normSq g := dephased_norm g p
  have ne : normSq g' ≠ 0 := by
    rw [e]
    intro k
    rcases Rat.mul_eq_zero.mp k with k | k
    · rcases Rat.mul_eq_zero.mp k with k | k <;> exact hp k
    · exact hg k
  rw [← e]
  exact Universe.PhaseEstimator.phase_risk g' z n ne hn hz

/-- Se `p` è ignoto, rumore e guadagno non si separano: `p = 1/10` con
guadagno 1 e nessun rumore con guadagno `4/5` danno la stessa coerenza. -/
theorem attenuation_witness (z : Gauss) :
    real (1 - 2 * (1/10)) * 1 * z = real (1 - 2 * 0) * ⟨4/5, 0⟩ * z := by
  rw [show real (1 - 2 * (1/10)) * 1 = real (1 - 2 * 0) * ⟨4/5, 0⟩ by decide +kernel]

/-- `p` e `1 − p` danno la stessa coerenza a fasi opposte. -/
theorem sign_witness (g z : Gauss) (p : Rat) :
    real (1 - 2 * (1 - p)) * g * z = real (1 - 2 * p) * g * -z := by
  ext <;> simp [real] <;> grind

/-! Punti di regressione. -/

/-- Tetto di lettura `4p(1 − p)` e fattori di recupero `(1 − 2p)²` e
`(1 − p)²` a `p = 1/10`, `1/5`, `9/25`. -/
theorem regression :
    (4 * (1/10 : Rat) * (1 - 1/10) = 9/25 ∧ 4 * (1/5 : Rat) * (1 - 1/5) = 16/25 ∧
      4 * (9/25 : Rat) * (1 - 9/25) = 576/625) ∧
    (normSq (gain pauliX (phaseFlip (1/10) cross)) = 16/25 ∧
      normSq (gain pauliX (phaseFlip (1/5) cross)) = 9/25 ∧
      normSq (gain pauliX (phaseFlip (9/25) cross)) = 49/625) ∧
    (normSq (gain pauliX (depolarize (1/10) cross)) = 81/100 ∧
      normSq (gain pauliX (depolarize (1/5) cross)) = 16/25 ∧
      normSq (gain pauliX (depolarize (9/25) cross)) = 256/625) ∧
    normSq (gain pauliX (bitFlip (9/25) cross)) = 1 := by
  decide +kernel

/-- L'ancella `(4/5, 3/5)` realizza il bit flip `p = 9/25` e raggiunge
`576/625`; con ampiezze `(3/5, 4/5)` è `p = 16/25`, stesso valore. -/
theorem purified_point :
    normSq (signal (flipU (4/5) (3/5)) (swap ∘ flipV (4/5) (3/5))) = 576/625 ∧
    normSq (signal (flipU (3/5) (4/5)) (swap ∘ flipV (3/5) (4/5))) = 576/625 := by
  constructor <;> rw [purified_sharp _ _ (by decide +kernel)] <;> decide +kernel

/-- Tre registri a `p = 1/10`: il tetto prodotto `729/15625` è più stretto
di quello della maggioranza, `1701/15625`, con errore `7/250`. -/
theorem three_point :
    (4 * ((1/10 : Rat) * (1 - 1/10))) ^ 3 = 729/15625 ∧
    (1/10 : Rat) * (1/10) * (3 - 2 * (1/10)) = 7/250 ∧
    4 * (7/250 : Rat) * (1 - 7/250) = 1701/15625 := by
  decide +kernel

end Universe.NoiseChannels
