/-
Realizzare una legge di registri razionale con uno stato puro su ℚ(i).

Una legge assegna a ogni parola `w` dei registri una massa razionale `P w`. Uno
stato la realizza se la somma dei moduli quadri delle ampiezze che leggono `w` è
`P w`. Con un bit ancillare non letto le ampiezze per parola sono due, e la
condizione è che ogni massa sia somma di quattro quadrati razionali
(`realizable_iff`). Senza ancilla servono due quadrati (`flat_iff`), e la legge
`(1/4, 3/4)` non è realizzabile (`ancilla_needed`).

Che ogni razionale non negativo sia somma di quattro quadrati è il teorema di
Lagrange. In questo modulo è l'ipotesi `Lagrange` di `lagrange_iff`; `clear` la
riduce agli interi e `euler` ai fattori. La prova è in `Universe.FourSquares`,
che dà l'enunciato senza ipotesi.

Questo problema è distinto dall'esistenza di una porta razionale massima, che
dipende da una somma di due quadrati (`Universe.VisibilityMaximum.criterion`).
-/
import Universe.AccessCeiling
import Universe.JointReaders

namespace Universe.StateRealization

open Universe.Ring Universe.JointReaders
open Universe.LocalRecovery (normSq normSq_nonneg)

variable {ι : Type}

/-- Massa di una parola in uno stato con un bit ancillare non letto. -/
def mass (ψ : ι → Bool → Gauss) (w : ι) : Rat :=
  normSq (ψ w false) + normSq (ψ w true)

/-- Somma di quattro quadrati razionali. -/
def FourSquares (p : Rat) : Prop :=
  ∃ a b c d : Rat, a * a + b * b + c * c + d * d = p

/-- L'enunciato di Lagrange sui naturali, usato solo come ipotesi. -/
def Lagrange : Prop :=
  ∀ n : Nat, ∃ a b c d : Int, a * a + b * b + c * c + d * d = (n : Int)

theorem mass_nonneg (ψ : ι → Bool → Gauss) (w : ι) : 0 ≤ mass ψ w :=
  Rat.add_nonneg (normSq_nonneg _) (normSq_nonneg _)

/-- Due ampiezze di ℚ(i) sono quattro quadrati razionali. -/
theorem pair_iff (p : Rat) :
    (∃ z w : Gauss, normSq z + normSq w = p) ↔ FourSquares p := by
  constructor
  · rintro ⟨z, w, h⟩
    exact ⟨z.re, z.im, w.re, w.im, by unfold normSq at h; grind⟩
  · rintro ⟨a, b, c, d, h⟩
    exact ⟨⟨a, b⟩, ⟨c, d⟩, by unfold normSq; grind⟩

theorem four_nonneg {p : Rat} (h : FourSquares p) : 0 ≤ p := by
  obtain ⟨z, w, e⟩ := (pair_iff p).mpr h
  rw [← e]
  exact Rat.add_nonneg (normSq_nonneg _) (normSq_nonneg _)

/-- Identità di Eulero: i prodotti di somme di quattro quadrati lo sono. -/
theorem euler (a b c d e f g h : Int) :
    (a * a + b * b + c * c + d * d) * (e * e + f * f + g * g + h * h) =
      (a * e - b * f - c * g - d * h) * (a * e - b * f - c * g - d * h) +
      (a * f + b * e + c * h - d * g) * (a * f + b * e + c * h - d * g) +
      (a * g - b * h + c * e + d * f) * (a * g - b * h + c * e + d * f) +
      (a * h + b * g - c * f + d * e) * (a * h + b * g - c * f + d * e) := by
  grind

private theorem den_ne (x : Rat) : (↑(x.den : Int) : Rat) ≠ 0 := by
  intro e
  have := Rat.intCast_inj.mp (show (↑(x.den : Int) : Rat) = ↑(0 : Int) from e)
  have := x.den_pos
  omega

private theorem clear_den (x : Rat) : x * (↑(x.den : Int) : Rat) = ↑x.num := by
  have e := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div] at e
  exact (congrArg (fun r : Rat => r * (↑(x.den : Int) : Rat)) e.symm).trans
    (Rat.div_mul_cancel (den_ne x))

/-- Riduzione agli interi: se numeratore per denominatore è somma di quattro
quadrati interi, le quattro radici divise per il denominatore danno la massa. -/
theorem clear (p : Rat) (a b c d : Int)
    (h : a * a + b * b + c * c + d * d = p.num * (p.den : Int)) :
    (a / (p.den : Int) : Rat) * (a / (p.den : Int)) +
      (b / (p.den : Int)) * (b / (p.den : Int)) +
      (c / (p.den : Int)) * (c / (p.den : Int)) +
      (d / (p.den : Int)) * (d / (p.den : Int)) = p := by
  have hq : (a : Rat) * a + b * b + c * c + d * d = p.num * ((p.den : Int) : Rat) := by
    have := congrArg (fun n : Int => (n : Rat)) h
    simpa only [Rat.intCast_add, Rat.intCast_mul] using this
  have hk := Rat.mul_inv_cancel _ (den_ne p)
  have hp := clear_den p
  simp only [Rat.div_def]
  grind

theorem four_of_int (p : Rat) (a b c d : Int)
    (h : a * a + b * b + c * c + d * d = p.num * (p.den : Int)) : FourSquares p :=
  ⟨_, _, _, _, clear p a b c d h⟩

/-- **Costruzione.** Una legge è realizzata da uno stato su ℚ(i) con un bit
ancillare se e solo se ogni massa è somma di quattro quadrati razionali. -/
theorem realizable_iff (P : ι → Rat) :
    (∃ ψ : ι → Bool → Gauss, ∀ w, mass ψ w = P w) ↔ ∀ w, FourSquares (P w) := by
  constructor
  · rintro ⟨ψ, h⟩ w
    exact (pair_iff _).mp ⟨ψ w false, ψ w true, h w⟩
  · intro h
    have k (w : ι) : ∃ z : Gauss × Gauss, normSq z.1 + normSq z.2 = P w := by
      obtain ⟨z, v, e⟩ := (pair_iff _).mpr (h w)
      exact ⟨(z, v), e⟩
    exact ⟨fun w b => if b then (Classical.choose (k w)).2 else (Classical.choose (k w)).1,
      fun w => Classical.choose_spec (k w)⟩

/-- Lo stato ha la norma della legge: se le masse sommano a uno è normalizzato. -/
theorem normalized (ws : List ι) (P : ι → Rat) (ψ : ι → Bool → Gauss)
    (h : ∀ w, mass ψ w = P w) (one : sum ws P = 1) : sum ws (mass ψ) = 1 := by
  rw [sum_congr ws (mass ψ) P fun w _ => h w]
  exact one

/-- Dato l'enunciato di Lagrange, ogni razionale non negativo è somma di quattro
quadrati razionali. -/
theorem lagrange_four (L : Lagrange) {p : Rat} (h : 0 ≤ p) : FourSquares p := by
  have hn : 0 ≤ p.num := Rat.num_nonneg.mpr h
  have hd : (0 : Int) ≤ (p.den : Int) := Int.natCast_nonneg _
  obtain ⟨a, b, c, d, e⟩ := L (p.num * (p.den : Int)).toNat
  rw [Int.toNat_of_nonneg (Int.mul_nonneg hn hd)] at e
  exact four_of_int p a b c d e

/-- Dato l'enunciato di Lagrange, le leggi realizzabili con un bit ancillare
sono esattamente quelle a masse non negative. -/
theorem lagrange_iff (L : Lagrange) (P : ι → Rat) :
    (∃ ψ : ι → Bool → Gauss, ∀ w, mass ψ w = P w) ↔ ∀ w, 0 ≤ P w := by
  rw [realizable_iff]
  exact ⟨fun h w => four_nonneg (h w), fun h w => lagrange_four L (h w)⟩

/-- Senza ancilla ogni massa deve essere somma di due quadrati razionali. -/
theorem flat_iff (P : ι → Rat) :
    (∃ φ : ι → Gauss, ∀ w, normSq (φ w) = P w) ↔
      ∀ w, ∃ a b : Rat, a * a + b * b = P w := by
  constructor
  · rintro ⟨φ, h⟩ w
    exact ⟨(φ w).re, (φ w).im, h w⟩
  · intro h
    have k (w : ι) : ∃ z : Gauss, normSq z = P w := by
      obtain ⟨a, b, e⟩ := h w
      exact ⟨⟨a, b⟩, e⟩
    exact ⟨fun w => Classical.choose (k w), fun w => Classical.choose_spec (k w)⟩

/-- La legge `(1/4, 3/4)` su un bit. -/
def quarter (b : Bool) : Rat := if b then 3 / 4 else 1 / 4

def quarterState (b anc : Bool) : Gauss :=
  if b then (if anc then ⟨1 / 2, 0⟩ else ⟨1 / 2, 1 / 2⟩)
  else (if anc then 0 else ⟨1 / 2, 0⟩)

/-- **Ostruzione.** La legge `(1/4, 3/4)` non è realizzata da nessuno stato su
ℚ(i) senza ancilla, ed è realizzata con un bit ancillare. -/
theorem ancilla_needed :
    (¬ ∃ φ : Bool → Gauss, ∀ w, normSq (φ w) = quarter w) ∧
      (∀ w, mass quarterState w = quarter w) ∧
      sum [false, true] (mass quarterState) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨φ, h⟩
    exact AccessCeiling.no_three_quarters (φ true).re (φ true).im (h true)
  · intro w
    cases w <;> decide +kernel
  · decide +kernel

end Universe.StateRealization
