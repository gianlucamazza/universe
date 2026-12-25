/-
Il rischio esatto della direzione con due prove per asse.

`Universe.AdaptiveGain.direction_risk_irrational` tratta una prova per
asse. Con due prove per asse la stima `â` ha componenti in `{−1, 0, 1}`
(`amplitude_two_moduli`): su quattro esiti è già unitaria, su quattro ha
modulo quadro 2, su quattro è una coordinata nulla e l'altra unitaria, e
su quattro è zero e non ha direzione.

`direction r d` è lo stimatore della direzione: `â` dove è unitaria,
`r â` sulle diagonali, `d` dove `â = 0`. La direzione vera chiede
`2r² = 1`, che nessun razionale soddisfa
(`Universe.AdaptiveGain.no_rational_normalizer`).

`direction_risk_two`: il rischio `E |direction − z|²` per ogni scala
razionale `r`, ogni convenzione `d`, ogni coerenza `a` e ogni fase `z`. È
`R₀ + (2r² − 1) P − r S`, con `R₀`, `P`, `S` razionali espliciti. Sulla
carta, a `2r² = 1`, il rischio della direzione è `R₀ − S/√2`: sta in
`ℚ(√2)`.

`direction_two_irrational`: per `S ≠ 0` nessun razionale `R` soddisfa
`2 (R₀ − R)² = S²`. `signal_positive`: con `a = V z`, `|z| = 1` e `V > 0`
è `S > 0`. Il rischio esatto è quindi irrazionale in ogni punto razionale
con guadagno positivo, per ogni convenzione in zero.

Con tre prove per asse compaiono i moduli quadri `2/9`, `10/9` e `2`
(`three_copies_moduli`): sulla carta servono `√2` e `√5` insieme.
-/
import Universe.AdaptiveGain

namespace Universe.DirectionRisk

open Universe.Ring Universe.JointReaders Universe.FiniteIdentifiability
open Universe.ReaderIndependence (pairs)
open Universe.PhaseEstimator (outcomes joint)
open Universe.UnknownGain (amplitude)
open Universe.LocalRecovery (normSq normSq_nonneg)

/-- Le due prove di un asse danno esiti opposti: la media è zero. -/
def flat (o : List Bool) : Bool :=
  match o with
  | [a, b] => a != b
  | _ => false

/-- Stimatore della direzione con due prove per asse: `d` dove la stima è
zero, la stima stessa dove è unitaria, la stima scalata con `r` sulle
diagonali. -/
def direction (r : Rat) (d : Gauss) (o : List Bool × List Bool) : Gauss :=
  if flat o.1 && flat o.2 then d
  else if flat o.1 || flat o.2 then amplitude 2 o
  else ⟨r, 0⟩ * amplitude 2 o

/-- I tre casi di `direction` sono i tre moduli della stima: zero, uno,
radice di due. -/
theorem amplitude_two_moduli :
    ∀ o ∈ pairs (outcomes 2) (outcomes 2),
      normSq (amplitude 2 o) =
        if flat o.1 && flat o.2 then 0 else if flat o.1 || flat o.2 then 1 else 2 := by
  decide +kernel

/-- Probabilità che la stima sia sulle diagonali. -/
def diagonal (a : Gauss) : Rat := (1 + a.re * a.re) * (1 + a.im * a.im) / 4

/-- Probabilità che la stima sia zero. -/
def silent (a : Gauss) : Rat := (1 - a.re * a.re) * (1 - a.im * a.im) / 4

/-- Il coefficiente di `−r` nel rischio: il segnale letto sulle diagonali. -/
def signal (a z : Gauss) : Rat :=
  z.re * a.re * (1 + a.im * a.im) + z.im * a.im * (1 + a.re * a.re)

/-- La parte del rischio che non dipende dalla scala, a `2r² = 1`. -/
def base (a z d : Gauss) : Rat :=
  silent a * normSq (d - z) +
    (1 - a.im * a.im) / 2 * ((1 + a.re * a.re) / 2 * (1 + normSq z) - 2 * (z.re * a.re)) +
    (1 - a.re * a.re) / 2 * ((1 + a.im * a.im) / 2 * (1 + normSq z) - 2 * (z.im * a.im)) +
    diagonal a * (1 + normSq z)

/-- Il rischio esatto con due prove per asse, per ogni scala razionale
`r`: `R₀ + (2r² − 1) P − r S`. -/
theorem direction_risk_two (a z d : Gauss) (r : Rat) :
    sum (pairs (outcomes 2) (outcomes 2)) (fun o =>
      joint a.re a.im 2 o * normSq (direction r d o - z)) =
      base a z d + (2 * (r * r) - 1) * diagonal a - r * signal a z := by
  simp [pairs, outcomes, ReaderIndependence.words, sum, joint, PhaseEstimator.axisLaw, run, coin,
    amplitude, score, normSq, direction, flat, base, diagonal, silent, signal]
  grind

/-- Per `S ≠ 0` nessun razionale `R` soddisfa `2 (R₀ − R)² = S²`: il
rischio `R₀ − S/√2` della direzione non è razionale. -/
theorem direction_two_irrational (R0 S : Rat) (hS : S ≠ 0) :
    ¬∃ R : Rat, 2 * ((R0 - R) * (R0 - R)) = S * S := by
  intro ⟨R, h⟩
  have hi := Rat.mul_inv_cancel _ hS
  apply VisibilityCut.irrational (2 * (R0 - R) * S⁻¹)
  have e : 2 * (R0 - R) * S⁻¹ * (2 * (R0 - R) * S⁻¹) =
      2 * (2 * ((R0 - R) * (R0 - R))) * (S⁻¹ * S⁻¹) := by grind
  rw [e, h]
  have k : 2 * (S * S) * (S⁻¹ * S⁻¹) = 2 * ((S * S⁻¹) * (S * S⁻¹)) := by grind
  rw [k, hi]
  decide +kernel

/-- Con `a = V z`, `|z| = 1` e `V > 0` il segnale è positivo. -/
theorem signal_positive (V : Rat) (z : Gauss) (hz : normSq z = 1) (hV : 0 < V) :
    0 < signal (⟨V, 0⟩ * z) z := by
  have e : signal (⟨V, 0⟩ * z) z =
      V * (normSq z + V * V * (2 * (z.re * z.re) * (z.im * z.im))) := by
    simp [signal, normSq]
    grind
  rw [e, hz]
  have a := Rat.mul_nonneg (sq_nonneg z.re) (sq_nonneg z.im)
  have b := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hV) (Rat.le_of_lt hV)) a
  exact Rat.mul_pos hV (by grind)

/-- Il rischio esatto della direzione con due prove per asse è irrazionale
in ogni punto razionale con guadagno positivo, per ogni convenzione `d`
dove la stima è zero. -/
theorem direction_two_risk_irrational (V : Rat) (z d : Gauss) (hz : normSq z = 1)
    (hV : 0 < V) :
    ¬∃ R : Rat, 2 * ((base (⟨V, 0⟩ * z) z d - R) * (base (⟨V, 0⟩ * z) z d - R)) =
      signal (⟨V, 0⟩ * z) z * signal (⟨V, 0⟩ * z) z :=
  direction_two_irrational _ _ (by have := signal_positive V z hz hV; grind)

/-- A `a = 3/5`, `z = 1`, `d = 1`: il rischio è `27/25 + (2r² − 1) 17/50 − (3/5) r`.
Sulla carta, a `2r² = 1`, vale `27/25 − 3√2/10`. -/
theorem direction_two_point (r : Rat) :
    sum (pairs (outcomes 2) (outcomes 2)) (fun o =>
      joint (3/5) 0 2 o * normSq (direction r 1 o - 1)) =
      27/25 + (2 * (r * r) - 1) * (17/50) - 3/5 * r := by
  have h := direction_risk_two ⟨3/5, 0⟩ 1 1 r
  rw [h]
  have b : base ⟨3/5, 0⟩ 1 1 = 27/25 := by decide +kernel
  have p : diagonal ⟨3/5, 0⟩ = 17/50 := by decide +kernel
  have s : signal ⟨3/5, 0⟩ 1 = 3/5 := by decide +kernel
  rw [b, p, s]
  grind

/-- Con tre prove per asse la stima ha modulo quadro `2/9`, `10/9` o `2`:
la direzione chiede `√2` e `√5` insieme. -/
theorem three_copies_moduli :
    (∀ o ∈ pairs (outcomes 3) (outcomes 3),
      normSq (amplitude 3 o) = 2/9 ∨ normSq (amplitude 3 o) = 10/9 ∨
        normSq (amplitude 3 o) = 2) ∧
    normSq (amplitude 3 ([true, true, true], [true, true, false])) = 10/9 := by
  decide +kernel

end Universe.DirectionRisk
