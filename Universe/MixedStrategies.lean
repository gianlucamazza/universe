/-
Campioni finiti: il limite ottimale vale anche per strategie casuali.
Una strategia casuale è una miscela finita di strategie deterministiche;
la disuguaglianza di Jensen per il quadrato trasporta il limite alla miscela.
-/
import Universe.AdaptivePhase

namespace Universe.MixedStrategies

open Universe.Ring Universe.JointReaders Universe.FiniteIdentifiability
open Universe.AdaptivePhase
open Universe.LocalRecovery (normSq normSq_nonneg)

/-! Jensen finito per il quadrato, con pesi razionali. -/

/-- Lo scarto quadratico pesato da un punto qualsiasi non è negativo. -/
theorem spread_nonneg {α : Type} (s : List α) (lam x : α → Rat)
    (h0 : ∀ i ∈ s, 0 ≤ lam i) (m : Rat) :
    0 ≤ sum s (fun i => lam i * (x i * x i)) - 2 * m * sum s (fun i => lam i * x i) +
      m * m * sum s lam := by
  induction s with
  | nil => simp [sum]; grind
  | cons i s ih =>
    have h := ih fun j hj => h0 j (List.mem_cons_of_mem _ hj)
    have d := Rat.mul_nonneg (h0 i (List.mem_cons_self ..)) (sq_nonneg (x i - m))
    simp only [sum_cons]
    grind

/-- Jensen per il quadrato: il quadrato della media non supera la media dei quadrati. -/
theorem jensen_sq {α : Type} (s : List α) (lam x : α → Rat)
    (h0 : ∀ i ∈ s, 0 ≤ lam i) (h1 : sum s lam = 1) :
    sum s (fun i => lam i * x i) * sum s (fun i => lam i * x i) ≤
      sum s (fun i => lam i * (x i * x i)) := by
  have h := spread_nonneg s lam x h0 (sum s (fun i => lam i * x i))
  rw [h1] at h
  grind

private theorem sum_shift {α : Type} (s : List α) (lam x : α → Rat) :
    sum s (fun i => lam i * ((1 - x i) * (1 - x i))) =
      sum s lam - 2 * sum s (fun i => lam i * x i) + sum s (fun i => lam i * (x i * x i)) := by
  induction s with
  | nil => simp [sum]; grind
  | cons i s ih => simp only [sum_cons, ih]; grind

private theorem sum_scale {α : Type} (s : List α) (lam : α → Rat) (c : Rat) :
    sum s (fun i => lam i * c) = sum s lam * c := by
  induction s with
  | nil => simp [sum]
  | cons i s ih => simp only [sum_cons, ih]; grind

/-- Un limite sul quadrato di `1 - x`, valido per ogni componente, passa alla miscela. -/
theorem mixture_bound {α : Type} (s : List α) (lam x : α → Rat) (c : Rat)
    (h0 : ∀ i ∈ s, 0 ≤ lam i) (h1 : sum s lam = 1)
    (hx : ∀ i ∈ s, (1 - x i) * (1 - x i) ≤ c) :
    (1 - sum s (fun i => lam i * x i)) * (1 - sum s (fun i => lam i * x i)) ≤ c := by
  have j := jensen_sq s lam x h0 h1
  have b := sum_le s (fun i => lam i * ((1 - x i) * (1 - x i))) (fun i => lam i * c)
    fun i hi => Rat.mul_le_mul_of_nonneg_left (hx i hi) (h0 i hi)
  rw [sum_shift, sum_scale, h1] at b
  grind

/-- La miscela non scende sotto un livello che ogni componente rispetta. -/
theorem mixture_floor {α : Type} (s : List α) (lam x : α → Rat) (b : Rat)
    (h0 : ∀ i ∈ s, 0 ≤ lam i) (h1 : sum s lam = 1) (hx : ∀ i ∈ s, b ≤ x i) :
    b ≤ sum s (fun i => lam i * x i) := by
  have h := sum_le s (fun i => lam i * b) (fun i => lam i * x i)
    fun i hi => Rat.mul_le_mul_of_nonneg_left (hx i hi) (h0 i hi)
  rw [sum_scale, h1] at h
  grind

/-! Strategie casuali. -/

/-- Una componente deterministica della miscela, con il suo peso. -/
structure Strategy where
  weight : Rat
  choose : List Bool → Quadrature
  guess : List Bool → Bool

/-- Peso d'errore di una componente: il doppio dell'errore a prior uguali. -/
def pureRisk (g z w : Gauss) (n : Nat) (s : Strategy) : Rat :=
  risk s.choose g z w s.guess n [] 1 1

/-- Peso d'errore della strategia casuale: la miscela dei pesi delle componenti. -/
def mixedRisk (m : List Strategy) (g z w : Gauss) (n : Nat) : Rat :=
  sum m (fun s => s.weight * pureRisk g z w n s)

/-- Sharp multiplicative bound for every randomized strategy: a finite mixture
of deterministic adaptive policies and decision rules. -/
theorem mixed_sharp (m : List Strategy) (g z w : Gauss)
    (hg : normSq g ≤ 1) (hz : normSq z = 1) (hw : normSq w = 1)
    (h0 : ∀ s ∈ m, 0 ≤ s.weight) (h1 : sum m Strategy.weight = 1) (n : Nat) :
    let k := normSq g * normSq (z - w) / 4
    let W := mixedRisk m g z w n
    (1 - W) * (1 - W) ≤ 1 - survival k n :=
  mixture_bound m Strategy.weight (pureRisk g z w n) _ h0 h1
    fun s _ => adaptive_sharp s.choose g z w hg hz hw s.guess n

/-- Linear necessary bound for randomized strategies, with any certified
upper bound T on visibility². -/
theorem mixed_samples (m : List Strategy) (g z w : Gauss)
    (T : Rat) (hT : normSq g ≤ T) (hg : normSq g ≤ 1)
    (hz : normSq z = 1) (hw : normSq w = 1)
    (h0 : ∀ s ∈ m, 0 ≤ s.weight) (h1 : sum m Strategy.weight = 1) (n : Nat) :
    let W := mixedRisk m g z w n
    4 * ((1 - W) * (1 - W)) ≤ n * (T * normSq (z - w)) := by
  intro W
  have h := mixture_bound m Strategy.weight (pureRisk g z w n)
    ((n : Rat) * (T * normSq (z - w)) / 4) h0 h1 fun s _ => by
      have a := adaptive_samples s.choose g z w T hT hg hz hw s.guess n
      change 4 * ((1 - pureRisk g z w n s) * (1 - pureRisk g z w n s)) ≤ _ at a
      grind
  change (1 - W) * (1 - W) ≤ _ at h
  grind

/-- Randomizing never beats the best component. -/
theorem mixed_floor (m : List Strategy) (g z w : Gauss) (n : Nat) (b : Rat)
    (h0 : ∀ s ∈ m, 0 ≤ s.weight) (h1 : sum m Strategy.weight = 1)
    (hb : ∀ s ∈ m, b ≤ pureRisk g z w n s) : b ≤ mixedRisk m g z w n :=
  mixture_floor m Strategy.weight (pureRisk g z w n) b h0 h1 hb

/-- Una miscela esplicita: metà regola ottima, metà regola opposta, una copia. -/
theorem mixed_example :
    let c : Quadrature := ⟨1, by decide +kernel⟩
    let gain : Gauss := ⟨3/5, 0⟩
    let m : List Strategy :=
      [⟨1/2, fun _ => c, fun h => h == [false]⟩, ⟨1/2, fun _ => c, fun h => h == [true]⟩]
    sum m Strategy.weight = 1 ∧ mixedRisk m gain 1 (-1) 1 = 1 := by
  decide +kernel

end Universe.MixedStrategies
