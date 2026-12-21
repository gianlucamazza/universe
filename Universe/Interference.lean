/-
Dopo il recupero, u e v sono i due vettori normalizzati dei registri.
Ogni cella indica anche la decisione del lettore del puntatore. Il
lettore può ignorare coordinate (frammento). I vettori possono contenere
correlazioni arbitrarie. Si usano ampiezze gaussiane razionali.
-/
import Universe.Identifiability

namespace Universe.Interference

open Universe.Ring Universe.Identifiability

structure Cell where
  u : Gauss
  v : Gauss
  guess : Bool

def total (f : Cell → Rat) : List Cell → Rat
  | [] => 0
  | c :: cs => f c + total f cs

def Normalized (cs : List Cell) : Prop :=
  total (fun c => weight c.u) cs = 1 ∧ total (fun c => weight c.v) cs = 1

/-- Il doppio della probabilità d'errore con prior uniformi. -/
def wrong (c : Cell) := if c.guess then weight c.u else weight c.v

def bias (cs : List Cell) := 1 - total wrong cs

def cross (c : Cell) := c.u.conj * c.v

def overlap (cs : List Cell) : Gauss :=
  ⟨total (fun c => (cross c).re) cs, total (fun c => (cross c).im) cs⟩

/-- Somma delle quadrature cella per cella, fase sul ramo 1, pesi uguali.
Le due componenti sono le medie X,Y del sistema dopo il recupero. -/
def readout (cs : List Cell) (z : Gauss) : Gauss :=
  ⟨total (fun c => (c.u.conj * (c.v * z)).re) cs,
   total (fun c => (c.u.conj * (c.v * z)).im) cs⟩

theorem signal (cs : List Cell) (z : Gauss) :
    readout cs z = overlap cs * z := by
  induction cs with
  | nil => exact (Gauss.zero_mul z).symm
  | cons c cs ih =>
    change c.u.conj * (c.v * z) + readout cs z = (cross c + overlap cs) * z
    rw [ih, Gauss.add_mul, cross, Gauss.mul_assoc]

/-- Le distanze quadratiche tra le firme si contraggono di |overlap|². -/
theorem phase_distance (cs : List Cell) (z w : Gauss) :
    weight (readout cs z - readout cs w) = weight (overlap cs) * weight (z - w) := by
  rw [signal, signal]
  simp only [weight, Gauss.re_sub, Gauss.im_sub, Gauss.re_mul, Gauss.im_mul]
  grind

private theorem sq (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have k : 0 ≤ -x := by grind
    rw [show x*x = -x * -x by grind]
    exact Rat.mul_nonneg k k

theorem weight_nonneg (a : Gauss) : 0 ≤ weight a :=
  Rat.add_nonneg (sq _) (sq _)

/-- Somma di quadrati per cella, senza radici quadrate. -/
def slack (d : Rat) (z : Gauss) (c : Cell) : Rat :=
  let t : Gauss := ⟨if c.guess then -d else d, 0⟩
  weight (c.u - (t * c.u + z.conj * c.v)) +
  weight (c.v - (z * c.u - t * c.v))

private theorem expand (d : Rat) (z : Gauss) (c : Cell) :
    slack d z c =
    (1 + d*d + weight z - 2*d) * (weight c.u + weight c.v) +
    4*d * wrong c - 4*z.re*(cross c).re - 4*z.im*(cross c).im := by
  cases h : c.guess <;>
    simp [slack, wrong, h, weight, cross, Gauss.conj] <;> grind

private theorem summed (cs : List Cell) (d : Rat) (z : Gauss) :
    total (slack d z) cs =
    (1 + d*d + weight z - 2*d) *
      (total (fun c => weight c.u) cs + total (fun c => weight c.v) cs) +
    4*d * total wrong cs - 4*z.re*(overlap cs).re - 4*z.im*(overlap cs).im := by
  induction cs with
  | nil => simp only [total, overlap]; grind
  | cons c cs ih =>
    rw [total, expand, ih]
    simp only [overlap, total]
    grind

theorem gap (cs : List Cell) (h : Normalized cs) :
    total (slack (bias cs) (overlap cs)) cs =
      2 * (1 - bias cs * bias cs - weight (overlap cs)) := by
  rw [summed, h.1, h.2]
  simp only [bias, weight]
  grind

private theorem nonnegative (cs : List Cell) (d : Rat) (z : Gauss) :
    0 ≤ total (slack d z) cs := by
  induction cs with
  | nil => exact Rat.le_refl
  | cons c cs ih =>
    exact Rat.add_nonneg (Rat.add_nonneg (weight_nonneg _) (weight_nonneg _)) ih

theorem duality (cs : List Cell) (h : Normalized cs) :
    bias cs * bias cs + weight (overlap cs) ≤ 1 := by
  have hn := nonnegative cs (bias cs) (overlap cs)
  rw [gap cs h] at hn
  grind

theorem phase_bound (cs : List Cell) (h : Normalized cs) (z w : Gauss) :
    weight (readout cs z - readout cs w) ≤
      (1 - bias cs * bias cs) * weight (z - w) := by
  rw [phase_distance]
  exact Rat.mul_le_mul_of_nonneg_right (by have := duality cs h; grind) (weight_nonneg _)

theorem threshold (cs : List Cell) (h : Normalized cs) (ε : Rat)
    (small : 2*ε ≤ 1) (accurate : total wrong cs ≤ 2*ε) :
    weight (overlap cs) ≤ 4*ε*(1-ε) := by
  have hb : 1 - 2*ε ≤ bias cs := by unfold bias; grind
  have k := Rat.mul_nonneg (show 0 ≤ bias cs - (1 - 2*ε) by grind)
    (show 0 ≤ bias cs + (1 - 2*ε) by grind)
  have := duality cs h
  grind

private theorem zero_weight (a : Gauss) (h : weight a ≤ 0) : a = 0 := by
  have x := sq a.re
  have y := sq a.im
  unfold weight at h
  have hx : a.re*a.re = 0 := by grind
  have hy : a.im*a.im = 0 := by grind
  ext <;> simp only [Gauss.re_zero, Gauss.im_zero] <;> grind [Rat.mul_eq_zero]

theorem perfect (cs : List Cell) (h : Normalized cs) (ok : total wrong cs = 0) :
    overlap cs = 0 ∧ ∀ z, readout cs z = 0 := by
  have hz : overlap cs = 0 := zero_weight _ (by
    have := duality cs h
    unfold bias at this
    rw [ok] at this
    grind)
  exact ⟨hz, fun z => by rw [signal, hz, Gauss.zero_mul]⟩

theorem identifiable_iff (cs : List Cell) :
    Function.Injective (readout cs) ↔ overlap cs ≠ 0 := by
  constructor
  · intro inj hz
    have h : (0 : Gauss) = 1 := inj (by rw [signal, signal, hz, Gauss.zero_mul, Gauss.zero_mul])
    exact absurd h (by decide +kernel)
  · intro h z w eq
    have k := phase_distance cs z w
    rw [eq, show readout cs w - readout cs w = 0 by ext <;> simp <;> grind,
      show weight 0 = 0 by decide +kernel] at k
    rcases Rat.mul_eq_zero.mp k.symm with hu | hd
    · exact absurd (zero_weight _ (by rw [hu]; exact Rat.le_refl)) h
    · have he := zero_weight (z-w) (by rw [hd]; exact Rat.le_refl)
      have hr := congrArg Gauss.re he
      have hi := congrArg Gauss.im he
      rw [Gauss.re_sub, Gauss.re_zero] at hr
      rw [Gauss.im_sub, Gauss.im_zero] at hi
      ext <;> grind

end Universe.Interference
