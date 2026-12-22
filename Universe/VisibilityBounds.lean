/-
Limiti verificabili sull'interferenza per rami arbitrari.
Una fattorizzazione della matrice incrociata dà un limite valido per
tutte le porte, anche quando i due rami sono entrambi entangled.
-/
import Universe.RationalRecovery

namespace Universe.VisibilityBounds

open Universe.Ring Universe.RationalRecovery

variable {n m : Nat}

abbrev Matrix (n : Nat) := Fin n → Fin n → Gauss

private def sumG (s : List (Fin n)) (f : Fin n → Gauss) :=
  s.foldr (fun i a => f i + a) (0 : Gauss)

private theorem sum_zero (s : List (Fin n)) : sumG s (fun _ => 0) = 0 := by
  induction s with
  | nil => rfl
  | cons i l ih => exact (Gauss.zero_add _).trans ih

private theorem sum_add (s : List (Fin n)) (f g : Fin n → Gauss) :
    sumG s (fun i => f i + g i) = sumG s f + sumG s g := by
  induction s with
  | nil => exact (Gauss.zero_add _).symm
  | cons i l ih =>
    change f i + g i + sumG l _ = f i + sumG l f + (g i + sumG l g)
    rw [ih]
    ext <;> simp <;> grind

private theorem sum_mul (s : List (Fin n)) (a : Gauss) (f : Fin n → Gauss) :
    sumG s (fun i => a * f i) = a * sumG s f := by
  induction s with
  | nil => exact (Gauss.mul_zero _).symm
  | cons i l ih =>
    change a * f i + sumG l _ = a * (f i + sumG l f)
    rw [ih, Gauss.mul_add]

def act (W : Matrix n) (y : Col n) : Col n :=
  fun i => sumG (List.finRange n) fun j => W i j * y j

def pair (W G : Matrix n) :=
  sumG (List.finRange n) fun i => sumG (List.finRange n) fun j => W i j * G i j

structure Term (n : Nat) where
  x : Col n
  y : Col n
  d : Rat
  positive : 0 < d

def cross : List (Term n) → Matrix n
  | [] => fun _ _ => 0
  | t :: ts => fun i j => (⟨t.d,0⟩ : Gauss) * ((t.x i).conj * t.y j) + cross ts i j

def cost (f : Term n → Col n) : List (Term n) → Rat
  | [] => 0
  | t :: ts => t.d * (inner (f t) (f t)).re + cost f ts

def eval (W : Matrix n) : List (Term n) → Gauss
  | [] => 0
  | t :: ts => (⟨t.d,0⟩ : Gauss) * inner t.x (act W t.y) + eval W ts

theorem factor_signal (W : Matrix n) (ts : List (Term n)) :
    pair W (cross ts) = eval W ts := by
  induction ts with
  | nil => simp only [pair, cross, Gauss.mul_zero, sum_zero, eval]
  | cons t ts ih =>
    let d : Gauss := ⟨t.d,0⟩
    have e (i j : Fin n) : W i j * (d * ((t.x i).conj * t.y j) + cross ts i j) =
        d * ((t.x i).conj * (W i j * t.y j)) + W i j * cross ts i j := by
      rw [Gauss.mul_add, Gauss.mul_comm (W i j) (d * _)]
      simp only [Gauss.mul_assoc, Gauss.mul_comm (t.y j) (W i j)]
    change pair W (fun i j => d * ((t.x i).conj * t.y j) + cross ts i j) =
      d * inner t.x (act W t.y) + eval W ts
    rw [← ih]
    simp only [pair, e, sum_add, sum_mul]
    rfl

def branches (u v : Fin m → Col n) : List (Term n) :=
  (List.finRange m).map fun i => ⟨u i, v i, 1, by decide⟩

theorem state_signal (u v : Fin m → Col n) (W : Matrix n) :
    pair W (cross (branches u v)) = signal u (act W ∘ v) := by
  rw [factor_signal]
  change eval W ((List.finRange m).map _) =
    sumG (List.finRange m) (fun i => inner (u i) (act W (v i)))
  induction List.finRange m with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, eval, ih, show (⟨1,0⟩ : Gauss) = 1 by rfl, Gauss.one_mul]
    rfl

private theorem nonneg (ts : List (Term n)) (f : Term n → Col n) : 0 ≤ cost f ts := by
  induction ts with
  | nil => exact Rat.le_refl
  | cons t ts ih =>
    exact Rat.add_nonneg (Rat.mul_nonneg (Rat.le_of_lt t.positive) (inner_nonneg _)) ih

private theorem slack (W : Matrix n) (h : Unitary (act W)) (ts : List (Term n)) (z : Gauss) :
    0 ≤ cost Term.y ts + LocalRecovery.normSq z * cost Term.x ts -
        2 * (z.conj * eval W ts).re := by
  induction ts with
  | nil => simp [cost, eval, Gauss.mul_zero]; decide +kernel
  | cons t ts ih =>
    have e := inner_nonneg (diff (act W t.y) t.x z)
    rw [left, right, right, h.1, symm (act W t.y) t.x] at e
    have q := Rat.mul_nonneg (Rat.le_of_lt t.positive) e
    simp only [cost, eval]
    simp only [Gauss.conj, Gauss.re_sub, Gauss.re_mul, Gauss.im_mul, Gauss.re_add,
      Gauss.im_add, Gauss.im_sub, LocalRecovery.normSq] at q ih ⊢
    grind

theorem bound (W : Matrix n) (h : Unitary (act W)) (ts : List (Term n)) :
    LocalRecovery.normSq (eval W ts) ≤ cost Term.x ts * cost Term.y ts := by
  let a := cost Term.x ts
  let b := cost Term.y ts
  let p := LocalRecovery.normSq (eval W ts)
  have hh (r : Rat) : 0 ≤ b + (r*r*p)*a - 2*r*p := by
    have q := slack W h ts ((⟨r,0⟩ : Gauss) * eval W ts)
    unfold b p a
    simp [Gauss.conj, LocalRecovery.normSq] at q ⊢
    grind
  have ha : 0 ≤ a := nonneg _ _
  change p ≤ a*b
  by_cases hz : a = 0
  · by_cases hp : p = 0
    · rw [hp, hz, Rat.zero_mul]
      exact Rat.le_refl
    have he := hh ((b+1)/p)
    have hc : (b+1)/p*p = b+1 := Rat.div_mul_cancel hp
    have hb : 0 ≤ b := nonneg _ _
    rw [hz, Rat.mul_zero] at he
    rw [Rat.mul_assoc 2, hc] at he
    grind
  · have he := Rat.mul_nonneg ha (hh a⁻¹)
    have hc := Rat.mul_inv_cancel _ hz
    have eq : a * (b + (a⁻¹*a⁻¹*p)*a - 2*a⁻¹*p) = a*b - p := by
      calc
        _ = a*b + (a*a⁻¹)*(a*a⁻¹)*p - 2*(a*a⁻¹)*p := by grind
        _ = _ := by rw [hc]; grind
    rw [eq] at he
    grind

theorem upper (u v : Fin m → Col n) (ts : List (Term n))
    (certificate : cross ts = cross (branches u v))
    (W : Matrix n) (h : Unitary (act W)) :
    LocalRecovery.normSq (signal u (act W ∘ v)) ≤ cost Term.x ts * cost Term.y ts := by
  rw [← state_signal, ← certificate, factor_signal]
  exact bound W h ts

/-! Due rami entangled su due qubit. Le colonne sono indicizzate dal bit nascosto. -/
namespace Example

def u (i : Fin 2) : Col 2 := fun j =>
  if i ≠ j then 0 else if i.val = 0 then ⟨3/5,0⟩ else ⟨4/5,0⟩

def v (i : Fin 2) : Col 2 := fun j =>
  if i ≠ j then 0 else if i.val = 0 then ⟨4/5,0⟩ else ⟨0,3/5⟩

def gate : Matrix 2 := fun i j =>
  if i ≠ j then 0 else if i.val = 0 then 1 else -Gauss.i

private def terms : List (Term 2) :=
  [⟨fun i => if i.val = 0 then 1 else 0, fun i => if i.val = 0 then 1 else 0,
    12/25, by decide +kernel⟩,
   ⟨fun i => if i.val = 1 then 1 else 0, fun i => if i.val = 1 then Gauss.i else 0,
    12/25, by decide +kernel⟩]

private theorem action (x : Col 2) :
    act gate x 0 = x 0 ∧ act gate x 1 = -Gauss.i * x 1 := by
  change 1 * x 0 + (0 * x 1 + 0) = _ ∧ 0 * x 0 + (-Gauss.i * x 1 + 0) = _
  simp only [Gauss.one_mul, Gauss.zero_mul, Gauss.add_zero, Gauss.zero_add, and_self]

private theorem ip (x y : Col 2) :
    inner x y = (x 0).conj * y 0 + ((x 1).conj * y 1 + 0) := rfl

theorem gate_unitary : Unitary (act gate) := by
  constructor
  · intro x y
    rw [ip, ip, (action x).1, (action x).2, (action y).1, (action y).2]
    ext <;> simp [Gauss.conj] <;> grind
  · intro y
    let x : Col 2 := fun i => if i.val = 0 then y 0 else Gauss.i * y 1
    refine ⟨x, ?_⟩
    funext j
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl
    · exact (action x).1
    · rw [(action x).2]
      change -Gauss.i * (Gauss.i * y 1) = _
      rw [← Gauss.mul_assoc, show -Gauss.i * Gauss.i = 1 by decide +kernel, Gauss.one_mul]

theorem optimum :
    signal u u = 1 ∧ signal v v = 1 ∧
    LocalRecovery.normSq (signal u (act gate ∘ v)) = 576/625 ∧
    ∀ W, Unitary (act W) → LocalRecovery.normSq (signal u (act W ∘ v)) ≤ 576/625 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro W h
  have eq : cross terms = cross (branches u v) :=
    funext fun i => funext fun j => (show ∀ a b, cross terms a b =
      cross (branches u v) a b by decide +kernel) i j
  exact Rat.le_trans (upper u v terms eq W h) (by decide +kernel)

end Example
end Universe.VisibilityBounds
