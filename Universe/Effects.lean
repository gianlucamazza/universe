/-
Effetti diagonali razionali. L'additività è richiesta solo se la somma
rimane un effetto. La normalizzazione f(1,1) = 1 lascia un parametro
libero. La calibrazione sui proiettori lo determina.
-/
import Init.Data.Rat.Lemmas

namespace Universe.Effects

def Valid (x : Rat) : Prop := 0 ≤ x ∧ x ≤ 1

def Additive (f : Rat → Rat) : Prop :=
  ∀ x y, Valid x → Valid y → Valid (x + y) → f (x + y) = f x + f y

private theorem steps {f : Rat → Rat} (h : Additive f) (x : Rat) (hx : 0 ≤ x)
    (n : Nat) (bound : (n : Rat) * x ≤ 1) : f (n * x) = n * f x := by
  induction n with
  | zero =>
    have hz : Valid 0 := by
      unfold Valid
      decide
    have h0 := h 0 0 hz hz (by simpa only [Rat.add_zero, Rat.zero_add] using hz)
    simp at h0 ⊢
    grind
  | succ n ih =>
    rw [Rat.natCast_add, Rat.add_mul, Rat.add_mul, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul, Rat.one_mul]
    rw [Rat.natCast_add, Rat.add_mul, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul] at bound
    have hnx := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hx
    have small : (n : Rat) * x ≤ 1 := by grind
    rw [h _ _ ⟨hnx, small⟩ ⟨hx, by grind⟩ ⟨by grind, bound⟩, ih small]

/-- L'additività sull'intervallo basta a fissare la dipendenza da x. -/
theorem ray {f : Rat → Rat} (h : Additive f) (x : Rat) (hx : Valid x) :
    f x = x * f 1 := by
  let m := x.num.toNat
  let d := x.den
  let t := (d : Rat)⁻¹
  have hd : 0 < (d : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero x.den_nz)
  have ht := Rat.le_of_lt (Rat.inv_pos.mpr hd)
  have hdt : (d : Rat) * t = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hd)
  have hmt : (m : Rat) * t = x := by
    have hm : (m : Int) = x.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx.1)
    rw [← Rat.intCast_natCast m, hm]
    exact (Rat.mkRat_eq_div x.num x.den).symm.trans (Rat.mkRat_self x)
  have a := steps h t ht m (by rw [hmt]; exact hx.2)
  have b := steps h t ht d (by rw [hdt]; exact Rat.le_refl)
  rw [hmt] at a
  rw [hdt] at b
  rw [a, b, ← Rat.mul_assoc, ← hmt, Rat.mul_assoc (m : Rat) t (d : Rat), Rat.mul_comm t, hdt, Rat.mul_one]

def EffectAdditive (f : Rat → Rat → Rat) : Prop :=
  ∀ x y u v, Valid x → Valid y → Valid u → Valid v →
    Valid (x + u) → Valid (y + v) → f (x + u) (y + v) = f x y + f u v

private theorem zero_valid : Valid 0 := by
  unfold Valid
  decide
private theorem one_valid : Valid 1 := by
  unfold Valid
  decide

theorem diagonal (f : Rat → Rat → Rat) (h : EffectAdditive f)
    (x y : Rat) (hx : Valid x) (hy : Valid y) :
    f x y = x * f 1 0 + y * f 0 1 := by
  have left : Additive (fun z => f z 0) := by
    intro a b ha hb hab
    simpa only [Rat.add_zero, Rat.zero_add] using h a 0 b 0 ha zero_valid hb zero_valid hab (by simpa only [Rat.add_zero, Rat.zero_add] using zero_valid)
  have right : Additive (f 0) := by
    intro a b ha hb hab
    simpa only [Rat.add_zero, Rat.zero_add] using h 0 a 0 b zero_valid ha zero_valid hb (by simpa only [Rat.add_zero, Rat.zero_add] using zero_valid) hab
  have split := h x 0 0 y hx zero_valid zero_valid hy (by simpa only [Rat.add_zero, Rat.zero_add] using hx) (by simpa only [Rat.add_zero, Rat.zero_add] using hy)
  simp only [Rat.add_zero, Rat.zero_add] at split
  have a : f x 0 = x * f 1 0 := ray left x hx
  rw [split, a, ray right y hy]

/-- Calibrare un proiettore e l'identità determina ogni effetto diagonale. -/
theorem calibrated (f : Rat → Rat → Rat) (h : EffectAdditive f)
    (unit : f 1 1 = 1) (p : Rat) (basis : f 1 0 = p)
    (x y : Rat) (hx : Valid x) (hy : Valid y) :
    f x y = x * p + y * (1 - p) := by
  have total := diagonal f h 1 1 one_valid one_valid
  rw [unit, Rat.one_mul, Rat.one_mul, basis] at total
  have complement : f 0 1 = 1 - p := by grind
  rw [diagonal f h x y hx hy, basis, complement]

/-- Le proiezioni sulle due coordinate danno due assegnazioni positive
distinte, additive e normalizzate. Serve una calibrazione dello stato. -/
theorem nonunique :
    ∃ f g : Rat → Rat → Rat, EffectAdditive f ∧ EffectAdditive g ∧
      f 1 1 = 1 ∧ g 1 1 = 1 ∧ f 1 0 ≠ g 1 0 ∧
      ∀ x y, Valid x → Valid y → Valid (f x y) ∧ Valid (g x y) :=
  ⟨fun x _ => x, fun _ y => y,
    fun _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl,
    rfl, rfl, by decide, fun _ _ hx hy => ⟨hx, hy⟩⟩

/-- Il punto di riferimento α = 3/5 e β = −4i/5. La probabilità del
primo proiettore è un'ipotesi dichiarata, non una deduzione dalla norma. -/
theorem reference_point (f : Rat → Rat → Rat) (h : EffectAdditive f)
    (unit : f 1 1 = 1) (basis : f 1 0 = 9 / 25) (x y : Rat) (hx : Valid x) (hy : Valid y) :
    f x y = x * (9 / 25) + y * (16 / 25) := by
  rw [calibrated f h unit _ basis x y hx hy, show (1 : Rat) - 9 / 25 = 16 / 25 by decide_cbv]

end Universe.Effects
