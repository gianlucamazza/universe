/-
Un parametro di fase nell'isometria |0⟩ ↦ |00⟩, |1⟩ ↦ z |11⟩.
Ogni prova usa una preparazione fresca. Si può scegliere un solo registro
per prova. Le statistiche congiunte richiedono un diverso modello d'accesso.
-/
import Universe.Ring

namespace Universe.Identifiability

open Universe.Ring

def weight (a : Gauss) := a.re * a.re + a.im * a.im

/-- Lo stesso modulo quadro di `Universe.Ring.Gauss.normSq`. -/
theorem weight_eq (a : Gauss) : weight a = Gauss.normSq a := rfl

structure Phase where
  z : Gauss
  unit : weight z = 1

abbrev Input := Gauss × Gauss
abbrev Output := Bool → Bool → Gauss
abbrev Density := Bool → Bool → Gauss

def encode (p : Phase) (v : Input) : Output
  | false, false => v.1
  | true, true => v.2 * p.z
  | _, _ => 0

def localState (w : Output) (right : Bool) : Density :=
  let entry := fun i j => if right then w j i else w i j
  fun i j => entry i false * (entry j false).conj + entry i true * (entry j true).conj

private theorem abs_mul (a b : Gauss) : weight (a * b) = weight a * weight b := by
  simp only [weight, Gauss.re_mul, Gauss.im_mul]
  grind

theorem norm_preserved (p : Phase) (v : Input) :
    weight (encode p v false false) + weight (encode p v false true) +
    weight (encode p v true false) + weight (encode p v true true) =
    weight v.1 + weight v.2 := by
  simp only [encode, abs_mul, p.unit, show weight 0 = 0 by decide +kernel, Rat.add_zero, Rat.mul_one]

private theorem self (a : Gauss) : a * a.conj = ⟨weight a, 0⟩ := by
  ext <;> simp [Gauss.conj, weight] <;> grind

/-- Coincidono le matrici locali, anche per ingressi sbilanciati o complessi. -/
theorem local_equal (p q : Phase) (v : Input) (right : Bool) :
    localState (encode p v) right = localState (encode q v) right := by
  funext i j
  cases right <;> cases i <;> cases j <;>
    simp only [localState, encode, Bool.false_eq_true, ite_false, ite_true,
      show Gauss.conj 0 = 0 by rfl, Gauss.zero_mul, Gauss.mul_zero, self,
      abs_mul, p.unit, q.unit]

/-- Il protocollo dipende dalla storia pubblica, in ordine cronologico inverso.
La funzione di risposta è la stessa per tutte le fasi. -/
structure Trial where
  input : Input
  right : Bool
  read : Density → Bool → Rat

def pathWeight (p : Phase) (policy : List Bool → Trial) (past : List Bool) :
    List Bool → Rat
  | [] => 1
  | b :: rest =>
    let t := policy past
    t.read (localState (encode p t.input) t.right) b *
      pathWeight p policy (b :: past) rest

/-- Per risposte probabilistiche questi prodotti sono le probabilità dei cammini. -/
theorem adaptive_equal (p q : Phase) (policy : List Bool → Trial)
    (past future : List Bool) :
    pathWeight p policy past future = pathWeight q policy past future := by
  induction future generalizing past with
  | nil => rfl
  | cons b rest ih =>
    simp only [pathWeight]
    rw [local_equal p q, ih]

/-- X sul primo qubit e X oppure Y sul secondo. L'indice indica la riga. -/
def flip (useY : Bool) (w : Output) : Output :=
  fun i j =>
    let a := w (!i) (!j)
    if useY then (if j then Gauss.i else -Gauss.i) * a else a

def correlation (useY : Bool) (w : Output) : Gauss :=
  let term := fun i j => (w i j).conj * flip useY w i j
  term false false + term false true + term true false + term true true

def balanced : Input := (⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩)

theorem balanced_unit : weight balanced.1 + weight balanced.2 = 1 := by decide +kernel

def signature (p : Phase) : Rat × Rat :=
  let w := encode p balanced
  ((correlation false w).re, (correlation true w).re)

theorem reconstruct (p : Phase) : signature p = (p.z.re, p.z.im) := by
  apply Prod.ext <;>
    simp [signature, correlation, flip, balanced, encode, Gauss.conj] <;> grind

theorem identifiable (p q : Phase) (h : signature p = signature q) : p = q := by
  rw [reconstruct, reconstruct] at h
  have hz : p.z = q.z := Gauss.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  cases p
  cases q
  simp only [Phase.mk.injEq]
  exact hz

/-- Due fasi distinte con lo stesso XX e cammini locali identici. -/
theorem witness :
    ∃ p q : Phase, p ≠ q ∧ (signature p).1 = (signature q).1 ∧
      (signature p).2 ≠ (signature q).2 ∧
      ∀ policy past future, pathWeight p policy past future = pathWeight q policy past future := by
  let p : Phase := ⟨Gauss.i, by decide +kernel⟩
  let q : Phase := ⟨-Gauss.i, by decide +kernel⟩
  have diff : p.z.im ≠ q.z.im := by decide +kernel
  refine ⟨p, q, fun h => diff (congrArg (fun r : Phase => r.z.im) h), ?_, ?_,
    adaptive_equal p q⟩
  · rw [reconstruct, reconstruct]
    decide +kernel
  · rw [reconstruct, reconstruct]
    exact diff

end Universe.Identifiability
