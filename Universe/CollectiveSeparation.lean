/-
Tre copie di stati misti che non commutano: misure locali contro congiunte.

Le ipotesi sono `a = x + i y` e `b = x − i y`, con `y ≥ 0`. Una copia è
`ρ_a = [[1, conj a], [a, 1]] / 2`.

* Un effetto è PPT se ogni sua trasposta parziale su una copia è un effetto
  (`PPT`). Ogni strategia adattiva di quadrature, una per copia, con regola
  finale anche casuale, è un albero (`Tree`) e il suo effetto è PPT
  (`tree_ppt`). Lo stesso vale per ogni misura i cui elementi sono prodotti
  di operatori di rango uno, con un numero qualunque di esiti
  (`product_povm_ppt`).
* Se `y² + 2 x² ≤ 1`, ogni effetto PPT su tre copie ha
  `1 − W ≤ y (3 − y²) / 2` (`ppt_bound`). Il valore è raggiunto misurando Y
  su ogni copia e votando a maggioranza (`majority_value`). Quindi misure
  locali fissate, adattive e PPT hanno lo stesso ottimo (`local_optimum`).
  Il voto è anche una misura prodotto di rango uno con lo stesso valore
  (`majorityPovm_value`, `product_optimum`).
* Sul punto `a = (1 + i)/2`, `b = (1 − i)/2` l'ottimo locale è `11/16` e un
  proiettore congiunto razionale dà `1 − W = 1217/1744 > 11/16`
  (`joint_beats`, `separation`).
* Sullo stesso punto ogni effetto congiunto ha `1 − W ≤ 1/8 + Y` con
  `64 Y² ≤ 21` (`joint_spectrum`): sui reali l'ottimo è `(1 + √21)/8`.
  Nessun effetto razionale lo raggiunge (`joint_cut`, `joint_strict`,
  `no_root21`), e il
  proiettore razionale è vicino: `21 − 1/10000 < (8 (1 − W) − 1)² < 21`
  (`joint_near`).
* Fuori dalla regione `y² + 2 x² ≤ 1` il voto a maggioranza su Y non è
  l'ottimo locale: sul punto `a = (9 + 3i)/10` un albero adattivo dà
  `4719/10000` contro `873/2000` (`majority_not_optimal`).

Il certificato è duale: `ρ_a^{⊗3} − ρ_b^{⊗3} = Σ_t w_t (|x_t⟩⟨x_t|)^{Γ_t}`,
dove `Γ_t` è l'identità o una trasposta parziale. Per un effetto PPT ogni
termine con `w_t ≥ 0` vale al più `w_t ⟨x_t, x_t⟩` e ogni termine con
`w_t ≤ 0` al più zero.
-/
import Universe.CollectiveCommuting

namespace Universe.CollectiveSeparation

open Universe.Ring Universe.FiniteIdentifiability
open Universe.JointReaders (sq_nonneg le_of_sq)
open Universe.LocalRecovery (normSq normSq_nonneg)
open Universe.CollectiveMeasurements (half psd2)
open Universe.CollectiveCopies
open Universe.CollectiveCommuting (norm2_succ)

/-! ## Funzionali lineari sugli operatori -/

/-- `Σ_{ij} C_{ij} E_{ij}`. -/
def lin (n : Nat) (C E : Op) : Gauss := sumN n fun i => sumN n fun j => C i j * E i j

theorem lin_succ (n : Nat) (C E : Op) :
    lin (n + 1) C E = sum2 fun s => sum2 fun t => lin n (sub C s t) (sub E s t) := by
  simp only [lin, sumN, sum2, sumN_add, sub]

theorem lin_add (n : Nat) (A B E : Op) :
    lin n (fun i j => A i j + B i j) E = lin n A E + lin n B E := by
  simp only [lin, ← sumN_add]
  congr 1; funext i; congr 1; funext j
  ext <;> simp <;> grind

theorem lin_smul (n : Nat) (c : Gauss) (A E : Op) :
    lin n (fun i j => c * A i j) E = c * lin n A E := by
  simp only [lin, ← sumN_mul]
  congr 1; funext i; congr 1; funext j
  ext <;> simp <;> grind

theorem lin_add_right (n : Nat) (C A B : Op) :
    lin n C (fun i j => A i j + B i j) = lin n C A + lin n C B := by
  simp only [lin, ← sumN_add]
  congr 1; funext i; congr 1; funext j
  ext <;> simp <;> grind

theorem lin_smul_right (n : Nat) (c : Gauss) (C A : Op) :
    lin n C (fun i j => c * A i j) = c * lin n C A := by
  simp only [lin, ← sumN_mul]
  congr 1; funext i; congr 1; funext j
  ext <;> simp <;> grind

theorem lin_ext (n : Nat) (A B E : Op)
    (h : ∀ i j, i.length = n → j.length = n → A i j = B i j) : lin n A E = lin n B E := by
  apply sumN_ext
  intro i hi
  apply sumN_ext
  intro j hj
  rw [h i j hi hj]

theorem lin_zero (n : Nat) (E : Op) : lin n zeroOp E = 0 := by
  have := lin_smul n 0 zeroOp E
  have e : (fun i j => (0 : Gauss) * zeroOp i j) = zeroOp := by
    funext i j; exact Gauss.zero_mul _
  rw [e, Gauss.zero_mul] at this
  exact this

/-- `⟨u, E v⟩` è il funzionale con coefficienti `conj(u_i) v_j`. -/
theorem form_lin (n : Nat) (E : Op) (u v : Vec) :
    form n E u v = lin n (fun i j => (u i).conj * v j) E := by
  simp only [form, lin]
  congr 1; funext i; congr 1; funext j
  ext <;> simp <;> grind

/-- `(R^{⊗n})ᵀ`: il coefficiente di `E_{ij}` in `Tr(R^{⊗n} E)`. -/
def kron (R : M2) : Op
  | [], [] => 1
  | s :: i, t :: j => R t s * kron R i j
  | _, _ => 0

theorem trn_lin (R : M2) (n : Nat) (E : Op) : trn R n E = lin n (kron R) E := by
  induction n generalizing E with
  | zero =>
    simp only [trn, lin, sumN, kron]
    ext <;> simp <;> grind
  | succ n ih =>
    have e (s t : Bool) : sub (kron R) s t = fun i j => R t s * kron R i j := rfl
    have c : contr R E = fun i j =>
        (R false false * sub E false false i j + R false true * sub E true false i j) +
          (R true false * sub E false true i j + R true true * sub E true true i j) := rfl
    rw [trn, ih, lin_succ, c]
    simp only [sum2, e, lin_smul, lin_add_right, lin_smul_right]
    ext <;> simp <;> grind

/-- `1 − W` come funzionale lineare dell'effetto. -/
theorem gain_lin (a b : Gauss) (n : Nat) (E : Op) :
    1 - errorSum a b n E =
      (lin n (fun i j => kron (copy a) i j + (-1) * kron (copy b) i j) E).re := by
  rw [lin_add, lin_smul]
  simp only [errorSum, accept, trn_lin]
  simp
  grind

/-! ## Trasposta parziale -/

/-- Trasposta parziale sulla copia `k`. Oltre la lunghezza non fa nulla. -/
def ptr : Nat → Op → Op
  | 0, E, s :: i, t :: j => E (t :: i) (s :: j)
  | k + 1, E, s :: i, t :: j => ptr k (sub E s t) i j
  | _, E, i, j => E i j

/-- La trasposta parziale è un cambio di indici: passa dentro ogni
combinazione puntuale. -/
theorem ptr_map2 (f : Gauss → Gauss → Gauss) (k : Nat) (A B : Op) :
    ptr k (fun i j => f (A i j) (B i j)) = fun i j => f (ptr k A i j) (ptr k B i j) := by
  induction k generalizing A B with
  | zero =>
    funext i j
    cases i <;> cases j <;> rfl
  | succ k ih =>
    funext i j
    cases i with
    | nil => rfl
    | cons s i =>
      cases j with
      | nil => rfl
      | cons t j =>
        have e : sub (fun i j => f (A i j) (B i j)) s t =
            fun i j => f (sub A s t i j) (sub B s t i j) := rfl
        show ptr k (sub (fun i j => f (A i j) (B i j)) s t) i j = _
        rw [e, ih]
        rfl

theorem ptr_map (f : Gauss → Gauss) (k : Nat) (A : Op) :
    ptr k (fun i j => f (A i j)) = fun i j => f (ptr k A i j) :=
  ptr_map2 (fun x _ => f x) k A A

theorem ptr_const (k : Nat) (z : Gauss) : ptr k (fun _ _ => z) = fun _ _ => z := by
  induction k with
  | zero =>
    funext i j
    cases i <;> cases j <;> rfl
  | succ k ih =>
    funext i j
    cases i with
    | nil => rfl
    | cons s i =>
      cases j with
      | nil => rfl
      | cons t j =>
        show ptr k (sub (fun _ _ => z) s t) i j = z
        have e : sub (fun _ _ => z) s t = fun _ _ => z := rfl
        rw [e, ih]

theorem lin_ptr (k n : Nat) (C E : Op) : lin n C (ptr k E) = lin n (ptr k C) E := by
  induction k generalizing n C E with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      have e (A : Op) (s t : Bool) : sub (ptr 0 A) s t = sub A t s := rfl
      simp only [lin_succ, sum2, e]
      ext <;> simp <;> grind
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have e (A : Op) (s t : Bool) : sub (ptr (k + 1) A) s t = ptr k (sub A s t) := rfl
      simp only [lin_succ, sum2, e, ih]

/-- Nessuna trasposta, oppure la trasposta parziale sulla copia `k`. -/
def tw : Option Nat → Op → Op
  | none, E => E
  | some k, E => ptr k E

theorem lin_tw (n : Nat) (k : Option Nat) (C E : Op) :
    lin n C (tw k E) = lin n (tw k C) E := by
  cases k with
  | none => rfl
  | some k => exact lin_ptr k n C E

/-- `E` e tutte le sue trasposte parziali sono effetti. -/
def PPT (n : Nat) (E : Op) : Prop := ∀ k, Effect n (tw k E)

/-! ## Il certificato duale -/

/-- Un termine `± w (|v⟩⟨v|)^{Γ_k}`, con `w ≥ 0`. -/
structure Term where
  pos : Bool
  w : Rat
  k : Option Nat
  v : Vec

/-- I coefficienti di un termine come funzionale di `E`. -/
def cof (t : Term) : Op := fun i j =>
  (⟨if t.pos then t.w else -t.w, 0⟩ : Gauss) * tw t.k (fun i j => (t.v i).conj * t.v j) i j

def csum : List Term → Op
  | [] => zeroOp
  | t :: L => fun i j => cof t i j + csum L i j

/-- La somma dei termini positivi, ognuno con la sua norma. -/
def cap (n : Nat) : List Term → Rat
  | [] => 0
  | t :: L => (if t.pos then t.w * norm2 n t.v else 0) + cap n L

def Weights : List Term → Prop
  | [] => True
  | t :: L => 0 ≤ t.w ∧ Weights L

theorem lin_cof (n : Nat) (t : Term) (E : Op) :
    lin n (cof t) E =
      (⟨if t.pos then t.w else -t.w, 0⟩ : Gauss) * form n (tw t.k E) t.v t.v := by
  rw [form_lin, lin_tw]
  exact lin_smul n _ _ E

/-- Dualità debole: su un effetto PPT il funzionale vale al più `cap`. -/
theorem dual_bound (n : Nat) (L : List Term) (hw : Weights L) (E : Op) (hE : PPT n E) :
    (lin n (csum L) E).re ≤ cap n L := by
  induction L with
  | nil =>
    show (lin n zeroOp E).re ≤ 0
    rw [lin_zero]
    exact Rat.le_refl
  | cons t L ih =>
    have r := ih hw.2
    have w0 : 0 ≤ t.w := hw.1
    have lo := (hE t.k).nonneg t.v
    have hi := (hE t.k).le_one t.v
    have e : lin n (csum (t :: L)) E = lin n (cof t) E + lin n (csum L) E := lin_add n _ _ E
    rw [e, lin_cof]
    simp only [cap]
    cases hp : t.pos
    · have := Rat.mul_nonneg w0 lo
      simp
      grind
    · have := Rat.mul_le_mul_of_nonneg_left hi w0
      simp
      grind

/-! ## Strategie adattive come alberi -/

/-- Albero di decisione su copie successive. A ogni nodo una quadratura di
direzione `c`, scelta in base agli esiti precedenti; a ogni foglia la
probabilità di decidere `a`. -/
inductive Tree where
  | leaf (d : Rat)
  | node (c : Gauss) (plus minus : Tree)

/-- Il vettore `(1, ±c)` della quadratura di direzione `c`. -/
def qv (c : Gauss) (o s : Bool) : Gauss := if s then (if o then c else -c) else 1

/-- L'effetto dell'albero: `Π₊ ⊗ (ramo +) + Π₋ ⊗ (ramo −)` sulla prima copia. -/
def Tree.op : Tree → Op
  | .leaf d, _, _ => ⟨d, 0⟩
  | .node c p m, s :: i, t :: j =>
    half (qv c true s * (qv c true t).conj * p.op i j +
      qv c false s * (qv c false t).conj * m.op i j)
  | .node _ _ _, _, _ => 0

/-- Albero di profondità `n`, direzioni di modulo uno, foglie in `[0, 1]`. -/
def Tree.Valid : Tree → Nat → Prop
  | .leaf d, 0 => 0 ≤ d ∧ d ≤ 1
  | .node c p m, n + 1 => normSq c = 1 ∧ p.Valid n ∧ m.Valid n
  | _, _ => False

theorem tree_sub (c : Gauss) (p m : Tree) (s t : Bool) :
    sub (Tree.node c p m).op s t = fun i j =>
      (half (qv c true s * (qv c true t).conj)) * p.op i j +
        (half (qv c false s * (qv c false t).conj)) * m.op i j := by
  funext i j
  simp only [sub, Tree.op, half]
  ext <;> simp <;> grind

theorem form_comb (n : Nat) (E : Op) (u w : Vec) (c e : Gauss) :
    form n E (fun l => u l + c * w l) (fun l => u l + e * w l) =
      form n E u u + e * form n E u w + c.conj * form n E w u +
        c.conj * e * form n E w w := by
  have h1 := form_scale n 1 e E u w
  have h2 := form_scale n c 1 E w u
  have h3 := form_scale n c e E w w
  have o1 : (fun l => (1 : Gauss) * u l) = u := by funext l; exact Gauss.one_mul _
  rw [o1] at h1 h2
  rw [form_plus, h1, h2, h3]
  ext <;> simp [Gauss.conj] <;> grind

/-- La forma dell'albero sulla prima copia: metà della forma del ramo `+`
in `v₀ + conj(c) v₁` più metà di quella del ramo `−` in `v₀ − conj(c) v₁`. -/
theorem tree_form (c : Gauss) (p m : Tree) (n : Nat) (v : Vec) :
    form (n + 1) (Tree.node c p m).op v v =
      (⟨1/2, 0⟩ : Gauss) * form n p.op (fun l => tail v false l + c.conj * tail v true l)
          (fun l => tail v false l + c.conj * tail v true l) +
        (⟨1/2, 0⟩ : Gauss) * form n m.op (fun l => tail v false l + (-c.conj) * tail v true l)
          (fun l => tail v false l + (-c.conj) * tail v true l) := by
  rw [form_succ]
  simp only [sum2, tree_sub, form_add, form_smul, form_comb]
  ext <;> simp [qv, half, Gauss.conj] <;> grind

theorem norm2_comb (n : Nat) (u w : Vec) (c : Gauss) :
    norm2 n (fun l => u l + c * w l) + norm2 n (fun l => u l + (-c) * w l) =
      2 * (norm2 n u + normSq c * norm2 n w) := by
  induction n generalizing u w with
  | zero =>
    simp [norm2, sumN, Gauss.conj, normSq]
    grind
  | succ n ih =>
    have e (d : Gauss) (s : Bool) : tail (fun l => u l + d * w l) s =
        fun l => tail u s l + d * tail w s l := rfl
    have a := ih (tail u false) (tail w false)
    have b := ih (tail u true) (tail w true)
    simp only [norm2_succ, e]
    grind

/-- Un albero valido di profondità `n` è un effetto su `n` copie. -/
theorem tree_effect (t : Tree) (n : Nat) (h : t.Valid n) : Effect n t.op := by
  induction t generalizing n with
  | leaf d =>
    cases n with
    | zero =>
      have h' : 0 ≤ d ∧ d ≤ 1 := h
      refine ⟨fun v => ?_, fun v => ?_⟩
      · have := Rat.mul_nonneg h'.1 (normSq_nonneg (v []))
        simp [form, sumN, Tree.op, Gauss.conj, normSq] at this ⊢
        grind
      · have := Rat.mul_nonneg (show 0 ≤ 1 - d by grind) (normSq_nonneg (v []))
        simp [form, sumN, Tree.op, norm2, Gauss.conj, normSq] at this ⊢
        grind
    | succ n => exact (h : False).elim
  | node c p m ihp ihm =>
    cases n with
    | zero => exact (h : False).elim
    | succ n =>
      have h' : normSq c = 1 ∧ p.Valid n ∧ m.Valid n := h
      have ep := ihp n h'.2.1
      have em := ihm n h'.2.2
      have hc : normSq c.conj = 1 := by
        have := h'.1
        simp [normSq, Gauss.conj] at this ⊢
        grind
      refine ⟨fun v => ?_, fun v => ?_⟩
      · have a := ep.nonneg (fun l => tail v false l + c.conj * tail v true l)
        have b := em.nonneg (fun l => tail v false l + (-c.conj) * tail v true l)
        rw [tree_form]
        simp
        grind
      · have a := ep.le_one (fun l => tail v false l + c.conj * tail v true l)
        have b := em.le_one (fun l => tail v false l + (-c.conj) * tail v true l)
        have s := norm2_comb n (tail v false) (tail v true) c.conj
        rw [hc] at s
        rw [tree_form, norm2_succ]
        simp
        grind

/-- La trasposta parziale di un albero: la direzione al livello `k` è coniugata. -/
def Tree.pt : Nat → Tree → Tree
  | _, .leaf d => .leaf d
  | 0, .node c p m => .node c.conj p m
  | k + 1, .node c p m => .node c (Tree.pt k p) (Tree.pt k m)

theorem tree_ptr (t : Tree) (k : Nat) : ptr k t.op = (t.pt k).op := by
  induction t generalizing k with
  | leaf d =>
    have e : (Tree.leaf d).op = fun _ _ => ⟨d, 0⟩ := by funext i j; rfl
    have f : (Tree.leaf d).pt k = Tree.leaf d := by cases k <;> rfl
    rw [f, e, ptr_const]
  | node c p m ihp ihm =>
    cases k with
    | zero =>
      funext i j
      cases i with
      | nil => rfl
      | cons s i =>
        cases j with
        | nil => rfl
        | cons t j =>
          show (Tree.node c p m).op (t :: i) (s :: j) = (Tree.node c.conj p m).op (s :: i) (t :: j)
          simp only [Tree.op, half]
          cases s <;> cases t <;> ext <;> simp [qv, Gauss.conj] <;> grind
    | succ k =>
      funext i j
      cases i with
      | nil => rfl
      | cons s i =>
        cases j with
        | nil => rfl
        | cons t j =>
          have e := ptr_map2 (fun x y => (half (qv c true s * (qv c true t).conj)) * x +
            (half (qv c false s * (qv c false t).conj)) * y) k p.op m.op
          show ptr k (sub (Tree.node c p m).op s t) i j =
            (Tree.node c (p.pt k) (m.pt k)).op (s :: i) (t :: j)
          rw [tree_sub, e, ihp, ihm]
          simp only [Tree.op, half]
          ext <;> simp <;> grind

theorem pt_valid (t : Tree) (k n : Nat) (h : t.Valid n) : (t.pt k).Valid n := by
  induction t generalizing k n with
  | leaf d =>
    have f : (Tree.leaf d).pt k = Tree.leaf d := by cases k <;> rfl
    rw [f]
    exact h
  | node c p m ihp ihm =>
    cases n with
    | zero => exact (h : False).elim
    | succ n =>
      have h' : normSq c = 1 ∧ p.Valid n ∧ m.Valid n := h
      cases k with
      | zero =>
        refine ⟨?_, h'.2.1, h'.2.2⟩
        have := h'.1
        simp [normSq, Gauss.conj] at this ⊢
        grind
      | succ k => exact ⟨h'.1, ihp k n h'.2.1, ihm k n h'.2.2⟩

/-- Ogni strategia adattiva di quadrature è PPT. -/
theorem tree_ppt (t : Tree) (n : Nat) (h : t.Valid n) : PPT n t.op := by
  intro k
  cases k with
  | none => exact tree_effect t n h
  | some k =>
    show Effect n (ptr k t.op)
    rw [tree_ptr]
    exact tree_effect _ n (pt_valid t k n h)

/-- La probabilità di decidere `a` quando la coerenza è `a`. -/
def Tree.acc (a : Gauss) : Tree → Rat
  | .leaf d => d
  | .node c p m =>
    (1 + (c.conj * a).re) / 2 * p.acc a + (1 - (c.conj * a).re) / 2 * m.acc a

theorem tree_accept (a : Gauss) (t : Tree) (n : Nat) (h : t.Valid n) :
    trn (copy a) n t.op = ⟨t.acc a, 0⟩ := by
  induction t generalizing n with
  | leaf d =>
    cases n with
    | zero => rfl
    | succ n => exact (h : False).elim
  | node c p m ihp ihm =>
    cases n with
    | zero => exact (h : False).elim
    | succ n =>
      have h' : normSq c = 1 ∧ p.Valid n ∧ m.Valid n := h
      have hc := h'.1
      have e : contr (copy a) (Tree.node c p m).op = fun i j =>
          (⟨(1 + (c.conj * a).re) / 2, 0⟩ : Gauss) * p.op i j +
            (⟨(1 - (c.conj * a).re) / 2, 0⟩ : Gauss) * m.op i j := by
        funext i j
        simp only [contr, sum2, Tree.op, copy, half]
        simp [normSq] at hc
        ext <;> simp [qv, Gauss.conj] <;> grind
      rw [trn, e, trn_add, trn_smul, trn_smul, ihp n h'.2.1, ihm n h'.2.2]
      ext <;> simp [Tree.acc] <;> grind

/-- `1 − W` di una strategia adattiva è la differenza delle due probabilità. -/
theorem tree_gain (a b : Gauss) (t : Tree) (n : Nat) (h : t.Valid n) :
    1 - errorSum a b n t.op = t.acc a - t.acc b := by
  simp only [errorSum, accept, tree_accept a t n h, tree_accept b t n h]
  grind

/-! ## Il certificato per `a = x + i y`, `b = x − i y` -/

/-- Le potenze di `i`. -/
def ipow : Nat → Gauss
  | 0 => 1
  | 1 => Gauss.i
  | 2 => -1
  | _ => -Gauss.i

/-- Il numero di lettere diverse. -/
def mism : List Bool → List Bool → Nat
  | o :: os, s :: l => (if o = s then 0 else 1) + mism os l
  | _, _ => 0

/-- Parola `o` nella base Y, non normalizzata: `false ↦ (1, i)`, `true ↦ (i, 1)`.
La componente `l` è `i` elevato al numero di lettere diverse. -/
def yvec (o : List Bool) : Vec := fun l =>
  if o.length = l.length then ipow (mism o l % 4) else 0

/-- Scambia la lettera di posto `k`; oltre la lunghezza non fa nulla. -/
def flipAt : Nat → List Bool → List Bool
  | 0, b :: l => (!b) :: l
  | k + 1, b :: l => b :: flipAt k l
  | _, l => l

/-- Parola di tre lettere uguali a `neg`, con le lettere di posto `m` e `j`
scambiate; il valore `3` non scambia nulla. -/
def word (m : Nat) (neg : Bool) (j : Nat) : List Bool := flipAt j (flipAt m [neg, neg, neg])

/-- `|w⟩ + x (|w₀⟩ + |w₁⟩ + |w₂⟩)`: la parola e le tre a distanza uno. -/
def uvec (x : Rat) (m : Nat) (neg : Bool) : Vec := fun l =>
  yvec (word m neg 3) l +
    ⟨x, 0⟩ * (yvec (word m neg 0) l + yvec (word m neg 1) l + yvec (word m neg 2) l)

def gam (m : Nat) : Option Nat := if m < 3 then some m else none

/-- Un blocco del certificato: cinque termini sulle quattro parole con
maggioranza `neg`, trasposte sulla copia `m`. -/
def block (x y : Rat) (m : Nat) (neg : Bool) : List Term :=
  [⟨!neg, y / 64, gam m, uvec x m neg⟩,
    ⟨!neg, y * (1 + y * y) / 128, gam m, yvec (word m neg 3)⟩,
    ⟨!neg, y * (1 - y * y - 2 * (x * x)) / 128, gam m, yvec (word m neg 0)⟩,
    ⟨!neg, y * (1 - y * y - 2 * (x * x)) / 128, gam m, yvec (word m neg 1)⟩,
    ⟨!neg, y * (1 - y * y - 2 * (x * x)) / 128, gam m, yvec (word m neg 2)⟩]

def cert (x y : Rat) : List Term :=
  block x y 3 false ++ (block x y 3 true ++ (block x y 0 false ++ (block x y 0 true ++
    (block x y 1 false ++ (block x y 1 true ++ (block x y 2 false ++ block x y 2 true))))))

private theorem len3 (i : Index) (h : i.length = 3) : ∃ a b c, i = [a, b, c] := by
  match i, h with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

/-- La coppia di indici letta dalla trasposta parziale. -/
def pidx : Nat → Index → Index → Index × Index
  | 0, s :: i, t :: j => (t :: i, s :: j)
  | k + 1, s :: i, t :: j => (s :: (pidx k i j).1, t :: (pidx k i j).2)
  | _, i, j => (i, j)

def tidx : Option Nat → Index → Index → Index × Index
  | none, i, j => (i, j)
  | some k, i, j => pidx k i j

theorem ptr_idx (k : Nat) (E : Op) (i j : Index) :
    ptr k E i j = E (pidx k i j).1 (pidx k i j).2 := by
  induction k generalizing E i j with
  | zero => cases i <;> cases j <;> rfl
  | succ k ih =>
    cases i with
    | nil => rfl
    | cons s i =>
      cases j with
      | nil => rfl
      | cons t j =>
        show ptr k (sub E s t) i j = _
        rw [ih]
        rfl

theorem tw_idx (k : Option Nat) (E : Op) (i j : Index) :
    tw k E i j = E (tidx k i j).1 (tidx k i j).2 := by
  cases k with
  | none => rfl
  | some k => exact ptr_idx k E i j

/-- `(|v⟩⟨u|)ᵀ` dopo la trasposta parziale `k`. -/
def out (k : Option Nat) (u v : Vec) : Op := tw k (fun i j => (u i).conj * v j)

/-- I quattro coefficienti di un blocco, come polinomio in `x` e `y`:
il blocco vale `± (y / 128) (q₀ + x q₁ + x² q₂ + y² q₃)`. -/
def bqg (r : Nat) (k : Option Nat) (w s0 s1 s2 : Vec) : Op :=
  let s : Vec := fun l => s0 l + s1 l + s2 l
  let d : Op := fun i j => out k s0 s0 i j + out k s1 s1 i j + out k s2 s2 i j
  match r with
  | 0 => fun i j => out k w w i j + out k w w i j + out k w w i j + d i j
  | 1 => fun i j => out k w s i j + out k s w i j + (out k w s i j + out k s w i j)
  | 2 => fun i j => out k s s i j + out k s s i j - (d i j + d i j)
  | _ => fun i j => out k w w i j - d i j

theorem block_cof (x y : Rat) (pos : Bool) (k : Option Nat) (w s0 s1 s2 : Vec) (i j : Index) :
    csum [⟨pos, y / 64, k, fun l => w l + ⟨x, 0⟩ * (s0 l + s1 l + s2 l)⟩,
        ⟨pos, y * (1 + y * y) / 128, k, w⟩,
        ⟨pos, y * (1 - y * y - 2 * (x * x)) / 128, k, s0⟩,
        ⟨pos, y * (1 - y * y - 2 * (x * x)) / 128, k, s1⟩,
        ⟨pos, y * (1 - y * y - 2 * (x * x)) / 128, k, s2⟩] i j =
      (⟨if pos then y / 128 else -(y / 128), 0⟩ : Gauss) *
        (bqg 0 k w s0 s1 s2 i j + ⟨x, 0⟩ * bqg 1 k w s0 s1 s2 i j +
          ⟨x * x, 0⟩ * bqg 2 k w s0 s1 s2 i j + ⟨y * y, 0⟩ * bqg 3 k w s0 s1 s2 i j) := by
  simp only [csum, cof, zeroOp, bqg, out, tw_idx]
  generalize (tidx k i j).1 = I
  generalize (tidx k i j).2 = J
  cases pos <;> ext <;> simp [Gauss.conj] <;> grind

theorem csum_append (L M : List Term) (i j : Index) :
    csum (L ++ M) i j = csum L i j + csum M i j := by
  induction L with
  | nil => simp only [List.nil_append, csum, zeroOp]; ext <;> simp <;> grind
  | cons t L ih =>
    simp only [List.cons_append, csum, ih]
    ext <;> simp <;> grind

def bq (r m : Nat) (neg : Bool) : Op :=
  bqg r (gam m) (yvec (word m neg 3)) (yvec (word m neg 0)) (yvec (word m neg 1))
    (yvec (word m neg 2))

/-- I coefficienti costanti del certificato:
`csum = (y / 128) (A₀ + x A₁ + x² A₂ + y² A₃)`. -/
def acoef (r : Nat) : Op := fun i j =>
  (bq r 3 false i j - bq r 3 true i j) + (bq r 0 false i j - bq r 0 true i j) +
    ((bq r 1 false i j - bq r 1 true i j) + (bq r 2 false i j - bq r 2 true i j))

theorem cert_poly (x y : Rat) (i j : Index) :
    csum (cert x y) i j = (⟨y / 128, 0⟩ : Gauss) *
      (acoef 0 i j + ⟨x, 0⟩ * acoef 1 i j + ⟨x * x, 0⟩ * acoef 2 i j +
        ⟨y * y, 0⟩ * acoef 3 i j) := by
  have b (m : Nat) (neg : Bool) := block_cof x y (!neg) (gam m) (yvec (word m neg 3))
    (yvec (word m neg 0)) (yvec (word m neg 1)) (yvec (word m neg 2)) i j
  have e (m : Nat) (neg : Bool) : csum (block x y m neg) i j =
      (⟨if (!neg) = true then y / 128 else -(y / 128), 0⟩ : Gauss) *
        (bq 0 m neg i j + ⟨x, 0⟩ * bq 1 m neg i j +
          ⟨x * x, 0⟩ * bq 2 m neg i j + ⟨y * y, 0⟩ * bq 3 m neg i j) := b m neg
  simp only [cert, csum_append, e, acoef]
  ext <;> simp <;> grind

/-- Le parti di `2 ρ = I + x X + y Y`. -/
def pauli : Nat → M2
  | 0, s, t => if s = t then 1 else 0
  | 1, s, t => if s = t then 0 else 1
  | _, s, t => if s = t then 0 else if s then Gauss.i else -Gauss.i

def kron3 (a b c : Nat) : Op
  | [s1, s2, s3], [t1, t2, t3] => pauli a t1 s1 * pauli b t2 s2 * pauli c t3 s3
  | _, _ => 0

/-- I coefficienti di
`(ρ_a^{⊗3} − ρ_b^{⊗3})ᵀ = (y / 128) (D₀ + x D₁ + x² D₂ + y² D₃)`. -/
def dcoef : Nat → Op
  | 0 => fun i j => ⟨32, 0⟩ * (kron3 2 0 0 i j + kron3 0 2 0 i j + kron3 0 0 2 i j)
  | 1 => fun i j => ⟨32, 0⟩ * (kron3 2 1 0 i j + kron3 2 0 1 i j + kron3 1 2 0 i j +
      kron3 0 2 1 i j + kron3 1 0 2 i j + kron3 0 1 2 i j)
  | 2 => fun i j => ⟨32, 0⟩ * (kron3 2 1 1 i j + kron3 1 2 1 i j + kron3 1 1 2 i j)
  | _ => fun i j => ⟨32, 0⟩ * kron3 2 2 2 i j

theorem copy_pauli (x y : Rat) (s t : Bool) :
    copy ⟨x, y⟩ s t =
      (⟨1/2, 0⟩ : Gauss) * (pauli 0 s t + ⟨x, 0⟩ * pauli 1 s t + ⟨y, 0⟩ * pauli 2 s t) := by
  cases s <;> cases t <;> ext <;> simp [copy, pauli, half, Gauss.conj, Gauss.i] <;> grind

private theorem cube (x y : Rat) (a1 b1 c1 a2 b2 c2 a3 b3 c3 : Gauss) :
    (a1 + ⟨x, 0⟩ * b1 + ⟨y, 0⟩ * c1) * (a2 + ⟨x, 0⟩ * b2 + ⟨y, 0⟩ * c2) *
          (a3 + ⟨x, 0⟩ * b3 + ⟨y, 0⟩ * c3) +
        (-1) * ((a1 + ⟨x, 0⟩ * b1 + ⟨-y, 0⟩ * c1) * (a2 + ⟨x, 0⟩ * b2 + ⟨-y, 0⟩ * c2) *
          (a3 + ⟨x, 0⟩ * b3 + ⟨-y, 0⟩ * c3)) =
      (⟨y, 0⟩ : Gauss) * (2 * (c1 * a2 * a3 + a1 * c2 * a3 + a1 * a2 * c3) +
        ⟨x, 0⟩ * (2 * (c1 * b2 * a3 + c1 * a2 * b3 + b1 * c2 * a3 + a1 * c2 * b3 +
          b1 * a2 * c3 + a1 * b2 * c3)) +
        ⟨x * x, 0⟩ * (2 * (c1 * b2 * b3 + b1 * c2 * b3 + b1 * b2 * c3)) +
        ⟨y * y, 0⟩ * (2 * (c1 * c2 * c3))) := by
  ext <;> simp <;> grind

theorem delta_poly (x y : Rat) (i j : Index) (hi : i.length = 3) (hj : j.length = 3) :
    kron (copy ⟨x, y⟩) i j + (-1) * kron (copy ⟨x, -y⟩) i j = (⟨y / 128, 0⟩ : Gauss) *
      (dcoef 0 i j + ⟨x, 0⟩ * dcoef 1 i j + ⟨x * x, 0⟩ * dcoef 2 i j +
        ⟨y * y, 0⟩ * dcoef 3 i j) := by
  obtain ⟨s1, s2, s3, rfl⟩ := len3 i hi
  obtain ⟨t1, t2, t3, rfl⟩ := len3 j hj
  have e8 (p q r : Gauss) : (⟨1/2, 0⟩ : Gauss) * p * ((⟨1/2, 0⟩ : Gauss) * q *
      ((⟨1/2, 0⟩ : Gauss) * r * 1)) = ⟨1/8, 0⟩ * (p * q * r) := by
    ext <;> simp <;> grind
  have c := cube x y (pauli 0 t1 s1) (pauli 1 t1 s1) (pauli 2 t1 s1) (pauli 0 t2 s2)
    (pauli 1 t2 s2) (pauli 2 t2 s2) (pauli 0 t3 s3) (pauli 1 t3 s3) (pauli 2 t3 s3)
  simp only [kron, dcoef, kron3, copy_pauli, e8]
  generalize (pauli 0 t1 s1 + ⟨x, 0⟩ * pauli 1 t1 s1 + ⟨y, 0⟩ * pauli 2 t1 s1) *
    (pauli 0 t2 s2 + ⟨x, 0⟩ * pauli 1 t2 s2 + ⟨y, 0⟩ * pauli 2 t2 s2) *
    (pauli 0 t3 s3 + ⟨x, 0⟩ * pauli 1 t3 s3 + ⟨y, 0⟩ * pauli 2 t3 s3) = P at c ⊢
  generalize (pauli 0 t1 s1 + ⟨x, 0⟩ * pauli 1 t1 s1 + ⟨-y, 0⟩ * pauli 2 t1 s1) *
    (pauli 0 t2 s2 + ⟨x, 0⟩ * pauli 1 t2 s2 + ⟨-y, 0⟩ * pauli 2 t2 s2) *
    (pauli 0 t3 s3 + ⟨x, 0⟩ * pauli 1 t3 s3 + ⟨-y, 0⟩ * pauli 2 t3 s3) = Q at c ⊢
  generalize pauli 2 t1 s1 * pauli 0 t2 s2 * pauli 0 t3 s3 +
    pauli 0 t1 s1 * pauli 2 t2 s2 * pauli 0 t3 s3 +
    pauli 0 t1 s1 * pauli 0 t2 s2 * pauli 2 t3 s3 = K0 at c ⊢
  generalize pauli 2 t1 s1 * pauli 1 t2 s2 * pauli 0 t3 s3 +
    pauli 2 t1 s1 * pauli 0 t2 s2 * pauli 1 t3 s3 +
    pauli 1 t1 s1 * pauli 2 t2 s2 * pauli 0 t3 s3 +
    pauli 0 t1 s1 * pauli 2 t2 s2 * pauli 1 t3 s3 +
    pauli 1 t1 s1 * pauli 0 t2 s2 * pauli 2 t3 s3 +
    pauli 0 t1 s1 * pauli 1 t2 s2 * pauli 2 t3 s3 = K1 at c ⊢
  generalize pauli 2 t1 s1 * pauli 1 t2 s2 * pauli 1 t3 s3 +
    pauli 1 t1 s1 * pauli 2 t2 s2 * pauli 1 t3 s3 +
    pauli 1 t1 s1 * pauli 1 t2 s2 * pauli 2 t3 s3 = K2 at c ⊢
  generalize pauli 2 t1 s1 * pauli 2 t2 s2 * pauli 2 t3 s3 = K3 at c ⊢
  have cr := congrArg Gauss.re c
  have ci := congrArg Gauss.im c
  simp at cr ci
  ext <;> simp <;> grind

theorem coef_all : ∀ s1 s2 s3 t1 t2 t3 : Bool,
    acoef 0 [s1, s2, s3] [t1, t2, t3] = dcoef 0 [s1, s2, s3] [t1, t2, t3] ∧
      acoef 1 [s1, s2, s3] [t1, t2, t3] = dcoef 1 [s1, s2, s3] [t1, t2, t3] ∧
      acoef 2 [s1, s2, s3] [t1, t2, t3] = dcoef 2 [s1, s2, s3] [t1, t2, t3] ∧
      acoef 3 [s1, s2, s3] [t1, t2, t3] = dcoef 3 [s1, s2, s3] [t1, t2, t3] := by
  decide +kernel

/-- L'identità del certificato: `(ρ_a^{⊗3} − ρ_b^{⊗3})ᵀ` è la somma dei termini. -/
theorem cert_eq (x y : Rat) (i j : Index) (hi : i.length = 3) (hj : j.length = 3) :
    kron (copy ⟨x, y⟩) i j + (-1) * kron (copy ⟨x, -y⟩) i j = csum (cert x y) i j := by
  rw [delta_poly x y i j hi hj, cert_poly]
  obtain ⟨s1, s2, s3, rfl⟩ := len3 i hi
  obtain ⟨t1, t2, t3, rfl⟩ := len3 j hj
  obtain ⟨e0, e1, e2, e3⟩ := coef_all s1 s2 s3 t1 t2 t3
  rw [e0, e1, e2, e3]

theorem weights_append (L M : List Term) (hL : Weights L) (hM : Weights M) :
    Weights (L ++ M) := by
  induction L with
  | nil => exact hM
  | cons t L ih => exact ⟨hL.1, ih hL.2⟩

theorem cap_append (n : Nat) (L M : List Term) : cap n (L ++ M) = cap n L + cap n M := by
  induction L with
  | nil => simp only [List.nil_append, cap]; grind
  | cons t L ih => simp only [List.cons_append, cap, ih]; grind

theorem block_weights (x y : Rat) (y0 : 0 ≤ y) (h : y * y + 2 * (x * x) ≤ 1) (m : Nat)
    (neg : Bool) : Weights (block x y m neg) := by
  have h1 : 0 ≤ y / 64 := by grind
  have h2 : 0 ≤ y * (1 + y * y) / 128 := by
    have := Rat.mul_nonneg y0 (Rat.mul_nonneg y0 y0)
    grind
  have h3 : 0 ≤ y * (1 - y * y - 2 * (x * x)) / 128 := by
    have := Rat.mul_nonneg y0 (show 0 ≤ 1 - y * y - 2 * (x * x) by grind)
    grind
  exact ⟨h1, h2, h3, h3, h3, trivial⟩

theorem cert_weights (x y : Rat) (y0 : 0 ≤ y) (h : y * y + 2 * (x * x) ≤ 1) :
    Weights (cert x y) := by
  have b := block_weights x y y0 h
  exact weights_append _ _ (b 3 false) (weights_append _ _ (b 3 true)
    (weights_append _ _ (b 0 false) (weights_append _ _ (b 0 true)
      (weights_append _ _ (b 1 false) (weights_append _ _ (b 1 true)
        (weights_append _ _ (b 2 false) (b 2 true)))))))

theorem block_cap (x y : Rat) (m : Nat) (hm : m < 4) :
    cap 3 (block x y m false) = y * (3 - y * y) / 8 ∧ cap 3 (block x y m true) = 0 := by
  have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_⟩ <;>
      simp [block, cap, norm2, sumN, sum2, uvec, yvec, mism, ipow, word, flipAt, Gauss.conj,
        Gauss.i] <;>
        grind

theorem cert_cap (x y : Rat) : cap 3 (cert x y) = y * (3 - y * y) / 2 := by
  have b0 := block_cap x y 0 (by decide)
  have b1 := block_cap x y 1 (by decide)
  have b2 := block_cap x y 2 (by decide)
  have b3 := block_cap x y 3 (by decide)
  simp only [cert, cap_append, b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
  grind

/-- Tre copie di `a = x + i y` e `b = x − i y`, con `y ≥ 0` e `y² + 2 x² ≤ 1`:
ogni effetto PPT ha `1 − W ≤ y (3 − y²) / 2`. -/
theorem ppt_bound (x y : Rat) (y0 : 0 ≤ y) (h : y * y + 2 * (x * x) ≤ 1) (E : Op)
    (hE : PPT 3 E) : 1 - errorSum ⟨x, y⟩ ⟨x, -y⟩ 3 E ≤ y * (3 - y * y) / 2 := by
  have d := dual_bound 3 (cert x y) (cert_weights x y y0 h) E hE
  rw [cert_cap] at d
  rw [gain_lin, lin_ext 3 _ (csum (cert x y)) E (cert_eq x y)]
  exact d

/-- Ogni strategia adattiva di tre quadrature obbedisce allo stesso limite. -/
theorem adaptive_bound (x y : Rat) (y0 : 0 ≤ y) (h : y * y + 2 * (x * x) ≤ 1) (t : Tree)
    (ht : t.Valid 3) : 1 - errorSum ⟨x, y⟩ ⟨x, -y⟩ 3 t.op ≤ y * (3 - y * y) / 2 :=
  ppt_bound x y y0 h t.op (tree_ppt t 3 ht)

/-! ## Y su ogni copia e voto a maggioranza -/

/-- Y su ogni copia; si decide `a` se almeno due esiti sono `+1`. -/
def majority : Tree :=
  .node Gauss.i
    (.node Gauss.i (.node Gauss.i (.leaf 1) (.leaf 1)) (.node Gauss.i (.leaf 1) (.leaf 0)))
    (.node Gauss.i (.node Gauss.i (.leaf 1) (.leaf 0)) (.node Gauss.i (.leaf 0) (.leaf 0)))

theorem majority_valid : majority.Valid 3 := by
  simp only [majority, Tree.Valid]
  decide +kernel

/-- Il voto a maggioranza dà `1 − W = y (3 − y²) / 2`, per ogni `x` e `y`. -/
theorem majority_value (x y : Rat) :
    1 - errorSum ⟨x, y⟩ ⟨x, -y⟩ 3 majority.op = y * (3 - y * y) / 2 := by
  rw [tree_gain _ _ _ 3 majority_valid]
  simp [majority, Tree.acc, Gauss.conj, Gauss.i]
  grind

/-- L'ottimo locale: misure fissate, adattive e PPT coincidono. -/
theorem local_optimum (x y : Rat) (y0 : 0 ≤ y) (h : y * y + 2 * (x * x) ≤ 1) :
    PPT 3 majority.op ∧
      ∀ E, PPT 3 E → errorSum ⟨x, y⟩ ⟨x, -y⟩ 3 majority.op ≤ errorSum ⟨x, y⟩ ⟨x, -y⟩ 3 E := by
  refine ⟨tree_ppt _ 3 majority_valid, fun E hE => ?_⟩
  have b := ppt_bound x y y0 h E hE
  have v := majority_value x y
  grind

/-! ## Misure con molti esiti -/

theorem tw_map2 (f : Gauss → Gauss → Gauss) (k : Option Nat) (A B : Op) :
    tw k (fun i j => f (A i j) (B i j)) = fun i j => f (tw k A i j) (tw k B i j) := by
  cases k with
  | none => rfl
  | some k => exact ptr_map2 f k A B

theorem pidx_length (k : Nat) (i j : Index) :
    (pidx k i j).1.length = i.length ∧ (pidx k i j).2.length = j.length := by
  induction k generalizing i j with
  | zero => cases i <;> cases j <;> simp [pidx]
  | succ k ih =>
    cases i with
    | nil => simp [pidx]
    | cons s i =>
      cases j with
      | nil => simp [pidx]
      | cons t j =>
        have := ih i j
        simp [pidx, this]

theorem tw_ext (k : Option Nat) (n : Nat) (A B : Op)
    (h : ∀ i j, i.length = n → j.length = n → A i j = B i j) (i j : Index)
    (hi : i.length = n) (hj : j.length = n) : tw k A i j = tw k B i j := by
  cases k with
  | none => exact h i j hi hj
  | some k =>
    have l := pidx_length k i j
    show ptr k A i j = ptr k B i j
    rw [ptr_idx, ptr_idx]
    exact h _ _ (by rw [l.1, hi]) (by rw [l.2, hj])

theorem ptr_one (k : Nat) : ptr k one = one := by
  induction k with
  | zero =>
    funext i j
    cases i with
    | nil => rfl
    | cons s i =>
      cases j with
      | nil => rfl
      | cons t j =>
        show one (t :: i) (s :: j) = one (s :: i) (t :: j)
        cases s <;> cases t <;> simp [one]
  | succ k ih =>
    funext i j
    cases i with
    | nil => rfl
    | cons s i =>
      cases j with
      | nil => rfl
      | cons t j =>
        have e1 : sub one false false = one := by funext i j; simp [sub, one]
        have e2 : sub one true true = one := by funext i j; simp [sub, one]
        have e3 : sub one false true = fun _ _ => 0 := by funext i j; simp [sub, one]
        have e4 : sub one true false = fun _ _ => 0 := by funext i j; simp [sub, one]
        show ptr k (sub one s t) i j = one (s :: i) (t :: j)
        cases s <;> cases t <;> simp [e1, e2, e3, e4, ih, ptr_const, one]

/-- La misura con ogni elemento trasposto sulla copia `k`. -/
def twL (k : Option Nat) (L : List (Op × Bool)) : List (Op × Bool) :=
  L.map fun p => (tw k p.1, p.2)

theorem tw_merge (k : Option Nat) (L : List (Op × Bool)) (g : Bool) :
    tw k (merge L g) = merge (twL k L) g := by
  induction L with
  | nil =>
    show tw k zeroOp = zeroOp
    cases k with
    | none => rfl
    | some k => exact ptr_const k 0
  | cons p L ih =>
    simp only [twL, List.map, merge, total] at ih ⊢
    split
    · rw [← ih]
      exact tw_map2 (· + ·) k p.1 _
    · exact ih

/-- Una misura i cui elementi hanno trasposte parziali non negative si riduce
a un effetto PPT, con qualunque numero di esiti e qualunque regola. -/
theorem povm_ppt (n : Nat) (L : List (Op × Bool)) (h : Povm n L)
    (hk : ∀ k, ∀ p ∈ L, ∀ v, 0 ≤ (form n (tw k p.1) v v).re) : PPT n (merge L true) := by
  intro k
  rw [tw_merge]
  refine povm_effect n _ ⟨?_, ?_⟩
  · intro p hp v
    simp only [twL, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hk k q hq v
  · intro i j hi hj
    rw [← tw_merge, ← tw_merge]
    have e := tw_ext k n (fun i j => merge L true i j + merge L false i j) one h.full i j hi hj
    rw [tw_map2 (· + ·)] at e
    have e' : tw k (merge L true) i j + tw k (merge L false) i j = tw k one i j := e
    rw [e']
    cases k with
    | none => rfl
    | some k =>
      show ptr k one i j = one i j
      rw [ptr_one]

/-- Vettore prodotto `f₁ ⊗ f₂ ⊗ …`. -/
def prodv : List (Bool → Gauss) → Vec
  | [], [] => 1
  | f :: fs, s :: l => f s * prodv fs l
  | _, _ => 0

def conjAt : Nat → List (Bool → Gauss) → List (Bool → Gauss)
  | 0, f :: fs => (fun s => (f s).conj) :: fs
  | k + 1, f :: fs => f :: conjAt k fs
  | _, fs => fs

/-- La trasposta parziale di `c |f₁ ⊗ f₂ ⊗ …⟩⟨…|` coniuga il fattore `k`. -/
theorem rank1_pidx (k : Nat) (c : Rat) (fs : List (Bool → Gauss)) (i j : Index) :
    rank1 c (prodv fs) (pidx k i j).1 (pidx k i j).2 = rank1 c (prodv (conjAt k fs)) i j := by
  induction k generalizing fs i j with
  | zero =>
    cases fs with
    | nil => cases i <;> cases j <;> rfl
    | cons f fs =>
      cases i with
      | nil => simp only [pidx, conjAt, rank1, prodv]; ext <;> simp
      | cons s i =>
        cases j with
        | nil => simp only [pidx, conjAt, rank1, prodv]; ext <;> simp [Gauss.conj]
        | cons t j =>
          simp only [pidx, conjAt, rank1, prodv]
          ext <;> simp [Gauss.conj] <;> grind
  | succ k ih =>
    cases fs with
    | nil => cases i <;> cases j <;> rfl
    | cons f fs =>
      cases i with
      | nil => simp only [pidx, conjAt, rank1, prodv]; ext <;> simp
      | cons s i =>
        cases j with
        | nil => simp only [pidx, conjAt, rank1, prodv]; ext <;> simp [Gauss.conj]
        | cons t j =>
          have h := ih fs i j
          have l (X : Vec) (I J : Index) : rank1 c (fun l => match l with
              | [] => 0
              | u :: l => f u * X l) (s :: I) (t :: J) =
              (f s * (f t).conj) * rank1 c X I J := by
            simp only [rank1]
            ext <;> simp [Gauss.conj] <;> grind
          have e (gs : List (Bool → Gauss)) : prodv (f :: gs) = fun l => match l with
              | [] => 0
              | u :: l => f u * prodv gs l := by
            funext l
            cases l <;> rfl
          show rank1 c (prodv (f :: fs)) (s :: (pidx k i j).1) (t :: (pidx k i j).2) =
            rank1 c (prodv (f :: conjAt k fs)) (s :: i) (t :: j)
          rw [e, e, l, l, h]

/-- Una misura i cui elementi sono multipli non negativi di proiettori su
vettori prodotto, con un numero qualunque di esiti, si riduce a un effetto
PPT. Le misure locali con elementi di rango uno hanno questa forma; la
riduzione del caso generale non è dimostrata qui. -/
theorem product_povm_ppt (n : Nat) (L : List (Op × Bool)) (h : Povm n L)
    (hp : ∀ p ∈ L, ∃ c fs, 0 ≤ c ∧ p.1 = rank1 c (prodv fs)) : PPT n (merge L true) := by
  refine povm_ppt n L h fun k p hq v => ?_
  obtain ⟨c, fs, c0, e⟩ := hp p hq
  cases k with
  | none => exact h.nonneg p hq v
  | some k =>
    have t : tw (some k) p.1 = rank1 c (prodv (conjAt k fs)) := by
      funext i j
      rw [e]
      show ptr k (rank1 c (prodv fs)) i j = _
      rw [ptr_idx]
      exact rank1_pidx k c fs i j
    rw [t]
    exact rank1_nonneg n c _ c0 v

/-- Il limite locale per misure prodotto con un numero qualunque di esiti. -/
theorem product_povm_bound (x y : Rat) (y0 : 0 ≤ y) (h : y * y + 2 * (x * x) ≤ 1)
    (L : List (Op × Bool)) (hL : Povm 3 L)
    (hp : ∀ p ∈ L, ∃ c fs, 0 ≤ c ∧ p.1 = rank1 c (prodv fs)) :
    1 - povmError ⟨x, y⟩ ⟨x, -y⟩ 3 L ≤ y * (3 - y * y) / 2 := by
  rw [povm_error _ _ 3 L hL]
  exact ppt_bound x y y0 h _ (product_povm_ppt 3 L hL hp)

/-- Il fattore di un elemento prodotto: l'autovettore di Y per l'esito `o`. -/
def yfac (o : Bool) : Bool → Gauss := qv Gauss.i o

/-- Il voto a maggioranza su Y come misura prodotto a otto esiti: un elemento
di rango uno `(1/8) |f₁ ⊗ f₂ ⊗ f₃⟩⟨…|` per ogni terna di esiti, con la regola
"almeno due `+1`". -/
def majorityPovm : List (Op × Bool) :=
  [true, false].flatMap fun o1 => [true, false].flatMap fun o2 => [true, false].map fun o3 =>
    (rank1 (1/8) (prodv [yfac o1, yfac o2, yfac o3]), (o1 && o2) || (o1 && o3) || (o2 && o3))

theorem majorityPovm_product :
    ∀ p ∈ majorityPovm, ∃ c fs, 0 ≤ c ∧ p.1 = rank1 c (prodv fs) := by
  intro p hp
  simp only [majorityPovm, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨o1, -, o2, -, o3, -, rfl⟩ := hp
  exact ⟨1/8, _, by decide +kernel, rfl⟩

theorem majorityPovm_full : ∀ s1 s2 s3 t1 t2 t3 : Bool,
    merge majorityPovm true [s1, s2, s3] [t1, t2, t3] +
      merge majorityPovm false [s1, s2, s3] [t1, t2, t3] = one [s1, s2, s3] [t1, t2, t3] := by
  decide +kernel

theorem majorityPovm_op : ∀ s1 s2 s3 t1 t2 t3 : Bool,
    merge majorityPovm true [s1, s2, s3] [t1, t2, t3] = majority.op [s1, s2, s3] [t1, t2, t3] := by
  decide +kernel

theorem majorityPovm_valid : Povm 3 majorityPovm := by
  refine ⟨fun p hp v => ?_, fun i j hi hj => ?_⟩
  · obtain ⟨c, fs, c0, e⟩ := majorityPovm_product p hp
    rw [e]
    exact rank1_nonneg 3 c _ c0 v
  · obtain ⟨s1, s2, s3, rfl⟩ := len3 i hi
    obtain ⟨t1, t2, t3, rfl⟩ := len3 j hj
    exact majorityPovm_full s1 s2 s3 t1 t2 t3

/-- Il voto a maggioranza su Y è una misura prodotto di rango uno e ha lo
stesso valore dell'albero: `1 − W = y (3 − y²) / 2`. -/
theorem majorityPovm_value (x y : Rat) :
    1 - povmError ⟨x, y⟩ ⟨x, -y⟩ 3 majorityPovm = y * (3 - y * y) / 2 := by
  have e (c : Gauss) : trn (copy c) 3 (merge majorityPovm true) = trn (copy c) 3 majority.op :=
    trn_ext _ 3 _ _ fun i j hi hj => by
      obtain ⟨s1, s2, s3, rfl⟩ := len3 i hi
      obtain ⟨t1, t2, t3, rfl⟩ := len3 j hj
      exact majorityPovm_op s1 s2 s3 t1 t2 t3
  rw [povm_error _ _ 3 _ majorityPovm_valid, ← majority_value x y]
  simp only [errorSum, accept, e]

/-- Nella regione il voto a maggioranza è ottimo fra le misure prodotto di
rango uno con un numero qualunque di esiti e una regola qualunque: misure
fissate, adattive, prodotto e PPT hanno lo stesso ottimo. -/
theorem product_optimum (x y : Rat) (y0 : 0 ≤ y) (h : y * y + 2 * (x * x) ≤ 1) :
    Povm 3 majorityPovm ∧
      (∀ p ∈ majorityPovm, ∃ c fs, 0 ≤ c ∧ p.1 = rank1 c (prodv fs)) ∧
      ∀ L, Povm 3 L → (∀ p ∈ L, ∃ c fs, 0 ≤ c ∧ p.1 = rank1 c (prodv fs)) →
        povmError ⟨x, y⟩ ⟨x, -y⟩ 3 majorityPovm ≤ povmError ⟨x, y⟩ ⟨x, -y⟩ 3 L := by
  refine ⟨majorityPovm_valid, majorityPovm_product, fun L hL hp => ?_⟩
  have b := product_povm_bound x y y0 h L hL hp
  have v := majorityPovm_value x y
  grind

/-! ## Un effetto congiunto che fa meglio -/

/-- Vettore di tre qubit dato dalle otto componenti, in ordine binario. -/
def tab (z0 z1 z2 z3 z4 z5 z6 z7 : Gauss) : Vec
  | [false, false, false] => z0
  | [false, false, true] => z1
  | [false, true, false] => z2
  | [false, true, true] => z3
  | [true, false, false] => z4
  | [true, false, true] => z5
  | [true, true, false] => z6
  | [true, true, true] => z7
  | _ => 0

/-! Otto vettori ortogonali. Nella base Y, con `s_k` la somma delle parole
con `k` lettere `true`: `vx1 = 18 s₀ + 6 s₁ + s₂ − s₃`,
`vx2 = −18 s₀ + 18 s₁ − s₂ − 3 s₃`, `vx3` e `vx4` sono le loro immagini
scambiando le lettere. `vn1`, `vn2`, `vm1`, `vm2` sono autovettori esatti di
`ρ_a^{⊗3} − ρ_b^{⊗3}` con autovalori `± 1/16`. -/

def vx1 : Vec := tab ⟨15, 19⟩ ⟨-5, 19⟩ ⟨-5, 19⟩ ⟨-19, 5⟩ ⟨-5, 19⟩ ⟨-19, 5⟩ ⟨-19, 5⟩ ⟨-19, -15⟩
def vx2 : Vec :=
  tab ⟨-15, 57⟩ ⟨-15, -19⟩ ⟨-15, -19⟩ ⟨19, 15⟩ ⟨-15, -19⟩ ⟨19, 15⟩ ⟨19, 15⟩ ⟨-57, 15⟩
def vx3 : Vec := tab ⟨-19, -15⟩ ⟨-19, 5⟩ ⟨-19, 5⟩ ⟨-5, 19⟩ ⟨-19, 5⟩ ⟨-5, 19⟩ ⟨-5, 19⟩ ⟨15, 19⟩
def vx4 : Vec :=
  tab ⟨-57, 15⟩ ⟨19, 15⟩ ⟨19, 15⟩ ⟨-15, -19⟩ ⟨19, 15⟩ ⟨-15, -19⟩ ⟨-15, -19⟩ ⟨-15, 57⟩
def vn1 : Vec := tab 0 1 (-1) 0 0 ⟨0, 1⟩ ⟨0, -1⟩ 0
def vn2 : Vec := tab 0 1 1 ⟨0, 2⟩ (-2) ⟨0, -1⟩ ⟨0, -1⟩ 0
def vm1 : Vec := tab 0 ⟨0, -1⟩ ⟨0, 1⟩ 0 0 (-1) 1 0
def vm2 : Vec := tab 0 ⟨0, -1⟩ ⟨0, -1⟩ (-2) ⟨0, 2⟩ 1 1 0

/-- Proiettore razionale di rango quattro vicino alla parte positiva di
`ρ_a^{⊗3} − ρ_b^{⊗3}` per `a = (1 + i)/2`, `b = (1 − i)/2`. -/
def jointE : Op := fun i j =>
  rank1 (1/3488) vx1 i j + rank1 (1/10464) vx2 i j +
    (rank1 (1/4) vn1 i j + rank1 (1/12) vn2 i j)

/-- Il proiettore complementare. -/
def jointC : Op := fun i j =>
  rank1 (1/3488) vx3 i j + rank1 (1/10464) vx4 i j +
    (rank1 (1/4) vm1 i j + rank1 (1/12) vm2 i j)

theorem joint_split : ∀ s1 s2 s3 t1 t2 t3 : Bool,
    jointE [s1, s2, s3] [t1, t2, t3] + jointC [s1, s2, s3] [t1, t2, t3] =
      one [s1, s2, s3] [t1, t2, t3] := by
  decide +kernel

/-- Un operatore non negativo con complemento non negativo è un effetto. -/
theorem split_effect (n : Nat) (E F : Op) (hE : ∀ v, 0 ≤ (form n E v v).re)
    (hF : ∀ v, 0 ≤ (form n F v v).re)
    (h : ∀ i j, i.length = n → j.length = n → E i j + F i j = one i j) : Effect n E := by
  refine ⟨hE, fun v => ?_⟩
  have e := form_ext n (fun i j => E i j + F i j) one v v h
  rw [form_add, form_one] at e
  have := congrArg Gauss.re e
  have := hF v
  simp [norm2] at *
  grind

theorem four_nonneg (n : Nat) (c1 c2 c3 c4 : Rat) (x1 x2 x3 x4 : Vec) (h1 : 0 ≤ c1)
    (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (h4 : 0 ≤ c4) (v : Vec) :
    0 ≤ (form n (fun i j => rank1 c1 x1 i j + rank1 c2 x2 i j +
      (rank1 c3 x3 i j + rank1 c4 x4 i j)) v v).re := by
  have a1 := rank1_nonneg n c1 x1 h1 v
  have a2 := rank1_nonneg n c2 x2 h2 v
  have a3 := rank1_nonneg n c3 x3 h3 v
  have a4 := rank1_nonneg n c4 x4 h4 v
  have e : form n (fun i j => rank1 c1 x1 i j + rank1 c2 x2 i j +
      (rank1 c3 x3 i j + rank1 c4 x4 i j)) v v =
      form n (rank1 c1 x1) v v + form n (rank1 c2 x2) v v +
        (form n (rank1 c3 x3) v v + form n (rank1 c4 x4) v v) := by
    rw [form_add, form_add, form_add]
  rw [e]
  simp
  grind

theorem joint_effect : Effect 3 jointE := by
  refine split_effect 3 jointE jointC ?_ ?_ ?_
  · exact four_nonneg 3 _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact four_nonneg 3 _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · intro i j hi hj
    obtain ⟨s1, s2, s3, rfl⟩ := len3 i hi
    obtain ⟨t1, t2, t3, rfl⟩ := len3 j hj
    exact joint_split s1 s2 s3 t1 t2 t3

/-- `a = (1 + i)/2`, `b = (1 − i)/2`, tre copie: l'effetto congiunto `jointE`
dà `1 − W = 1217/1744`, sopra l'ottimo locale `11/16`. -/
theorem joint_beats :
    Effect 3 jointE ∧ errorSum ⟨1/2, 1/2⟩ ⟨1/2, -1/2⟩ 3 jointE = 527/1744 ∧
      (11 : Rat)/16 < 1 - 527/1744 :=
  ⟨joint_effect, by decide +kernel, by decide +kernel⟩

/-- La separazione su tre copie di stati misti che non commutano: ogni
effetto PPT, quindi ogni strategia adattiva di quadrature, ha `W ≥ 5/16`; il
voto a maggioranza su Y lo raggiunge; un effetto congiunto razionale ha
`W = 527/1744 < 5/16`. -/
theorem separation :
    (∀ E, PPT 3 E → 5/16 ≤ errorSum ⟨1/2, 1/2⟩ ⟨1/2, -1/2⟩ 3 E) ∧
      (∀ t : Tree, t.Valid 3 → 5/16 ≤ errorSum ⟨1/2, 1/2⟩ ⟨1/2, -1/2⟩ 3 t.op) ∧
      (majority.Valid 3 ∧ errorSum ⟨1/2, 1/2⟩ ⟨1/2, -1/2⟩ 3 majority.op = 5/16) ∧
      (Effect 3 jointE ∧ errorSum ⟨1/2, 1/2⟩ ⟨1/2, -1/2⟩ 3 jointE = 527/1744 ∧
        (527 : Rat)/1744 < 5/16) := by
  have b (E : Op) (hE : PPT 3 E) : 5/16 ≤ errorSum ⟨1/2, 1/2⟩ ⟨1/2, -1/2⟩ 3 E := by
    have := ppt_bound (1/2) (1/2) (by decide +kernel) (by decide +kernel) E hE
    have e : (1/2 : Rat) * (3 - 1/2 * (1/2)) / 2 = 11/16 := by decide +kernel
    rw [e] at this
    grind
  refine ⟨b, fun t ht => b _ (tree_ppt t 3 ht), ⟨majority_valid, ?_⟩, joint_effect,
    joint_beats.2.1, by decide +kernel⟩
  have v := majority_value (1/2) (1/2)
  have e : (1/2 : Rat) * (3 - 1/2 * (1/2)) / 2 = 11/16 := by decide +kernel
  rw [e] at v
  grind

/-! ## L'ottimo congiunto sul punto `a = (1 + i)/2`, `b = (1 − i)/2` -/

private theorem three_root (a : Int) (h : (a * a) % 3 = 0) : a = 3 * (a / 3) := by
  rw [Int.mul_emod] at h
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases ha with e | e | e <;> rw [e] at h <;> omega

private theorem descent21 (a b : Int) (hb : 0 < b) (h : a * a = 21 * (b * b)) : False := by
  have ha := three_root a (by rw [h]; omega)
  have he : 7 * (b * b) = 3 * ((a / 3) * (a / 3)) := by rw [ha] at h; grind
  have h3 := three_root b (by omega)
  exact descent21 (a / 3) (b / 3) (by omega) (by rw [h3] at he; grind)
termination_by b.toNat
decreasing_by omega

/-- Nessun razionale ha quadrato `21`. -/
theorem no_root21 (r : Rat) : r * r ≠ 21 := by
  intro h
  have hp := Int.natCast_pos.mpr r.den_pos
  have hn : (↑(r.den : Int) : Rat) ≠ 0 := by
    intro e
    have := Rat.intCast_inj.mp (show (↑(r.den : Int) : Rat) = ↑(0 : Int) from e)
    omega
  have e := r.num_divInt_den
  rw [Rat.divInt_eq_div] at e
  have hh : r * (↑(r.den : Int) : Rat) = ↑r.num := by
    exact (congrArg (fun x : Rat => x * (↑(r.den : Int) : Rat)) e.symm).trans
      (Rat.div_mul_cancel hn)
  apply descent21 r.num r.den hp
  apply Rat.intCast_inj.mp
  simp only [Rat.intCast_mul, Rat.intCast_ofNat, ← hh]
  grind

/-- `c (|v⟩⟨u|)ᵀ`: il coefficiente di `c ⟨u, E v⟩`. -/
def ou (c : Rat) (u v : Vec) : Op := fun i j => ⟨c, 0⟩ * ((u i).conj * v j)

theorem lin_ou (n : Nat) (c : Rat) (u v : Vec) (E : Op) :
    lin n (ou c u v) E = ⟨c, 0⟩ * form n E u v := by
  rw [form_lin]
  exact lin_smul n _ _ E

/-- La decomposizione spettrale razionale di `ρ_a^{⊗3} − ρ_b^{⊗3}`: due
blocchi invarianti `2 × 2` e quattro autovettori. -/
def scoef : Op := fun i j =>
  ((ou (1871/12166144) vx1 vx1 i j + ou (-381/109495296) vx4 vx4 i j) +
      (ou (-3/36498432) vx1 vx4 i j + ou (-3/36498432) vx4 vx1 i j)) +
    ((ou (-1871/12166144) vx3 vx3 i j + ou (381/109495296) vx2 vx2 i j) +
      (ou (3/36498432) vx3 vx2 i j + ou (3/36498432) vx2 vx3 i j)) +
    ((ou (1/64) vn1 vn1 i j + ou (1/192) vn2 vn2 i j) +
      (ou (-1/64) vm1 vm1 i j + ou (-1/192) vm2 vm2 i j))

theorem spec_eq : ∀ s1 s2 s3 t1 t2 t3 : Bool,
    kron (copy ⟨1/2, 1/2⟩) [s1, s2, s3] [t1, t2, t3] +
        (-1) * kron (copy ⟨1/2, -1/2⟩) [s1, s2, s3] [t1, t2, t3] =
      scoef [s1, s2, s3] [t1, t2, t3] := by
  decide +kernel

/-- Un effetto compresso su due vettori ortogonali: i due elementi diagonali
e la parte reale dell'elemento misto. -/
theorem pair_psd (n : Nat) (E : Op) (hE : Effect n E) (u v : Vec) (Nu Nv : Rat)
    (hn : ∀ s t : Gauss, norm2 n (fun l => s * u l + t * v l) =
      normSq s * Nu + normSq t * Nv) :
    let fu := (form n E u u).re
    let fv := (form n E v v).re
    let r := (form n E u v).re + (form n E v u).re
    0 ≤ fu ∧ fu ≤ Nu ∧ 0 ≤ fv ∧ fv ≤ Nv ∧ r * r ≤ 4 * (fu * fv) ∧
      r * r ≤ 4 * ((Nu - fu) * (Nv - fv)) := by
  intro fu fv r
  have ex (s t : Gauss) : form n E (fun l => s * u l + t * v l) (fun l => s * u l + t * v l) =
      s.conj * s * form n E u u + s.conj * t * form n E u v + t.conj * s * form n E v u +
        t.conj * t * form n E v v := by
    rw [form_plus, form_scale, form_scale, form_scale, form_scale]
  have q1 := psd2 fu fv (form n E u v + (form n E v u).conj) (fun s t => by
    have := hE.nonneg (fun l => s * u l + t * v l)
    rw [ex] at this
    simp [normSq, Gauss.conj, fu, fv] at this ⊢
    grind)
  have q2 := psd2 (Nu - fu) (Nv - fv) (-(form n E u v + (form n E v u).conj)) (fun s t => by
    have := hE.le_one (fun l => s * u l + t * v l)
    rw [ex, hn] at this
    simp [normSq, Gauss.conj, fu, fv] at this ⊢
    grind)
  obtain ⟨a1, a2, a3⟩ := q1
  obtain ⟨b1, b2, b3⟩ := q2
  have i2 := sq_nonneg ((form n E u v).im - (form n E v u).im)
  simp [normSq, Gauss.conj] at a3 b3
  refine ⟨a1, by grind, a2, by grind, ?_, ?_⟩ <;> simp only [r] <;> grind

private theorem mixing (u X S : Rat) (u0 : 0 ≤ u) (u1 : u ≤ 1)
    (hX : X * X ≤ S * ((1 - u) * (1 - u))) (hS : 1/16 ≤ S) :
    (u / 4 + X) * (u / 4 + X) ≤ S := by
  have id := sq_nonneg ((1 - u) * (u / 4) - u * X)
  have h1 := Rat.mul_le_mul_of_nonneg_left hX u0
  have h3 := Rat.mul_nonneg (Rat.mul_nonneg u0 (show 0 ≤ 1 - u by grind))
    (Rat.mul_nonneg u0 (show 0 ≤ S - 1/16 by grind))
  have key : 0 ≤ u * (1 - u) * (S - (u / 4 + X) * (u / 4 + X)) := by grind
  rcases (Rat.le_iff_lt_or_eq.mp u0) with p | p
  · rcases (Rat.le_iff_lt_or_eq.mp u1) with q | q
    · apply Rat.not_lt.mp
      intro lt
      have := Rat.mul_pos (Rat.mul_pos p (show 0 < 1 - u by grind))
        (show 0 < (u / 4 + X) * (u / 4 + X) - S by grind)
      grind
    · subst q
      have x0 : X ≤ 0 := by
        apply Rat.not_lt.mp
        intro lt
        have := Rat.mul_pos lt lt
        grind
      have x1 : 0 ≤ X := by
        apply Rat.not_lt.mp
        intro lt
        have := Rat.mul_pos (show 0 < -X by grind) (show 0 < -X by grind)
        grind
      have : X = 0 := by grind
      subst this
      grind
  · subst p
    grind

/-- Un blocco `2 × 2` con autovalori `1/4 ± √S`: il suo contributo meno `1/4`
ha quadrato al più `S`, per ogni effetto. Qui `φ₁`, `φ₂` sono gli elementi
diagonali normalizzati e `r` la parte reale dell'elemento misto. -/
theorem level (α m P S φ1 φ2 r : Rat) (hP : 0 < P) (hS : α * α + m * m * P = S)
    (hS16 : 1/16 ≤ S) (p1 : 0 ≤ φ1) (q1 : φ1 ≤ 1) (p2 : 0 ≤ φ2) (q2 : φ2 ≤ 1)
    (r1 : r * r ≤ P * (φ1 * φ2)) (r2 : r * r ≤ P * ((1 - φ1) * (1 - φ2))) :
    ((φ1 + φ2 - 1) / 4 + (α * (φ1 - φ2) + 2 * m * r)) *
      ((φ1 + φ2 - 1) / 4 + (α * (φ1 - φ2) + 2 * m * r)) ≤ S := by
  have S0 : 0 ≤ S := by grind
  have cs : P * ((α * (φ1 - φ2) + 2 * m * r) * (α * (φ1 - φ2) + 2 * m * r)) ≤
      S * (P * ((φ1 - φ2) * (φ1 - φ2)) + 4 * (r * r)) := by
    have := sq_nonneg (2 * α * r - m * P * (φ1 - φ2))
    subst hS
    grind
  generalize α * (φ1 - φ2) + 2 * m * r = X at cs ⊢
  have cut (u : Rat) (hu : P * ((φ1 - φ2) * (φ1 - φ2)) + 4 * (r * r) ≤
      P * ((1 - u) * (1 - u))) : X * X ≤ S * ((1 - u) * (1 - u)) := by
    have m1 := Rat.mul_le_mul_of_nonneg_left hu S0
    apply Rat.not_lt.mp
    intro lt
    have := Rat.mul_pos hP (show 0 < X * X - S * ((1 - u) * (1 - u)) by grind)
    grind
  rcases (Rat.le_total : 0 ≤ φ1 + φ2 - 1 ∨ φ1 + φ2 - 1 ≤ 0) with t | t
  · have hx := cut (φ1 + φ2 - 1) (by grind)
    have := mixing (φ1 + φ2 - 1) X S t (by grind) hx hS16
    grind
  · have hx := cut (-(φ1 + φ2 - 1)) (by grind)
    have := mixing (-(φ1 + φ2 - 1)) (-X) S (by grind) (by grind) (by grind) hS16
    grind

/-- Tre copie di `a = (1 + i)/2`, `b = (1 − i)/2`: per ogni effetto congiunto
`1 − W ≤ 1/8 + Y` con `64 Y² ≤ 21`. Sui reali è `1 − W ≤ (1 + √21)/8`. -/
theorem joint_spectrum (E : Op) (hE : Effect 3 E) :
    ∃ Y : Rat, 1 - errorSum ⟨1/2, 1/2⟩ ⟨1/2, -1/2⟩ 3 E ≤ 1/8 + Y ∧ 64 * (Y * Y) ≤ 21 := by
  have g := gain_lin ⟨1/2, 1/2⟩ ⟨1/2, -1/2⟩ 3 E
  rw [lin_ext 3 _ scoef E (fun i j hi hj => by
    obtain ⟨s1, s2, s3, rfl⟩ := len3 i hi
    obtain ⟨t1, t2, t3, rfl⟩ := len3 j hj
    exact spec_eq s1 s2 s3 t1 t2 t3)] at g
  unfold scoef at g
  simp only [lin_add, lin_ou] at g
  have n14 : ∀ s t : Gauss, norm2 3 (fun l => s * vx1 l + t * vx4 l) =
      normSq s * 3488 + normSq t * 10464 := by
    intro s t
    simp [norm2, sumN, sum2, vx1, vx4, tab, Gauss.conj, normSq]
    grind
  have n32 : ∀ s t : Gauss, norm2 3 (fun l => s * vx3 l + t * vx2 l) =
      normSq s * 3488 + normSq t * 10464 := by
    intro s t
    simp [norm2, sumN, sum2, vx3, vx2, tab, Gauss.conj, normSq]
    grind
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := pair_psd 3 E hE vx1 vx4 3488 10464 n14
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := pair_psd 3 E hE vx3 vx2 3488 10464 n32
  have c1 := hE.le_one vn1
  have c2 := hE.le_one vn2
  have c3 := hE.nonneg vm1
  have c4 := hE.nonneg vm2
  have e1 : norm2 3 vn1 = 4 := by decide +kernel
  have e2 : norm2 3 vn2 = 12 := by decide +kernel
  rw [e1] at c1
  rw [e2] at c2
  have l1 := level (999/3488) (-3/36498432) 36498432 (21/256)
    ((form 3 E vx1 vx1).re / 3488) ((form 3 E vx4 vx4).re / 10464)
    (((form 3 E vx1 vx4).re + (form 3 E vx4 vx1).re) / 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  have l2 := level (999/3488) (-3/36498432) 36498432 (21/256)
    ((form 3 E vx3 vx3).re / 3488) ((form 3 E vx2 vx2).re / 10464)
    (((form 3 E vx3 vx2).re + (form 3 E vx2 vx3).re) / 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  simp at g
  generalize hH1 : ((form 3 E vx1 vx1).re / 3488 + (form 3 E vx4 vx4).re / 10464 - 1) / 4 +
    (999/3488 * ((form 3 E vx1 vx1).re / 3488 - (form 3 E vx4 vx4).re / 10464) +
    2 * (-3/36498432) * (((form 3 E vx1 vx4).re + (form 3 E vx4 vx1).re) / 2)) = H1 at l1
  generalize hH2 : ((form 3 E vx3 vx3).re / 3488 + (form 3 E vx2 vx2).re / 10464 - 1) / 4 +
    (999/3488 * ((form 3 E vx3 vx3).re / 3488 - (form 3 E vx2 vx2).re / 10464) +
    2 * (-3/36498432) * (((form 3 E vx3 vx2).re + (form 3 E vx2 vx3).re) / 2)) = H2 at l2
  refine ⟨H1 - H2, by grind, ?_⟩
  have := sq_nonneg (H1 + H2)
  grind

/-- Nessun effetto razionale raggiunge un taglio superiore di `(1 + √21)/8`:
se `r ≥ 0` e `r² ≥ 21` allora `1 − W < (1 + r)/8`. -/
theorem joint_cut (E : Op) (hE : Effect 3 E) (r : Rat) (r0 : 0 ≤ r) (hr : 21 ≤ r * r) :
    1 - errorSum ⟨1/2, 1/2⟩ ⟨1/2, -1/2⟩ 3 E < (1 + r) / 8 := by
  obtain ⟨Y, hY, hq⟩ := joint_spectrum E hE
  have le : 8 * Y ≤ r := le_of_sq r0 (by grind)
  apply Rat.not_le.mp
  intro ge
  have eq : 8 * Y = r := by grind
  exact no_root21 r (by subst eq; grind)

/-- La stessa cosa senza il taglio: per ogni effetto, con `G = 1 − W`, o
`8 G − 1 ≤ 0` oppure `(8 G − 1)² < 21`, con disuguaglianza stretta. -/
theorem joint_strict (E : Op) (hE : Effect 3 E) :
    let G : Rat := 1 - errorSum ⟨1/2, 1/2⟩ ⟨1/2, -1/2⟩ 3 E
    8 * G - 1 ≤ 0 ∨ (8 * G - 1) * (8 * G - 1) < 21 := by
  intro G
  obtain ⟨Y, hY, hq⟩ := joint_spectrum E hE
  have hG : 8 * G - 1 ≤ 8 * Y := by grind
  generalize 8 * G - 1 = t at hG ⊢
  rcases (Rat.le_total : t ≤ 0 ∨ 0 ≤ t) with h | h
  · exact Or.inl h
  · refine Or.inr (Rat.not_le.mp fun ge => ?_)
    have m1 := Rat.mul_nonneg h (show 0 ≤ 8 * Y - t by grind)
    have m2 := Rat.mul_nonneg (show 0 ≤ 8 * Y by grind) (show 0 ≤ 8 * Y - t by grind)
    exact no_root21 t (by grind)

/-- Il proiettore `jointE` è vicino all'estremo: con `G = 1 − W = 1217/1744`
si ha `21 − 1/10000 < (8 G − 1)² < 21`. -/
theorem joint_near :
    let G : Rat := 1 - errorSum ⟨1/2, 1/2⟩ ⟨1/2, -1/2⟩ 3 jointE
    21 - 1/10000 < (8 * G - 1) * (8 * G - 1) ∧ (8 * G - 1) * (8 * G - 1) < 21 := by
  decide +kernel

/-! ## Fuori dalla regione -/

/-- Un albero adattivo: Y sulla prima copia, poi direzioni che dipendono
dagli esiti; si decide con l'ultimo esito. -/
def adaptiveTree : Tree :=
  .node Gauss.i
    (.node ⟨-3/5, -4/5⟩ (.node ⟨-3/5, 4/5⟩ (.leaf 1) (.leaf 0))
      (.node ⟨4/5, 3/5⟩ (.leaf 1) (.leaf 0)))
    (.node ⟨-3/5, 4/5⟩ (.node ⟨3/5, 4/5⟩ (.leaf 1) (.leaf 0))
      (.node ⟨-4/5, 3/5⟩ (.leaf 1) (.leaf 0)))

theorem adaptive_valid : adaptiveTree.Valid 3 := by
  simp only [adaptiveTree, Tree.Valid]
  decide +kernel

/-- Sul punto `a = (9 + 3i)/10`, `b = (9 − 3i)/10`, che è fuori dalla regione
di `ppt_bound`, l'albero adattivo batte il voto a maggioranza su Y. -/
theorem majority_not_optimal :
    ¬ ((3/10 : Rat) * (3/10) + 2 * ((9/10) * (9/10)) ≤ 1) ∧ adaptiveTree.Valid 3 ∧
      1 - errorSum ⟨9/10, 3/10⟩ ⟨9/10, -3/10⟩ 3 adaptiveTree.op = 4719/10000 ∧
      1 - errorSum ⟨9/10, 3/10⟩ ⟨9/10, -3/10⟩ 3 majority.op = 873/2000 := by
  refine ⟨by decide +kernel, adaptive_valid, ?_, ?_⟩
  · rw [tree_gain _ _ _ 3 adaptive_valid]
    decide +kernel
  · rw [tree_gain _ _ _ 3 majority_valid]
    decide +kernel

end Universe.CollectiveSeparation
