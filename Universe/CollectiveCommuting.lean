/-
Coerenze reali su `n` copie: l'ottimo congiunto esatto per ogni `n`.

Per `a = t` e `b = u` reali le copie `ρ_t` e `ρ_u` sono diagonali nella base
X. Su `n` copie restano due leggi di probabilità sulle `2^n` parole.

* Una misura di X su ogni copia seguita da una regola `d` sulle parole è
  l'operatore `xdiag d n`. È un effetto quando `0 ≤ d ≤ 1` (`xdiag_effect`) e
  accetta con probabilità `Σ_o 2^n wt(t, o) d(o)` (`xdiag_accept`).
* Per ogni effetto congiunto `E` la regola di verosimiglianza `like t u`
  ha somma degli errori non maggiore (`commuting_optimum`). Vale per ogni `n`
  e per ogni coppia di razionali: non serve `|t| = |u|`.
* Stati antipodali `±t` con `0 ≤ t ≤ 1`: il voto a maggioranza è ottimo fra
  tutti gli effetti congiunti, per ogni `n` (`majority_optimum`).
* Punti di controllo a `t = 3/5` per `n` da 1 a 5 (`majority_points`).

Nella famiglia reale misure locali fissate, adattive e collettive hanno
quindi lo stesso ottimo: non c'è separazione per alcun `n`.
-/
import Universe.CollectiveTightness

namespace Universe.CollectiveCommuting

open Universe.Ring Universe.FiniteIdentifiability
open Universe.AdaptivePhase (survival)
open Universe.CollectiveMeasurements (half)
open Universe.CollectiveCopies
open Universe.CollectiveTightness (wt real_trace)

/-! ## Somme razionali sulle parole -/

/-- Somma sulle parole di lunghezza `n`, a valori razionali. -/
def sumR : Nat → (List Bool → Rat) → Rat
  | 0, f => f []
  | n + 1, f => (sumR n fun o => f (false :: o)) + sumR n fun o => f (true :: o)

theorem sumN_re (n : Nat) (f : Index → Gauss) : (sumN n f).re = sumR n fun o => (f o).re := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [sumN, sum2, sumR, Gauss.re_add, ih]

theorem sumR_le (n : Nat) (f g : List Bool → Rat) (h : ∀ o, o.length = n → f o ≤ g o) :
    sumR n f ≤ sumR n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    have p := ih (fun o => f (false :: o)) (fun o => g (false :: o))
      (fun o ho => h _ (by simp [ho]))
    have q := ih (fun o => f (true :: o)) (fun o => g (true :: o))
      (fun o ho => h _ (by simp [ho]))
    simp only [sumR]
    grind

theorem sumR_ext (n : Nat) (f g : List Bool → Rat) (h : ∀ o, o.length = n → f o = g o) :
    sumR n f = sumR n g := by
  have p := sumR_le n f g (fun o ho => by rw [h o ho]; exact Rat.le_refl)
  have q := sumR_le n g f (fun o ho => by rw [h o ho]; exact Rat.le_refl)
  grind

theorem sumR_mul (n : Nat) (c : Rat) (f : List Bool → Rat) :
    sumR n (fun o => c * f o) = c * sumR n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [sumR, ih]; grind

theorem sumR_sub (n : Nat) (f g : List Bool → Rat) :
    sumR n (fun o => f o - g o) = sumR n f - sumR n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [sumR, ih]; grind

/-! ## X su ogni copia e una regola sulle parole -/

/-- `Σ_o d(o) |o⟩⟨o|` nella base X prodotto: `true` è l'esito `+1`. Sulla
prima copia è `|+⟩⟨+| ⊗ (…) + |−⟩⟨−| ⊗ (…)`. -/
def xdiag (d : List Bool → Rat) : Nat → Op
  | 0, _, _ => ⟨d [], 0⟩
  | n + 1, s :: i, t :: j =>
    half (xdiag (fun o => d (true :: o)) n i j +
      (if s = t then 1 else -1) * xdiag (fun o => d (false :: o)) n i j)
  | _ + 1, _, _ => 0

theorem xdiag_sub (d : List Bool → Rat) (n : Nat) (s t : Bool) :
    sub (xdiag d (n + 1)) s t = fun i j =>
      (⟨1/2, 0⟩ : Gauss) * xdiag (fun o => d (true :: o)) n i j +
        (⟨if s = t then 1/2 else -1/2, 0⟩ : Gauss) * xdiag (fun o => d (false :: o)) n i j := by
  funext i j
  simp only [sub, xdiag, half]
  cases s <;> cases t <;> ext <;> simp <;> grind

/-- La forma di `xdiag` sulla prima copia: metà della forma sul ramo `+` in
`v₀ + v₁` più metà di quella sul ramo `−` in `v₀ − v₁`. -/
theorem xdiag_form (d : List Bool → Rat) (n : Nat) (v : Vec) :
    form (n + 1) (xdiag d (n + 1)) v v =
      (⟨1/2, 0⟩ : Gauss) * form n (xdiag (fun o => d (true :: o)) n)
          (fun l => tail v false l + tail v true l) (fun l => tail v false l + tail v true l) +
        (⟨1/2, 0⟩ : Gauss) * form n (xdiag (fun o => d (false :: o)) n)
          (fun l => tail v false l + (-1) * tail v true l)
          (fun l => tail v false l + (-1) * tail v true l) := by
  have sc (E : Op) (u w : Vec) (c e : Gauss) :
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
  have p1 (E : Op) (u w : Vec) :
      form n E (fun l => u l + w l) (fun l => u l + w l) =
        form n E u u + form n E u w + form n E w u + form n E w w := form_plus n E u w u w
  rw [form_succ]
  simp only [sum2, xdiag_sub, form_add, form_smul, sc, p1]
  ext <;> simp [Gauss.conj] <;> grind

theorem norm2_succ (n : Nat) (v : Vec) :
    norm2 (n + 1) v = norm2 n (tail v false) + norm2 n (tail v true) := by
  simp only [norm2, sumN, sum2, tail, Gauss.re_add]

theorem norm2_split (n : Nat) (u w : Vec) :
    norm2 n (fun l => u l + w l) + norm2 n (fun l => u l + (-1) * w l) =
      2 * (norm2 n u + norm2 n w) := by
  simp only [norm2, sumN_re]
  have e (f g : List Bool → Rat) : sumR n f + sumR n g = sumR n fun o => f o + g o := by
    have := sumR_sub n f (fun o => -g o)
    have z := sumR_mul n (-1) g
    have z' : (fun o => -1 * g o) = fun o => -g o := by funext o; grind
    rw [z'] at z
    have f' : (fun o => f o - -g o) = fun o => f o + g o := by funext o; grind
    rw [f'] at this
    grind
  rw [e, e, ← sumR_mul]
  apply sumR_ext
  intro o _
  simp [Gauss.conj]
  grind

/-- Con `0 ≤ d ≤ 1` l'operatore `xdiag d n` è un effetto. -/
theorem xdiag_effect (d : List Bool → Rat) (n : Nat) (h0 : ∀ o, 0 ≤ d o) (h1 : ∀ o, d o ≤ 1) :
    Effect n (xdiag d n) := by
  induction n generalizing d with
  | zero =>
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have := Rat.mul_nonneg (h0 []) (LocalRecovery.normSq_nonneg (v []))
      simp [form, sumN, xdiag, Gauss.conj, LocalRecovery.normSq] at this ⊢
      grind
    · have := Rat.mul_nonneg (show 0 ≤ 1 - d [] by have := h1 []; grind)
        (LocalRecovery.normSq_nonneg (v []))
      simp [form, sumN, xdiag, norm2, Gauss.conj, LocalRecovery.normSq] at this ⊢
      grind
  | succ n ih =>
    have p := ih (fun o => d (true :: o)) (fun o => h0 _) (fun o => h1 _)
    have m := ih (fun o => d (false :: o)) (fun o => h0 _) (fun o => h1 _)
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have a := p.nonneg (fun l => tail v false l + tail v true l)
      have b := m.nonneg (fun l => tail v false l + (-1) * tail v true l)
      rw [xdiag_form]
      simp
      grind
    · have a := p.le_one (fun l => tail v false l + tail v true l)
      have b := m.le_one (fun l => tail v false l + (-1) * tail v true l)
      have s := norm2_split n (tail v false) (tail v true)
      rw [xdiag_form, norm2_succ]
      simp
      grind

/-- `2^n`. -/
def size (n : Nat) : Rat := survival (-1) n

theorem size_succ (n : Nat) : size (n + 1) = 2 * size n := by
  simp only [size, survival]
  grind

/-- La probabilità di accettare è la somma sulle parole dei pesi per la regola. -/
theorem xdiag_accept (t : Rat) (d : List Bool → Rat) (n : Nat) :
    trn (copy ⟨t, 0⟩) n (xdiag d n) = ⟨sumR n fun o => size n * wt t o * d o, 0⟩ := by
  induction n generalizing d with
  | zero =>
    simp only [trn, xdiag, sumR, size, survival, wt]
    ext <;> simp
  | succ n ih =>
    have e : contr (copy ⟨t, 0⟩) (xdiag d (n + 1)) = fun i j =>
        (⟨(1 + t) / 2, 0⟩ : Gauss) * xdiag (fun o => d (true :: o)) n i j +
          (⟨(1 - t) / 2, 0⟩ : Gauss) * xdiag (fun o => d (false :: o)) n i j := by
      funext i j
      simp only [contr, sum2, xdiag, copy, half]
      ext <;> simp [Gauss.conj] <;> grind
    rw [trn, e, trn_add, trn_smul, trn_smul, ih, ih]
    have a := sumR_mul n ((1 + t) / 2) fun o => size n * wt t o * d (true :: o)
    have b := sumR_mul n ((1 - t) / 2) fun o => size n * wt t o * d (false :: o)
    have a' : (fun o => size (n + 1) * wt t (true :: o) * d (true :: o)) =
        fun o => (1 + t) / 2 * (size n * wt t o * d (true :: o)) := by
      funext o
      simp only [size_succ, wt]
      grind
    have b' : (fun o => size (n + 1) * wt t (false :: o) * d (false :: o)) =
        fun o => (1 - t) / 2 * (size n * wt t o * d (false :: o)) := by
      funext o
      simp only [size_succ, wt]
      grind
    simp only [sumR, a', b', a, b]
    ext <;> simp <;> grind

/-- `1 − W` della regola `d` dopo X su ogni copia. -/
def gain (t u : Rat) (d : List Bool → Rat) (n : Nat) : Rat :=
  sumR n fun o => size n * (wt t o - wt u o) * d o

theorem xdiag_error (t u : Rat) (d : List Bool → Rat) (n : Nat) :
    1 - errorSum ⟨t, 0⟩ ⟨u, 0⟩ n (xdiag d n) = gain t u d n := by
  have e : (fun o => size n * (wt t o - wt u o) * d o) =
      fun o => size n * wt t o * d o - size n * wt u o * d o := by
    funext o
    grind
  simp only [errorSum, accept, xdiag_accept, gain, e, sumR_sub]
  grind

/-! ## L'ottimo -/

/-- La regola di verosimiglianza: accetta le parole più probabili sotto `t`. -/
def like (t u : Rat) (o : List Bool) : Rat := if wt u o < wt t o then 1 else 0

theorem xvec_norm (o : List Bool) : norm2 o.length (xvec o) = size o.length := by
  induction o with
  | nil => decide +kernel
  | cons s os ih =>
    have e (b : Bool) : tail (xvec (s :: os)) b =
        fun l => (if b && !s then -1 else 1) * xvec os l := rfl
    have sc (c : Gauss) (hc : c.conj * c = 1) : norm2 os.length (fun l => c * xvec os l) =
        norm2 os.length (xvec os) := by
      simp only [norm2]
      congr 2; funext l
      have : (c * xvec os l).conj * (c * xvec os l) =
          (c.conj * c) * ((xvec os l).conj * xvec os l) := by
        ext <;> simp [Gauss.conj] <;> grind
      rw [this, hc, Gauss.one_mul]
    have u1 : ((1 : Gauss)).conj * 1 = 1 := by decide +kernel
    have u2 : ((-1 : Gauss)).conj * (-1) = 1 := by decide +kernel
    have tl (b : Bool) : norm2 os.length (tail (xvec (s :: os)) b) = norm2 os.length (xvec os) := by
      rw [e]
      split
      · exact sc _ u2
      · exact sc _ u1
    rw [List.length_cons, norm2_succ, tl, tl, size_succ, ih]
    grind

/-- Coerenze reali `t` e `u`, `n` copie: nessun effetto congiunto ha somma
degli errori minore di X su ogni copia con la regola di verosimiglianza. -/
theorem commuting_optimum (t u : Rat) (n : Nat) (E : Op) (hE : Effect n E) :
    Effect n (xdiag (like t u) n) ∧
      errorSum ⟨t, 0⟩ ⟨u, 0⟩ n (xdiag (like t u) n) ≤ errorSum ⟨t, 0⟩ ⟨u, 0⟩ n E := by
  have eff : Effect n (xdiag (like t u) n) :=
    xdiag_effect _ n (fun o => by simp only [like]; split <;> decide +kernel)
      (fun o => by simp only [like]; split <;> decide +kernel)
  refine ⟨eff, ?_⟩
  have g := xdiag_error t u (like t u) n
  have e : 1 - errorSum ⟨t, 0⟩ ⟨u, 0⟩ n E =
      sumR n fun o => (wt t o - wt u o) * (form n E (xvec o) (xvec o)).re := by
    have r (o : List Bool) : (wt t o - wt u o) * (form n E (xvec o) (xvec o)).re =
        ((⟨wt t o, 0⟩ : Gauss) * form n E (xvec o) (xvec o)).re -
          ((⟨wt u o, 0⟩ : Gauss) * form n E (xvec o) (xvec o)).re := by
      simp
      grind
    simp only [errorSum, accept, real_trace, sumN_re, r, sumR_sub]
    grind
  have le : (sumR n fun o => (wt t o - wt u o) * (form n E (xvec o) (xvec o)).re) ≤
      gain t u (like t u) n := by
    apply sumR_le
    intro o ho
    have lo := hE.nonneg (xvec o)
    have hi := hE.le_one (xvec o)
    have nx := xvec_norm o
    rw [ho] at nx
    rw [nx] at hi
    simp only [like]
    split
    · have := Rat.mul_nonneg (show 0 ≤ wt t o - wt u o by grind)
        (show 0 ≤ size n - (form n E (xvec o) (xvec o)).re by grind)
      grind
    · have := Rat.mul_nonneg (show 0 ≤ wt u o - wt t o by grind) lo
      grind
  grind

/-! ## Stati antipodali: voto a maggioranza -/

/-- `x^n`. -/
def pw (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => pw x n * x

theorem pw_nonneg (x : Rat) (h : 0 ≤ x) (n : Nat) : 0 ≤ pw x n := by
  induction n with
  | zero => exact (show (0 : Rat) ≤ 1 by decide +kernel)
  | succ n ih => exact Rat.mul_nonneg ih h

theorem pw_mono (p q : Rat) (q0 : 0 ≤ q) (qp : q ≤ p) (n : Nat) : pw q n ≤ pw p n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    exact CollectiveMeasurements.mul_le (pw_nonneg q q0 n) q0 ih qp

theorem pw_swap (p q : Rat) (q0 : 0 ≤ q) (qp : q ≤ p) (i j : Nat) (h : j ≤ i) :
    pw q i * pw p j ≤ pw p i * pw q j := by
  induction j generalizing i with
  | zero =>
    have := pw_mono p q q0 qp i
    simp only [pw]
    grind
  | succ j ih =>
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have s := ih i (by omega)
    have := Rat.mul_le_mul_of_nonneg_right s (Rat.mul_nonneg (show 0 ≤ p by grind) q0)
    simp only [pw]
    grind

/-- Il segno di `wt(t, o) − wt(−t, o)` è quello dell'eccesso di `+1`. -/
theorem wt_excess (t : Rat) (t0 : 0 ≤ t) (t1 : t ≤ 1) (o : List Bool) (i j : Nat) :
    let p := (1 + t) / 4
    let q := (1 - t) / 4
    (j + o.count false ≤ i + o.count true →
        pw q i * pw p j * wt (-t) o ≤ pw p i * pw q j * wt t o) ∧
      (i + o.count true ≤ j + o.count false →
        pw p i * pw q j * wt t o ≤ pw q i * pw p j * wt (-t) o) := by
  intro p q
  have q0 : 0 ≤ q := by simp only [q]; grind
  have qp : q ≤ p := by simp only [p, q]; grind
  induction o generalizing i j with
  | nil =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := pw_swap p q q0 qp i j (by simpa using h)
      simp only [wt]
      grind
    · have := pw_swap p q q0 qp j i (by simpa using h)
      simp only [wt]
      grind
  | cons s os ih =>
    cases s
    · have a := ih i (j + 1)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := a.1 (by simp at h ⊢; omega)
        simp only [wt, pw, p, q] at this ⊢
        simp at this ⊢
        grind
      · have := a.2 (by simp at h ⊢; omega)
        simp only [wt, pw, p, q] at this ⊢
        simp at this ⊢
        grind
    · have a := ih (i + 1) j
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := a.1 (by simp at h ⊢; omega)
        simp only [wt, pw, p, q] at this ⊢
        simp at this ⊢
        grind
      · have := a.2 (by simp at h ⊢; omega)
        simp only [wt, pw, p, q] at this ⊢
        simp at this ⊢
        grind

/-- Voto a maggioranza: accetta se gli esiti `+1` sono più degli altri. -/
def majority (o : List Bool) : Rat := if o.count false < o.count true then 1 else 0

/-- Sugli stati antipodali il voto a maggioranza vale quanto la verosimiglianza. -/
theorem majority_gain (t : Rat) (t0 : 0 ≤ t) (t1 : t ≤ 1) (n : Nat) :
    gain t (-t) majority n = gain t (-t) (like t (-t)) n := by
  apply sumR_ext
  intro o _
  have h := wt_excess t t0 t1 o 0 0
  simp only [pw] at h
  simp only [majority, like]
  split <;> split <;> grind

/-- Stati antipodali `±t` con `0 ≤ t ≤ 1`, `n` copie: X su ogni copia e voto a
maggioranza è ottimo fra tutti gli effetti congiunti. -/
theorem majority_optimum (t : Rat) (t0 : 0 ≤ t) (t1 : t ≤ 1) (n : Nat) (E : Op)
    (hE : Effect n E) :
    Effect n (xdiag majority n) ∧
      errorSum ⟨t, 0⟩ ⟨-t, 0⟩ n (xdiag majority n) ≤ errorSum ⟨t, 0⟩ ⟨-t, 0⟩ n E := by
  have eff : Effect n (xdiag majority n) :=
    xdiag_effect _ n (fun o => by simp only [majority]; split <;> decide +kernel)
      (fun o => by simp only [majority]; split <;> decide +kernel)
  refine ⟨eff, ?_⟩
  have a := xdiag_error t (-t) majority n
  have b := xdiag_error t (-t) (like t (-t)) n
  have c := majority_gain t t0 t1 n
  have d := (commuting_optimum t (-t) n E hE).2
  grind

/-- `t = 3/5`: l'ottimo `1 − W` per `n` da 1 a 5. Una copia pari in più non
serve; il limite `1 − (1 − κ)^n` non è raggiunto da tre copie in su. -/
theorem majority_points :
    gain (3/5) (-3/5) majority 1 = 3/5 ∧ gain (3/5) (-3/5) majority 2 = 3/5 ∧
      gain (3/5) (-3/5) majority 3 = 99/125 ∧ gain (3/5) (-3/5) majority 4 = 99/125 ∧
      gain (3/5) (-3/5) majority 5 = 2763/3125 ∧
      (2763/3125 : Rat) * (2763/3125) < 1 - survival (9/25) 5 := by
  decide +kernel

/-- Moduli diversi nella famiglia reale, `t = 3/5` contro `u = 1/5`, tre
copie: l'ottimo è `1 − W = 37/125`. -/
theorem unequal_real_point : gain (3/5) (1/5) (like (3/5) (1/5)) 3 = 37/125 := by
  decide +kernel

end Universe.CollectiveCommuting
