/-
La parità rumorosa a marginali fissati per un numero qualunque di lettori.

Gli esiti sono le parole di `n` bit, un bit per lettore; il lettore `i`
decide il ramo con il proprio bit (`bit`). `mixed_family` è la parte comune,
su un insieme finito qualunque: mescolare con peso `δ` due leggi a supporti
disgiunti, lette senza errore da un decodificatore congiunto, porta ogni
decodificatore di errore `a` all'errore `δ + (1 − 2δ) a`, il congiunto a `δ`,
che per `δ ≤ 1/2` è ottimo, e l'informazione a `(1 − 2δ)²`.

Per `n` dispari la legge di base del ramo `l` (`base`) mette massa `1 − 2a`
sulla parola `l … l` e ripartisce `2a` in parti uguali sulle parole di parità
`l`. La parità di tutti i bit la legge senza errore, e ogni lettore sbaglia
con probabilità `a` (`base_single`): metà delle parole di una classe di
parità ha un bit dato (`class_bit`). Per `n = 3` è la legge di
`Universe.RedundancyCount.base`. `fixed_marginal_parity_odd` è la famiglia a
marginali fissati per `2k + 3` lettori.

Per `n` pari la parità di tutti i bit non può fare lo stesso:
`even_parity_obstruction` dice che, se i due rami hanno parità opposte, gli
errori dei lettori sommano almeno a `1/2`, qualunque polarità scelga ciascuno.
Un lettore in più che copia il primo bit (`copy`) dà la famiglia per
`2k + 4` lettori, letta dalla parità degli altri `2k + 3`.
`fixed_marginal_parity_readers` riunisce i due casi per ogni `n ≥ 3`.
-/
import Universe.RedundancyCount
import Universe.ShapleyReaders

namespace Universe.ParityReaders

open Universe.JointReaders (sum sum_cons sum_congr sum_mul sum_le sum_nonneg)
open Universe.ObserverInformation (information)
open Universe.DecoderRobustness
open Universe.BlockStates (parity sumWords sumWords_congr sumWords_mul)
open Universe.BlockEffects (words sum_words sumWords_add sumWords_le mem_words sum_zero)
open Universe.RedundancyCount (disjoint_information)

/-! Mescolare una famiglia letta senza errore. -/

/-- Mix with weight `δ` two normalized laws with disjoint supports that a
joint decoder reads without error. Both laws stay normalized and
nonnegative; a decoder of error `a` moves to `δ + (1 − 2δ) a`; the joint
decoder errs with probability `δ`, and for `δ ≤ 1/2` no decoder does better;
the information is exactly `(1 − 2δ)²`. Wrong masses are twice the errors. -/
theorem mixed_family {X : Type} (xs : List X) (P0 Q0 : X → Rat) (δ : Rat)
    (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (hp : ∀ x, 0 ≤ P0 x) (hq : ∀ x, 0 ≤ Q0 x)
    (nP : sum xs P0 = 1) (nQ : sum xs Q0 = 1) (dis : ∀ x ∈ xs, P0 x * Q0 x = 0)
    (joint : X → Bool) (hj : wrongMass xs P0 Q0 joint = 0) :
    let P := fun x => mix δ (P0 x) (Q0 x)
    let Q := fun x => mix δ (Q0 x) (P0 x)
    sum xs P = 1 ∧ sum xs Q = 1 ∧ (∀ x, 0 ≤ P x ∧ 0 ≤ Q x) ∧
    (∀ (d : X → Bool) (a : Rat), wrongMass xs P0 Q0 d = 2 * a →
      wrongMass xs P Q d = 2 * (δ + (1 - 2 * δ) * a)) ∧
    wrongMass xs P Q joint = 2 * δ ∧
    (2 * δ ≤ 1 → ∀ d : X → Bool, 2 * δ ≤ wrongMass xs P Q d) ∧
    information xs P Q = (1 - 2 * δ) * (1 - 2 * δ) := by
  intro P Q
  refine ⟨mix_normalized _ _ _ δ nP nQ, mix_normalized _ _ _ δ nQ nP, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨mix_nonneg δ _ _ d0 d1 (hp x) (hq x), mix_nonneg δ _ _ d0 d1 (hq x) (hp x)⟩
  · intro d a h
    rw [mixture_wrong _ _ _ _ δ nP nQ, h]
    grind
  · rw [mixture_wrong _ _ _ _ δ nP nQ, hj]
    grind
  · intro half d
    rw [mixture_wrong _ _ _ d δ nP nQ]
    have w : 0 ≤ wrongMass xs P0 Q0 d := by
      unfold wrongMass
      apply sum_nonneg
      intro x _
      split
      · exact hp x
      · exact hq x
    have := Rat.mul_nonneg (show 0 ≤ 1 - 2 * δ by grind) w
    grind
  · rw [mixture_information _ _ _ δ d0 d1 hp hq,
      disjoint_information _ _ _ hp hq nP nQ dis]
    grind

/-- The base error that keeps the single-reader error at `e` when the joint
error is `δ`: `(1 − 2δ) a = e − δ`, with `0 ≤ a ≤ 1/2`. -/
theorem base_error (e δ : Rat) (de : δ ≤ e) (half : 2 * e ≤ 1) :
    ∃ a : Rat, 0 ≤ a ∧ 2 * a ≤ 1 ∧ (1 - 2 * δ) * a = e - δ := by
  rcases Classical.em (0 < 1 - 2 * δ) with pos | top
  · obtain ⟨a, ha⟩ : ∃ a : Rat, a * (1 - 2 * δ) = e - δ :=
      ⟨(e - δ) / (1 - 2 * δ), Rat.div_mul_cancel (by grind)⟩
    refine ⟨a, ?_, ?_, by grind⟩
    · apply Rat.not_lt.mp
      intro neg
      have := Rat.mul_pos (show 0 < -a by grind) pos
      grind
    · apply Rat.not_lt.mp
      intro big
      have := Rat.mul_pos (show 0 < 2 * a - 1 by grind) pos
      grind
  · exact ⟨0, by decide +kernel, by decide +kernel, by grind⟩

/-! Somme sulle parole di una classe di parità. -/

/-- `2⁻ⁿ`. -/
def pw : Nat → Rat
  | 0 => 1
  | n+1 => pw n / 2

theorem pw_succ (n : Nat) : pw (n + 1) = pw n / 2 := rfl

theorem pw_nonneg (n : Nat) : 0 ≤ pw n := by
  induction n with
  | zero => decide +kernel
  | succ n ih => rw [pw_succ]; grind

/-- The bit of reader `i`. -/
def bit (i : Nat) (w : List Bool) : Bool := w.getD i false

theorem bit_zero (b : Bool) (w : List Bool) : bit 0 (b :: w) = b := rfl

theorem bit_succ (i : Nat) (b : Bool) (w : List Bool) : bit (i + 1) (b :: w) = bit i w := rfl

theorem sumWords_zero (n : Nat) : sumWords n (fun _ => (0 : Rat)) = 0 := by
  have h := sumWords_mul n 0 (fun _ => (0 : Rat))
  simp only [Rat.zero_mul] at h
  exact h

/-- The uniform law on the words of `n` bits is normalized. -/
theorem sumWords_pw (n : Nat) : sumWords n (fun _ => pw n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := sumWords_mul n (1 / 2) (fun _ => pw n)
    have e : sumWords n (fun _ => pw (n + 1)) = sumWords n (fun _ => 1 / 2 * pw n) :=
      sumWords_congr _ _ _ fun w _ => by rw [pw_succ]; grind
    simp only [sumWords]
    rw [e, h, ih]
    decide +kernel

theorem sumWords_half (n : Nat) : sumWords n (fun _ => pw (n + 1)) = 1 / 2 := by
  have h := sumWords_mul n (1 / 2) (fun _ => pw n)
  have e : sumWords n (fun _ => pw (n + 1)) = sumWords n (fun _ => 1 / 2 * pw n) :=
    sumWords_congr _ _ _ fun w _ => by rw [pw_succ]; grind
  rw [e, h, sumWords_pw]
  decide +kernel

/-- A sum with one nonzero term. -/
theorem sumWords_point (n : Nat) (x : List Bool) (hx : x.length = n) (v : Rat) :
    sumWords n (fun w => if w = x then v else 0) = v := by
  induction n generalizing x with
  | zero =>
    have : x = [] := List.length_eq_zero_iff.mp hx
    simp [sumWords, this]
  | succ n ih =>
    cases x with
    | nil => simp at hx
    | cons b x =>
      have len : x.length = n := by simpa using hx
      simp only [sumWords]
      cases b
      · simp only [List.cons.injEq, true_and, Bool.true_eq_false, false_and, ite_false]
        rw [ih x len, sumWords_zero]
        grind
      · simp only [List.cons.injEq, true_and, Bool.false_eq_true, false_and, ite_false]
        rw [ih x len, sumWords_zero]
        grind

/-- Split a parity class on its first bit. -/
theorem class_split (n : Nat) (l : Bool) (g : List Bool → Rat) :
    sumWords (n + 1) (fun w => if parity w = l then g w else 0) =
      sumWords n (fun w => if parity w = l then g (false :: w) else 0) +
      sumWords n (fun w => if parity w = !l then g (true :: w) else 0) := by
  simp only [sumWords, parity]
  congr 1
  · apply sumWords_congr
    intro w _
    simp
  · apply sumWords_congr
    intro w _
    simp

/-- A parity class of `n + 1` bits has as many words as there are words of
`n` bits. -/
theorem class_const (n : Nat) (l : Bool) (c : Rat) :
    sumWords (n + 1) (fun w => if parity w = l then c else 0) = sumWords n (fun _ => c) := by
  rw [class_split, ← sumWords_add]
  apply sumWords_congr
  intro w _
  rcases Bool.eq_false_or_eq_true (parity w) with h | h <;> cases l <;> simp [h] <;> grind

theorem class_const_if (n : Nat) (l b c : Bool) (k : Rat) :
    sumWords (n + 1) (fun w => if parity w = l then (if b = c then k else 0) else 0) =
      if b = c then sumWords n (fun _ => k) else 0 := by
  by_cases h : b = c
  · simp [h, class_const]
  · simp [h, sumWords_zero]

/-- Half of a parity class of at least two bits has a given value of a given
bit. -/
theorem class_bit (n : Nat) : ∀ (i : Nat) (l c : Bool) (k : Rat), i < n + 2 →
    sumWords (n + 2) (fun w => if parity w = l then (if bit i w = c then k else 0) else 0) =
      sumWords n (fun _ => k) := by
  induction n with
  | zero =>
    intro i l c k hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> cases l <;> cases c <;>
      simp [sumWords, parity, bit] <;> grind
  | succ n ih =>
    intro i l c k hi
    rw [class_split]
    cases i with
    | zero =>
      have e0 : ∀ b l' : Bool, sumWords (n + 2) (fun w =>
          if parity w = l' then (if bit 0 (b :: w) = c then k else 0) else 0) =
          sumWords (n + 2) (fun w => if parity w = l' then (if b = c then k else 0) else 0) :=
        fun _ _ => rfl
      rw [e0, e0, class_const_if, class_const_if]
      cases c <;> simp <;> grind
    | succ j =>
      have e1 : ∀ b l' : Bool, sumWords (n + 2) (fun w =>
          if parity w = l' then (if bit (j + 1) (b :: w) = c then k else 0) else 0) =
          sumWords (n + 2) (fun w => if parity w = l' then (if bit j w = c then k else 0) else 0) :=
        fun _ _ => rfl
      rw [e1, e1, ih j l c k (by omega), ih j (!l) c k (by omega)]
      rfl

/-! La legge di base per un numero dispari di lettori. -/

/-- The law of the branch with label `l` at individual error `a`, on `n`
readers: mass `1 − 2a` on the word `l … l` and `2a` spread evenly on the
words of parity `l`. For odd `n` the two laws have disjoint supports. -/
def base (n : Nat) (a : Rat) (l : Bool) (w : List Bool) : Rat :=
  (if w = List.replicate n l then 1 - 2 * a else 0) +
    2 * a * (if parity w = l then pw (n - 1) else 0)

theorem parity_replicate (k : Nat) (l : Bool) : parity (List.replicate (2 * k + 1) l) = l := by
  induction k with
  | zero => cases l <;> rfl
  | succ k ih =>
    have e : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [e, List.replicate_succ, List.replicate_succ]
    simp only [parity, ih]
    cases l <;> rfl

theorem base_nonneg (n : Nat) (a : Rat) (a0 : 0 ≤ a) (a1 : 2 * a ≤ 1) (l : Bool)
    (w : List Bool) : 0 ≤ base n a l w := by
  have p := pw_nonneg (n - 1)
  unfold base
  have m := Rat.mul_nonneg (show 0 ≤ 2 * a by grind) p
  split <;> split <;> grind

/-- Off its parity class the base law vanishes. -/
theorem base_off (k : Nat) (a : Rat) (l : Bool) (w : List Bool) (h : parity w ≠ l) :
    base (2 * k + 1) a l w = 0 := by
  have ne : w ≠ List.replicate (2 * k + 1) l := by
    intro e
    rw [e, parity_replicate] at h
    exact h rfl
  unfold base
  simp only [ne, h, ↓reduceIte]
  grind

theorem base_disjoint (k : Nat) (a : Rat) (w : List Bool) :
    base (2 * k + 1) a false w * base (2 * k + 1) a true w = 0 := by
  cases hp : parity w
  · rw [base_off k a true w (by simp [hp])]
    grind
  · rw [base_off k a false w (by simp [hp])]
    grind

theorem base_sum (n : Nat) (a : Rat) (l : Bool) : sum (words (n + 1)) (base (n + 1) a l) = 1 := by
  rw [sum_words]
  unfold base
  rw [sumWords_add, sumWords_point _ _ (by simp), sumWords_mul, class_const]
  simp only [Nat.add_sub_cancel]
  rw [sumWords_pw]
  grind

/-- The parity of all the bits never errs on the base laws. -/
theorem base_parity (k : Nat) (a : Rat) :
    wrongMass (words (2 * k + 1)) (base (2 * k + 1) a false) (base (2 * k + 1) a true)
      parity = 0 := by
  unfold wrongMass
  refine (sum_congr _ _ (fun _ => (0 : Rat)) ?_).trans (sum_zero _)
  intro w _
  cases hp : parity w
  · simp only [Bool.false_eq_true, ite_false]
    exact base_off k a true w (by simp [hp])
  · simp only [ite_true]
    exact base_off k a false w (by simp [hp])

theorem bit_replicate (n i : Nat) (l : Bool) (hi : i < n) : bit i (List.replicate n l) = l := by
  simp [bit, List.getD, hi]

/-- The mass of the base law of label `!c` on the words whose bit `i` is `c`:
the reader `i` reads the wrong branch with probability `a`. -/
theorem base_marginal (n : Nat) (a : Rat) (c : Bool) (i : Nat) (hi : i < n + 2) :
    sumWords (n + 2) (fun w => if bit i w = c then base (n + 2) a (!c) w else 0) = a := by
  have e : sumWords (n + 2) (fun w => if bit i w = c then base (n + 2) a (!c) w else 0) =
      sumWords (n + 2) (fun w => 2 * a *
        (if parity w = !c then (if bit i w = c then pw (n + 1) else 0) else 0)) := by
    apply sumWords_congr
    intro w _
    unfold base
    by_cases hb : bit i w = c
    · have ne : w ≠ List.replicate (n + 2) (!c) := by
        intro e
        rw [e, bit_replicate _ _ _ hi] at hb
        cases c <;> simp at hb
      simp only [hb, ne, ↓reduceIte]
      grind
    · simp only [hb, ↓reduceIte]
      split <;> grind
  rw [e, sumWords_mul, class_bit n i (!c) c _ hi, sumWords_half]
  grind

/-- Each reader alone errs with probability `a` on the base laws, for at
least two readers. -/
theorem base_single (n : Nat) (a : Rat) (i : Nat) (hi : i < n + 2) :
    wrongMass (words (n + 2)) (base (n + 2) a false) (base (n + 2) a true) (bit i) =
      2 * a := by
  have h1 := base_marginal n a true i hi
  have h0 := base_marginal n a false i hi
  unfold wrongMass
  rw [sum_words]
  have e : sumWords (n + 2) (fun w => if bit i w = true then base (n + 2) a false w
        else base (n + 2) a true w) =
      sumWords (n + 2) (fun w =>
        (if bit i w = true then base (n + 2) a (!true) w else 0) +
        (if bit i w = false then base (n + 2) a (!false) w else 0)) := by
    apply sumWords_congr
    intro w _
    cases bit i w <;> simp <;> grind
  rw [e, sumWords_add, h1, h0]
  grind

/-- The noisy parity family on `2k + 3` readers, read by the parity of all
the bits. For `k = 0` these are the laws of
`Universe.RedundancyCount.noisy_parity`. -/
theorem noisy_parity_odd (k : Nat) (a δ : Rat) (a0 : 0 ≤ a) (a1 : 2 * a ≤ 1) (d0 : 0 ≤ δ)
    (d1 : δ ≤ 1) :
    let n := 2 * k + 3
    let P := fun w => mix δ (base n a false w) (base n a true w)
    let Q := fun w => mix δ (base n a true w) (base n a false w)
    sum (words n) P = 1 ∧ sum (words n) Q = 1 ∧ (∀ w, 0 ≤ P w ∧ 0 ≤ Q w) ∧
    (∀ i, i < n → wrongMass (words n) P Q (bit i) = 2 * (δ + (1 - 2 * δ) * a)) ∧
    wrongMass (words n) P Q parity = 2 * δ ∧
    (2 * δ ≤ 1 → ∀ d : List Bool → Bool, 2 * δ ≤ wrongMass (words n) P Q d) ∧
    information (words n) P Q = (1 - 2 * δ) * (1 - 2 * δ) := by
  intro n P Q
  obtain ⟨nP, nQ, nn, single, joint, best, info⟩ :=
    mixed_family (words n) (base n a false) (base n a true) δ d0 d1
      (base_nonneg n a a0 a1 false) (base_nonneg n a a0 a1 true)
      (base_sum (2 * k + 2) a false) (base_sum (2 * k + 2) a true)
      (fun w _ => base_disjoint (k + 1) a w) parity (base_parity (k + 1) a)
  exact ⟨nP, nQ, nn, fun i hi => single (bit i) a (base_single (2 * k + 1) a i hi), joint,
    best, info⟩

/-- Fixed marginals on `2k + 3` readers. For `0 ≤ δ ≤ e ≤ 1/2` there is a
base error `a` such that every reader alone errs with probability exactly
`e`, whatever `δ`, while the parity of all the bits errs with probability
`δ`, which is optimal, and the information is `(1 − 2δ)²`. At the endpoints:
`δ = 0` gives a perfect joint decoder and one whole bit; `δ = e = 1/2` gives
no information. -/
theorem fixed_marginal_parity_odd (k : Nat) (e δ : Rat) (d0 : 0 ≤ δ) (de : δ ≤ e)
    (half : 2 * e ≤ 1) :
    ∃ a : Rat, 0 ≤ a ∧ 2 * a ≤ 1 ∧ (1 - 2 * δ) * a = e - δ ∧
      let n := 2 * k + 3
      let P := fun w => mix δ (base n a false w) (base n a true w)
      let Q := fun w => mix δ (base n a true w) (base n a false w)
      sum (words n) P = 1 ∧ sum (words n) Q = 1 ∧ (∀ w, 0 ≤ P w ∧ 0 ≤ Q w) ∧
      (∀ i, i < n → wrongMass (words n) P Q (bit i) = 2 * e) ∧
      wrongMass (words n) P Q parity = 2 * δ ∧
      (∀ d : List Bool → Bool, 2 * δ ≤ wrongMass (words n) P Q d) ∧
      information (words n) P Q = (1 - 2 * δ) * (1 - 2 * δ) := by
  obtain ⟨a, a0, a1, ha⟩ := base_error e δ de half
  obtain ⟨nP, nQ, nn, single, joint, best, info⟩ :=
    noisy_parity_odd k a δ a0 a1 d0 (by grind)
  refine ⟨a, a0, a1, ha, nP, nQ, nn, ?_, joint, best (by grind), info⟩
  intro i hi
  rw [single i hi]
  grind

/-! Un lettore in più che copia il primo bit. -/

/-- Extend a law by one reader in front, who copies the first bit. -/
def copy (P : List Bool → Rat) : List Bool → Rat
  | [] => 0
  | b :: w => if b = bit 0 w then P w else 0

theorem copy_nonneg (P : List Bool → Rat) (h : ∀ w, 0 ≤ P w) (v : List Bool) :
    0 ≤ copy P v := by
  cases v with
  | nil => exact Rat.le_refl
  | cons b w =>
    show 0 ≤ (if b = bit 0 w then P w else 0)
    split
    · exact h w
    · exact Rat.le_refl

/-- A decoder on the extended words is a decoder on the original ones. -/
theorem copy_wrong (n : Nat) (P Q : List Bool → Rat) (d : List Bool → Bool) :
    wrongMass (words (n + 1)) (copy P) (copy Q) d =
      wrongMass (words n) P Q (fun w => d (bit 0 w :: w)) := by
  unfold wrongMass
  rw [sum_words, sum_words]
  simp only [sumWords]
  rw [← sumWords_add]
  apply sumWords_congr
  intro w _
  simp only [copy]
  rcases Bool.eq_false_or_eq_true (bit 0 w) with hb | hb <;> simp [hb] <;> grind

theorem copy_sum (n : Nat) (P : List Bool → Rat) :
    sum (words (n + 1)) (copy P) = sum (words n) P := by
  have h := copy_wrong n P P (fun _ => true)
  unfold wrongMass at h
  simpa using h

/-- The noisy parity family on `2k + 4` readers: the first reader copies the
second, and the joint decoder is the parity of the last `2k + 3` bits. -/
theorem noisy_parity_even (k : Nat) (a δ : Rat) (a0 : 0 ≤ a) (a1 : 2 * a ≤ 1) (d0 : 0 ≤ δ)
    (d1 : δ ≤ 1) :
    let n := 2 * k + 4
    let P := fun w => mix δ (copy (base (2 * k + 3) a false) w) (copy (base (2 * k + 3) a true) w)
    let Q := fun w => mix δ (copy (base (2 * k + 3) a true) w) (copy (base (2 * k + 3) a false) w)
    sum (words n) P = 1 ∧ sum (words n) Q = 1 ∧ (∀ w, 0 ≤ P w ∧ 0 ≤ Q w) ∧
    (∀ i, i < n → wrongMass (words n) P Q (bit i) = 2 * (δ + (1 - 2 * δ) * a)) ∧
    wrongMass (words n) P Q (fun w => parity w.tail) = 2 * δ ∧
    (2 * δ ≤ 1 → ∀ d : List Bool → Bool, 2 * δ ≤ wrongMass (words n) P Q d) ∧
    information (words n) P Q = (1 - 2 * δ) * (1 - 2 * δ) := by
  intro n P Q
  have nP : sum (words n) (copy (base (2 * k + 3) a false)) = 1 :=
    (copy_sum (2 * k + 3) _).trans (base_sum (2 * k + 2) a false)
  have nQ : sum (words n) (copy (base (2 * k + 3) a true)) = 1 :=
    (copy_sum (2 * k + 3) _).trans (base_sum (2 * k + 2) a true)
  have dis : ∀ v ∈ words n,
      copy (base (2 * k + 3) a false) v * copy (base (2 * k + 3) a true) v = 0 := by
    intro v _
    cases v with
    | nil => simp [copy]
    | cons b w =>
      have := base_disjoint (k + 1) a w
      show (if b = bit 0 w then base (2 * k + 3) a false w else 0) *
        (if b = bit 0 w then base (2 * k + 3) a true w else 0) = 0
      split
      · exact this
      · grind
  have hj : wrongMass (words n) (copy (base (2 * k + 3) a false))
      (copy (base (2 * k + 3) a true)) (fun w => parity w.tail) = 0 := by
    rw [copy_wrong]
    exact base_parity (k + 1) a
  obtain ⟨mP, mQ, nn, single, joint, best, info⟩ :=
    mixed_family (words n) (copy (base (2 * k + 3) a false)) (copy (base (2 * k + 3) a true))
      δ d0 d1 (copy_nonneg _ (base_nonneg _ a a0 a1 false))
      (copy_nonneg _ (base_nonneg _ a a0 a1 true)) nP nQ dis _ hj
  refine ⟨mP, mQ, nn, ?_, joint, best, info⟩
  intro i hi
  apply single (bit i) a
  rw [copy_wrong]
  cases i with
  | zero => exact base_single (2 * k + 1) a 0 (by omega)
  | succ j => exact base_single (2 * k + 1) a j (by omega)

/-- Fixed marginals for every number `n ≥ 3` of readers. For
`0 ≤ δ ≤ e ≤ 1/2` there are two laws on the words of `n` bits and a joint
decoder such that every reader alone errs with probability exactly `e`, the
joint decoder errs with probability `δ`, no decoder does better, and the
information is `(1 − 2δ)²`. The joint decoder is the parity of all the bits
for odd `n` and of all but the first for even `n`. -/
theorem fixed_marginal_parity_readers (n : Nat) (three : 3 ≤ n) (e δ : Rat) (d0 : 0 ≤ δ)
    (de : δ ≤ e) (half : 2 * e ≤ 1) :
    ∃ (P Q : List Bool → Rat) (joint : List Bool → Bool),
      sum (words n) P = 1 ∧ sum (words n) Q = 1 ∧ (∀ w, 0 ≤ P w ∧ 0 ≤ Q w) ∧
      (∀ i, i < n → wrongMass (words n) P Q (bit i) = 2 * e) ∧
      wrongMass (words n) P Q joint = 2 * δ ∧
      (∀ d : List Bool → Bool, 2 * δ ≤ wrongMass (words n) P Q d) ∧
      information (words n) P Q = (1 - 2 * δ) * (1 - 2 * δ) := by
  obtain ⟨a, a0, a1, ha⟩ := base_error e δ de half
  have cases : (∃ k, n = 2 * k + 3) ∨ (∃ k, n = 2 * k + 4) := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · exact .inr ⟨(n - 4) / 2, by omega⟩
    · exact .inl ⟨(n - 3) / 2, by omega⟩
  rcases cases with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨nP, nQ, nn, single, joint, best, info⟩ :=
      noisy_parity_odd k a δ a0 a1 d0 (by grind)
    refine ⟨_, _, parity, nP, nQ, nn, ?_, joint, best (by grind), info⟩
    intro i hi
    rw [single i hi]
    grind
  · obtain ⟨nP, nQ, nn, single, joint, best, info⟩ :=
      noisy_parity_even k a δ a0 a1 d0 (by grind)
    refine ⟨_, _, _, nP, nQ, nn, ?_, joint, best (by grind), info⟩
    intro i hi
    rw [single i hi]
    grind

/-! Un numero pari di lettori: la parità di tutti i bit non basta. -/

theorem parity_none (w : List Bool) (h : ∀ b ∈ w, b = false) : parity w = false := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have hb := h b (by simp)
    subst hb
    simpa [parity] using ih (fun c hc => h c (by simp [hc]))

theorem parity_all (w : List Bool) (h : ∀ b ∈ w, b = true) :
    parity w = decide (w.length % 2 = 1) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have hb := h b (by simp)
    subst hb
    rw [parity, ih (fun c hc => h c (by simp [hc]))]
    simp only [List.length_cons]
    by_cases e : w.length % 2 = 1
    · have : ¬ (w.length + 1) % 2 = 1 := by omega
      simp [e, this]
    · have : (w.length + 1) % 2 = 1 := by omega
      simp [e, this]

/-- The word of the disagreements between `w` and the polarities `s`. -/
def flips : List Bool → List Bool → List Bool
  | [], _ => []
  | b :: w, s => (b ^^ bit 0 s) :: flips w s.tail

theorem flips_length (w s : List Bool) : (flips w s).length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => simp [flips, ih]

theorem flips_bit (w s : List Bool) (i : Nat) (hi : i < w.length) :
    bit i (flips w s) = (bit i w ^^ bit i s) := by
  induction w generalizing s i with
  | nil => simp at hi
  | cons b w ih =>
    cases i with
    | zero => rfl
    | succ j =>
      have := ih s.tail j (by simpa using hi)
      cases s with
      | nil => simpa [flips, bit] using this
      | cons c s => simpa [flips, bit] using this

theorem flips_parity (w s : List Bool) (len : s.length = w.length) :
    parity (flips w s) = (parity w ^^ parity s) := by
  induction w generalizing s with
  | nil =>
    have : s = [] := List.length_eq_zero_iff.mp len
    subst this
    rfl
  | cons b w ih =>
    cases s with
    | nil => simp at len
    | cons c s =>
      have := ih s (by simpa using len)
      simp only [flips, parity, bit_zero, List.tail_cons, this]
      cases b <;> cases c <;> cases parity w <;> cases parity s <;> rfl

theorem exists_bit (c : Bool) (w : List Bool) (h : ¬ ∀ b ∈ w, b = !c) :
    ∃ i, i < w.length ∧ bit i w = c := by
  induction w with
  | nil => exact absurd (by simp) h
  | cons b w ih =>
    by_cases hb : b = c
    · exact ⟨0, by simp, hb⟩
    · have : ¬ ∀ x ∈ w, x = !c := by
        intro all
        apply h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · cases x <;> cases c <;> simp at hb ⊢
        · exact all x hx
      obtain ⟨i, hi, e⟩ := ih this
      exact ⟨i + 1, by simpa using hi, e⟩

theorem term_le {α : Type} (s : List α) (f : α → Rat) (h : ∀ i ∈ s, 0 ≤ f i) (j : α)
    (hj : j ∈ s) : f j ≤ sum s f := by
  induction s with
  | nil => simp at hj
  | cons i s ih =>
    rw [sum_cons]
    have t := sum_nonneg s f (fun x hx => h x (by simp [hx]))
    have hi := h i (by simp)
    rcases List.mem_cons.mp hj with rfl | hj
    · grind
    · have := ih (fun x hx => h x (by simp [hx])) hj
      grind

/-- An even number of readers and two branches of opposite parities, so that
the parity of all the bits reads the branch without error. Let every reader
decide with its own bit, with any polarity `s`. Then the wrong masses of the
readers sum to at least `1`: the average single-reader error is at least
`1 / (2n)`, and the errors cannot all be small. For an odd number of readers
`base` with `a = 0` has all of them zero. -/
theorem even_parity_obstruction (k : Nat) (P Q : List Bool → Rat) (s : List Bool)
    (len : s.length = 2 * k + 2) (hp : ∀ w, 0 ≤ P w) (hq : ∀ w, 0 ≤ Q w)
    (nP : sum (words (2 * k + 2)) P = 1) (nQ : sum (words (2 * k + 2)) Q = 1)
    (sP : ∀ w, parity w = true → P w = 0) (sQ : ∀ w, parity w = false → Q w = 0) :
    1 ≤ sum (List.range (2 * k + 2)) (fun i =>
      wrongMass (words (2 * k + 2)) P Q (fun w => bit i w ^^ bit i s)) := by
  unfold wrongMass
  rw [ShapleyReaders.sum_swap]
  have nn : ∀ (w : List Bool) (i : Nat), 0 ≤ (if (bit i w ^^ bit i s) = true then P w else Q w) := by
    intro w i
    split
    · exact hp w
    · exact hq w
  cases hs : parity s
  · -- The polarities are even: an odd word agrees with them somewhere.
    rw [← nQ]
    apply sum_le
    intro w hw
    have wl := mem_words _ w hw
    cases hw' : parity w
    · exact Rat.le_trans (by rw [sQ w hw']; exact Rat.le_refl)
        (sum_nonneg (List.range (2 * k + 2))
          (fun i => if (bit i w ^^ bit i s) = true then P w else Q w) fun i _ => nn w i)
    · have fp := flips_parity w s (by omega)
      rw [hw', hs] at fp
      have : ¬ ∀ b ∈ flips w s, b = !false := by
        intro all
        have := parity_all _ all
        rw [fp, flips_length, wl] at this
        simp at this
      obtain ⟨i, hi, e⟩ := exists_bit false _ this
      rw [flips_length] at hi
      rw [flips_bit w s i hi] at e
      have t := term_le (List.range (2 * k + 2))
        (fun i => if (bit i w ^^ bit i s) = true then P w else Q w)
        (fun i _ => nn w i) i (List.mem_range.mpr (by omega))
      simp only [e, Bool.false_eq_true, ite_false] at t
      exact t
  · -- The polarities are odd: an even word disagrees with them somewhere.
    rw [← nP]
    apply sum_le
    intro w hw
    have wl := mem_words _ w hw
    cases hw' : parity w
    · have fp := flips_parity w s (by omega)
      rw [hw', hs] at fp
      have : ¬ ∀ b ∈ flips w s, b = !true := by
        intro all
        have := parity_none _ (by simpa using all)
        rw [fp] at this
        cases this
      obtain ⟨i, hi, e⟩ := exists_bit true _ this
      rw [flips_length] at hi
      rw [flips_bit w s i hi] at e
      have t := term_le (List.range (2 * k + 2))
        (fun i => if (bit i w ^^ bit i s) = true then P w else Q w)
        (fun i _ => nn w i) i (List.mem_range.mpr (by omega))
      simp only [e, ite_true] at t
      exact t
    · exact Rat.le_trans (by rw [sP w hw']; exact Rat.le_refl)
        (sum_nonneg (List.range (2 * k + 2))
          (fun i => if (bit i w ^^ bit i s) = true then P w else Q w) fun i _ => nn w i)

/-- Five readers at individual error `9/25`, as in the table of the note:
joint error `1/100` with information `(49/50)²`. -/
theorem five_readers_point :
    ∃ a : Rat, (1 - 2 * (1/100)) * a = 9/25 - 1/100 ∧
      let P := fun w => mix (1/100) (base 5 a false w) (base 5 a true w)
      let Q := fun w => mix (1/100) (base 5 a true w) (base 5 a false w)
      (∀ i, i < 5 → wrongMass (words 5) P Q (bit i) = 2 * (9/25)) ∧
      wrongMass (words 5) P Q parity = 2 * (1/100) ∧
      information (words 5) P Q = (49/50) * (49/50) := by
  obtain ⟨a, _, _, ha, _, _, _, single, joint, _, info⟩ :=
    fixed_marginal_parity_odd 1 (9/25) (1/100) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  refine ⟨a, ha, single, joint, ?_⟩
  rw [info]
  decide +kernel

end Universe.ParityReaders
