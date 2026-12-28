/-
Un numero pari di lettori e la parità di tutti i bit: quali errori
individuali uguali sono compatibili.

`Universe.ParityReaders.even_parity_obstruction` limita solo la somma degli
errori quando la parità legge il ramo senza errore. Qui la parità di tutti i
bit sbaglia con massa `W` (errore `W/2`) ed è un decodificatore ottimo: su
ogni parola pari `Q ≤ P`, su ogni parola dispari `P ≤ Q`
(`optimal_pointwise` lo ricava dall'ottimalità contro ogni decodificatore,
`pointwise_optimal` è il viceversa).
Allora, per `n = 2k + 2` lettori e polarità qualunque, le masse sbagliate dei
lettori sommano almeno a `1 + (n − 1) W` (`even_optimal_obstruction`). Senza
l'ottimalità resta solo `1 − W` (`even_noisy_obstruction`). La
prova conta, parola per parola, i lettori che sbagliano (`tally`,
`row_tally`): una parola dispari di lunghezza pari ha un bit di ciascun
valore.

Il limite è raggiunto con errori uguali. `lawP` mette massa `1 − λ` sulla
parola `0…0` e `λ` su `1…1`; `lawQ` è uniforme sulle `n` parole con un solo
zero (`hole`). Ogni lettore sbaglia con massa `λ + 1/n`
(`witness_single`), la parità di tutti i bit non sbaglia, e la mistura di
`Universe.ParityReaders.mixed_family` dà `noisy_parity_even_all`.

`even_parity_errors_iff` è la caratterizzazione: esistono due leggi su `n`
bit, `n` pari, con la parità di tutti i bit ottima di massa sbagliata `W` e
ogni lettore di massa sbagliata `m`, per qualche polarità, esattamente quando
`1 + (n − 1) W ≤ n m` e `1 + (n − 1) W ≤ n (2 − m)`. In errori, con
`W = 2δ` e `m = 2e ≤ 1`: `e ≥ δ + (1 − 2δ)/(2n)`. Per `n` dispari, `n ≥ 3`, basta
`δ ≤ e ≤ 1/2` (`Universe.ParityReaders.fixed_marginal_parity_odd`).
-/
import Universe.ParityReaders
import Universe.FiniteIdentifiability

namespace Universe.EvenReaders

open Universe.JointReaders (sum sum_cons sum_congr sum_mul sum_le sum_nonneg)
open Universe.ObserverInformation (information)
open Universe.DecoderRobustness
open Universe.BlockStates (parity sumWords sumWords_congr sumWords_mul)
open Universe.BlockEffects (words sum_words sumWords_add mem_words sum_zero sum_map sum_add)
open Universe.ParityReaders

/-! Il conto dei lettori che sbagliano su una parola. -/

/-- `x` for each true bit and `y` for each false bit. -/
def tally (x y : Rat) : List Bool → Rat
  | [] => 0
  | b :: w => (if b = true then x else y) + tally x y w

theorem range_shift (n : Nat) (g : Nat → Rat) :
    sum (List.range (n + 1)) g = g 0 + sum (List.range n) (fun i => g (i + 1)) := by
  rw [List.range_succ_eq_map, sum_cons, sum_map]

/-- The sum over the readers of a word is its tally. -/
theorem row_tally (x y : Rat) (w : List Bool) :
    sum (List.range w.length) (fun i => if bit i w = true then x else y) = tally x y w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons, range_shift]
    show (if b = true then x else y) +
        sum (List.range w.length) (fun i => if bit i w = true then x else y) =
      (if b = true then x else y) + tally x y w
    rw [ih]

theorem cast_succ (m : Nat) : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by
  rw [Rat.natCast_add]
  rfl

theorem tally_ge (m x y : Rat) (hx : m ≤ x) (hy : m ≤ y) (w : List Bool) :
    (w.length : Rat) * m ≤ tally x y w := by
  induction w with
  | nil => simp [tally]
  | cons b w ih =>
    rw [List.length_cons, cast_succ]
    simp only [tally]
    split <;> grind

/-- With a false bit the tally gains `y − m`. -/
theorem tally_false (m x y : Rat) (hx : m ≤ x) (hy : m ≤ y) (w : List Bool)
    (ex : ∃ i, i < w.length ∧ bit i w = false) :
    (w.length : Rat) * m + (y - m) ≤ tally x y w := by
  induction w with
  | nil =>
    obtain ⟨i, hi, _⟩ := ex
    simp at hi
  | cons b w ih =>
    obtain ⟨i, hi, e⟩ := ex
    rw [List.length_cons, cast_succ]
    simp only [tally]
    cases i with
    | zero =>
      have g := tally_ge m x y hx hy w
      rw [bit_zero] at e
      subst e
      simp only [Bool.false_eq_true, ite_false]
      grind
    | succ j =>
      have g := ih ⟨j, by simpa using hi, e⟩
      split <;> grind

/-- With a true bit the tally gains `x − m`. -/
theorem tally_true (m x y : Rat) (hx : m ≤ x) (hy : m ≤ y) (w : List Bool)
    (ex : ∃ i, i < w.length ∧ bit i w = true) :
    (w.length : Rat) * m + (x - m) ≤ tally x y w := by
  induction w with
  | nil =>
    obtain ⟨i, hi, _⟩ := ex
    simp at hi
  | cons b w ih =>
    obtain ⟨i, hi, e⟩ := ex
    rw [List.length_cons, cast_succ]
    simp only [tally]
    cases i with
    | zero =>
      have g := tally_ge m x y hx hy w
      rw [bit_zero] at e
      subst e
      simp only [ite_true]
      grind
    | succ j =>
      have g := ih ⟨j, by simpa using hi, e⟩
      split <;> grind

/-- The row of a word: its tally against the polarities. -/
theorem row_flips (n : Nat) (P Q : List Bool → Rat) (s : List Bool) :
    ∀ w ∈ words n,
      sum (List.range n) (fun i => if (bit i w ^^ bit i s) = true then P w else Q w) =
        tally (P w) (Q w) (flips w s) := by
  intro w hw
  have wl := mem_words _ w hw
  rw [← row_tally, flips_length, wl]
  apply sum_congr
  intro i hi
  rw [flips_bit w s i (by have := List.mem_range.mp hi; omega)]

/-! Senza ottimalità resta solo `1 − W`. -/

/-- An even number `n = 2k + 2` of readers, any two laws and any polarity:
the wrong masses of the readers sum to at least `1 − W`, with `W` the wrong
mass of the parity of all the bits. For `W = 0` this is
`Universe.ParityReaders.even_parity_obstruction`. -/
theorem even_noisy_obstruction (k : Nat) (P Q : List Bool → Rat) (s : List Bool)
    (len : s.length = 2 * k + 2) (hp : ∀ w, 0 ≤ P w) (hq : ∀ w, 0 ≤ Q w)
    (nP : sum (words (2 * k + 2)) P = 1) (nQ : sum (words (2 * k + 2)) Q = 1) :
    1 - wrongMass (words (2 * k + 2)) P Q parity ≤
      sum (List.range (2 * k + 2)) (fun i =>
        wrongMass (words (2 * k + 2)) P Q (fun w => bit i w ^^ bit i s)) := by
  unfold wrongMass
  rw [ShapleyReaders.sum_swap, sum_congr _ _ _ (row_flips (2 * k + 2) P Q s)]
  cases hs : parity s
  · have key : sum (words (2 * k + 2)) (fun w => Q w + -1 *
          (if parity w = true then P w else Q w)) ≤
        sum (words (2 * k + 2)) (fun w => tally (P w) (Q w) (flips w s)) := by
      apply sum_le
      intro w hw
      have wl := mem_words _ w hw
      have fp := flips_parity w s (by omega)
      rw [hs] at fp
      have p0 := hp w
      cases hw' : parity w
      · have g := tally_ge 0 (P w) (Q w) (hp w) (hq w) (flips w s)
        simp only [Bool.false_eq_true, ite_false]
        grind
      · rw [hw'] at fp
        have : ¬ ∀ b ∈ flips w s, b = !false := by
          intro all
          have := parity_all _ all
          rw [fp, flips_length, wl] at this
          simp at this
        have g := tally_false 0 (P w) (Q w) (hp w) (hq w) (flips w s)
          (exists_bit false _ this)
        simp only [ite_true]
        grind
    rw [sum_add, sum_mul, nQ] at key
    grind
  · have key : sum (words (2 * k + 2)) (fun w => P w + -1 *
          (if parity w = true then P w else Q w)) ≤
        sum (words (2 * k + 2)) (fun w => tally (P w) (Q w) (flips w s)) := by
      apply sum_le
      intro w hw
      have wl := mem_words _ w hw
      have fp := flips_parity w s (by omega)
      rw [hs] at fp
      have q0 := hq w
      cases hw' : parity w
      · rw [hw'] at fp
        have : ¬ ∀ b ∈ flips w s, b = !true := by
          intro all
          have := parity_none _ (by simpa using all)
          rw [fp] at this
          cases this
        have g := tally_true 0 (P w) (Q w) (hp w) (hq w) (flips w s)
          (exists_bit true _ this)
        simp only [Bool.false_eq_true, ite_false]
        grind
      · have g := tally_ge 0 (P w) (Q w) (hp w) (hq w) (flips w s)
        simp only [ite_true]
        grind
    rw [sum_add, sum_mul, nP] at key
    grind

/-! L'ostruzione con la parità ottima. -/

/-- An even number `n = 2k + 2` of readers. Let the parity of all the bits be
an optimal decoder: `Q ≤ P` on the even words and `P ≤ Q` on the odd ones.
Then, whatever polarity `s` each reader uses, the wrong masses of the readers
sum to at least `1 + (n − 1) W`, with `W` the wrong mass of the parity. For
`W = 0` this is `Universe.ParityReaders.even_parity_obstruction`. -/
theorem even_optimal_obstruction (k : Nat) (P Q : List Bool → Rat) (s : List Bool)
    (len : s.length = 2 * k + 2)
    (nP : sum (words (2 * k + 2)) P = 1) (nQ : sum (words (2 * k + 2)) Q = 1)
    (opt : ∀ w ∈ words (2 * k + 2),
      (parity w = false → Q w ≤ P w) ∧ (parity w = true → P w ≤ Q w)) :
    1 + ((2 * k + 1 : Nat) : Rat) * wrongMass (words (2 * k + 2)) P Q parity ≤
      sum (List.range (2 * k + 2)) (fun i =>
        wrongMass (words (2 * k + 2)) P Q (fun w => bit i w ^^ bit i s)) := by
  unfold wrongMass
  rw [ShapleyReaders.sum_swap, sum_congr _ _ _ (row_flips (2 * k + 2) P Q s)]
  have size : ∀ w ∈ words (2 * k + 2),
      (((flips w s).length : Nat) : Rat) = ((2 * k + 1 : Nat) : Rat) + 1 := by
    intro w hw
    rw [flips_length, mem_words _ w hw]
    exact cast_succ (2 * k + 1)
  cases hs : parity s
  · -- Even polarities: an odd word disagrees and agrees somewhere.
    have key : sum (words (2 * k + 2)) (fun w => Q w + ((2 * k + 1 : Nat) : Rat) *
          (if parity w = true then P w else Q w)) ≤
        sum (words (2 * k + 2)) (fun w => tally (P w) (Q w) (flips w s)) := by
      apply sum_le
      intro w hw
      have wl := mem_words _ w hw
      have sz := size w hw
      have fp := flips_parity w s (by omega)
      rw [hs] at fp
      cases hw' : parity w
      · have g := tally_ge (Q w) (P w) (Q w) ((opt w hw).1 hw') Rat.le_refl (flips w s)
        rw [sz] at g
        simp only [Bool.false_eq_true, ite_false]
        grind
      · rw [hw'] at fp
        have : ¬ ∀ b ∈ flips w s, b = !false := by
          intro all
          have := parity_all _ all
          rw [fp, flips_length, wl] at this
          simp at this
        have g := tally_false (P w) (P w) (Q w) Rat.le_refl ((opt w hw).2 hw') (flips w s)
          (exists_bit false _ this)
        rw [sz] at g
        simp only [ite_true]
        grind
    rw [sum_add, sum_mul, nQ] at key
    exact key
  · -- Odd polarities: an even word disagrees somewhere.
    have key : sum (words (2 * k + 2)) (fun w => P w + ((2 * k + 1 : Nat) : Rat) *
          (if parity w = true then P w else Q w)) ≤
        sum (words (2 * k + 2)) (fun w => tally (P w) (Q w) (flips w s)) := by
      apply sum_le
      intro w hw
      have wl := mem_words _ w hw
      have sz := size w hw
      have fp := flips_parity w s (by omega)
      rw [hs] at fp
      cases hw' : parity w
      · rw [hw'] at fp
        have : ¬ ∀ b ∈ flips w s, b = !true := by
          intro all
          have := parity_none _ (by simpa using all)
          rw [fp] at this
          cases this
        have g := tally_true (Q w) (P w) (Q w) ((opt w hw).1 hw') Rat.le_refl (flips w s)
          (exists_bit true _ this)
        rw [sz] at g
        simp only [Bool.false_eq_true, ite_false]
        grind
      · have g := tally_ge (P w) (P w) (Q w) Rat.le_refl ((opt w hw).2 hw') (flips w s)
        rw [sz] at g
        simp only [ite_true]
        grind
    rw [sum_add, sum_mul, nP] at key
    exact key

/-- A sum with one nonzero term, for any summand. -/
theorem point_mass (n : Nat) (x : List Bool) (hx : x.length = n) (g : List Bool → Rat) :
    sumWords n (fun w => if w = x then g w else 0) = g x := by
  rw [← sumWords_point n x hx (g x)]
  apply sumWords_congr
  intro w _
  by_cases c : w = x
  · simp [c]
  · simp [c]

/-- If no decoder beats the parity of all the bits, then `Q ≤ P` on the even
words and `P ≤ Q` on the odd ones: change the decision on one word. -/
theorem optimal_pointwise (n : Nat) (P Q : List Bool → Rat)
    (best : ∀ d : List Bool → Bool,
      wrongMass (words n) P Q parity ≤ wrongMass (words n) P Q d)
    (w : List Bool) (hw : w ∈ words n) :
    (parity w = false → Q w ≤ P w) ∧ (parity w = true → P w ≤ Q w) := by
  have wl := mem_words _ w hw
  have h := best (fun v => if v = w then !parity w else parity v)
  have e : wrongMass (words n) P Q (fun v => if v = w then !parity w else parity v) =
      wrongMass (words n) P Q parity +
        (if parity w = true then Q w - P w else P w - Q w) := by
    unfold wrongMass
    rw [sum_words, sum_words,
      ← point_mass n w wl (fun v => if parity v = true then Q v - P v else P v - Q v),
      ← sumWords_add]
    apply sumWords_congr
    intro v _
    by_cases c : v = w
    · subst c
      cases parity v <;> simp <;> grind
    · simp [c] <;> grind
  rw [e] at h
  constructor <;> intro p <;> rw [p] at h <;> simp at h <;> grind

/-- The converse, the Bayes rule: if `Q ≤ P` on the even words and `P ≤ Q` on
the odd ones, no decoder beats the parity of all the bits. On each word the
parity pays the smaller of the two masses. -/
theorem pointwise_optimal (n : Nat) (P Q : List Bool → Rat)
    (opt : ∀ w ∈ words n,
      (parity w = false → Q w ≤ P w) ∧ (parity w = true → P w ≤ Q w))
    (d : List Bool → Bool) :
    wrongMass (words n) P Q parity ≤ wrongMass (words n) P Q d := by
  apply sum_le
  intro w hw
  obtain ⟨a, b⟩ := opt w hw
  cases hp : parity w <;> cases hd : d w <;> simp <;> grind

/-- The parity of all the bits is an optimal decoder exactly when `Q ≤ P` on
the even words and `P ≤ Q` on the odd ones. -/
theorem optimal_iff_pointwise (n : Nat) (P Q : List Bool → Rat) :
    (∀ d : List Bool → Bool,
      wrongMass (words n) P Q parity ≤ wrongMass (words n) P Q d) ↔
    ∀ w ∈ words n,
      (parity w = false → Q w ≤ P w) ∧ (parity w = true → P w ≤ Q w) :=
  ⟨fun best w hw => optimal_pointwise n P Q best w hw, pointwise_optimal n P Q⟩

/-! Le leggi che raggiungono il limite. -/

/-- The word of `n` true bits with a false one at `j`. -/
def hole : Nat → Nat → List Bool
  | 0, _ => []
  | n+1, 0 => false :: List.replicate n true
  | n+1, j+1 => true :: hole n j

theorem hole_length : ∀ n j : Nat, (hole n j).length = n
  | 0, _ => rfl
  | n+1, 0 => by simp [hole]
  | n+1, j+1 => by simp [hole, hole_length n j]

theorem hole_parity : ∀ n j : Nat, j < n → parity (hole n j) = decide (n % 2 = 0)
  | 0, _, h => by omega
  | n+1, 0, _ => by
    have := parity_all (List.replicate n true) (by simp)
    simp only [hole, parity, this, List.length_replicate, Bool.false_bne]
    by_cases e : n % 2 = 1
    · have : (n + 1) % 2 = 0 := by omega
      simp [e, this]
    · have : ¬ (n + 1) % 2 = 0 := by omega
      simp [e, this]
  | n+1, j+1, h => by
    have := hole_parity n j (by omega)
    simp only [hole, parity, this]
    by_cases e : n % 2 = 0
    · have : ¬ (n + 1) % 2 = 0 := by omega
      simp [e, this]
    · have : (n + 1) % 2 = 0 := by omega
      simp [e, this]

theorem hole_bit : ∀ n i j : Nat, i < n → j < n → bit i (hole n j) = decide (i ≠ j)
  | 0, _, _, h, _ => by omega
  | n+1, 0, 0, _, _ => by simp [hole, bit_zero]
  | n+1, i+1, 0, h, _ => by
    simp only [hole, bit_succ]
    rw [bit_replicate n i true (by omega)]
    simp
  | n+1, 0, j+1, _, _ => by simp [hole, bit_zero]
  | n+1, i+1, j+1, hi, hj => by
    simp only [hole, bit_succ]
    rw [hole_bit n i j (by omega) (by omega)]
    simp

/-- The first law: mass `1 − λ` on `0…0` and `λ` on `1…1`. -/
def lawP (n : Nat) (lam : Rat) (w : List Bool) : Rat :=
  (if w = List.replicate n false then 1 - lam else 0) +
    (if w = List.replicate n true then lam else 0)

/-- The second law: mass `c` on each word with a single zero; `c = 1/n`. -/
def lawQ (n : Nat) (c : Rat) (w : List Bool) : Rat :=
  c * sum (List.range n) (fun j => if w = hole n j then 1 else 0)

theorem lawP_nonneg (n : Nat) (lam : Rat) (l0 : 0 ≤ lam) (l1 : lam ≤ 1) (w : List Bool) :
    0 ≤ lawP n lam w := by
  unfold lawP
  split <;> split <;> grind

theorem lawQ_nonneg (n : Nat) (c : Rat) (c0 : 0 ≤ c) (w : List Bool) : 0 ≤ lawQ n c w := by
  unfold lawQ
  apply Rat.mul_nonneg c0
  apply sum_nonneg
  intro j _
  split <;> decide +kernel

theorem lawP_sum (n : Nat) (lam : Rat) : sum (words n) (lawP n lam) = 1 := by
  rw [sum_words]
  unfold lawP
  rw [sumWords_add, sumWords_point _ _ (by simp), sumWords_point _ _ (by simp)]
  grind

/-- Exchange a sum over the words with a sum over the holes. -/
theorem holes_sum (n : Nat) (g : List Bool → Rat) :
    sumWords n (fun w => sum (List.range n) (fun j => if w = hole n j then g w else 0)) =
      sum (List.range n) (fun j => g (hole n j)) := by
  rw [← sum_words, ShapleyReaders.sum_swap]
  apply sum_congr
  intro j _
  rw [sum_words]
  exact point_mass n (hole n j) (hole_length n j) g

theorem lawQ_sum (n : Nat) (c : Rat) : sum (words n) (lawQ n c) = c * (n : Rat) := by
  rw [sum_words]
  unfold lawQ
  rw [sumWords_mul, holes_sum n (fun _ => 1), FiniteIdentifiability.sum_const,
    List.length_range]
  grind

/-- On an even number of readers the second law lives on the odd words. -/
theorem lawQ_even (n : Nat) (c : Rat) (hn : n % 2 = 0) (w : List Bool)
    (hw : parity w = false) : lawQ n c w = 0 := by
  unfold lawQ
  rw [sum_congr _ _ (fun _ => (0 : Rat)) ?_, sum_zero]
  · grind
  · intro j hj
    have hp := hole_parity n j (List.mem_range.mp hj)
    have ne : w ≠ hole n j := by
      intro e
      rw [← e, hw] at hp
      simp [hn] at hp
    simp [ne]

/-- On an even number of readers the first law lives on the even words. -/
theorem lawP_odd (n : Nat) (lam : Rat) (hn : n % 2 = 0) (w : List Bool)
    (hw : parity w = true) : lawP n lam w = 0 := by
  have n0 : w ≠ List.replicate n false := by
    intro e
    have := parity_none w (by rw [e]; simp)
    rw [hw] at this
    cases this
  have n1 : w ≠ List.replicate n true := by
    intro e
    have := parity_all w (by rw [e]; simp)
    rw [hw, e, List.length_replicate] at this
    have odd : ¬ n % 2 = 1 := by omega
    simp [odd] at this
  unfold lawP
  simp only [n0, n1, ite_false]
  grind

/-- Every reader alone has wrong mass `λ + c`. -/
theorem witness_single (n i : Nat) (hi : i < n) (lam c : Rat) :
    wrongMass (words n) (lawP n lam) (lawQ n c) (bit i) = lam + c := by
  have a : sumWords n (fun w => if bit i w = true then lawP n lam w else 0) = lam := by
    have e : sumWords n (fun w => if bit i w = true then lawP n lam w else 0) =
        sumWords n (fun w =>
          (if w = List.replicate n false then (if bit i w = true then 1 - lam else 0) else 0) +
          (if w = List.replicate n true then (if bit i w = true then lam else 0) else 0)) := by
      apply sumWords_congr
      intro w _
      unfold lawP
      by_cases hb : bit i w = true
      · simp [hb]
      · simp [hb] <;> grind
    rw [e, sumWords_add, point_mass _ _ (by simp), point_mass _ _ (by simp),
      bit_replicate n i false hi, bit_replicate n i true hi]
    simp <;> grind
  have b : sumWords n (fun w => if bit i w = true then 0 else lawQ n c w) = c := by
    have e : sumWords n (fun w => if bit i w = true then 0 else lawQ n c w) =
        sumWords n (fun w => c * sum (List.range n) (fun j =>
          if w = hole n j then (if bit i w = true then 0 else 1) else 0)) := by
      apply sumWords_congr
      intro w _
      unfold lawQ
      by_cases hb : bit i w = true
      · have z : ∀ j ∈ List.range n,
            (if w = hole n j then (if bit i w = true then (0 : Rat) else 1) else 0) = 0 :=
          fun j _ => by simp [hb]
        rw [sum_congr _ _ (fun _ => (0 : Rat)) z, sum_zero]
        simp [hb] <;> grind
      · simp [hb]
    rw [e, sumWords_mul, holes_sum n (fun w => if bit i w = true then 0 else 1),
      sum_congr _ _ (fun j => if j = i then (fun _ => (1 : Rat)) j else 0) ?_,
      ShapleyReaders.range_pick n i hi]
    · grind
    · intro j hj
      rw [hole_bit n i j hi (List.mem_range.mp hj)]
      by_cases e : j = i
      · simp [e]
      · have : i ≠ j := fun t => e t.symm
        simp [e, this]
  unfold wrongMass
  rw [sum_words]
  have e : sumWords n (fun w => if bit i w = true then lawP n lam w else lawQ n c w) =
      sumWords n (fun w => (if bit i w = true then lawP n lam w else 0) +
        (if bit i w = true then 0 else lawQ n c w)) := by
    apply sumWords_congr
    intro w _
    split <;> grind
  rw [e, sumWords_add, a, b]

/-- The parity of all the bits reads the two laws without error. -/
theorem witness_parity (n : Nat) (hn : n % 2 = 0) (lam c : Rat) :
    wrongMass (words n) (lawP n lam) (lawQ n c) parity = 0 := by
  unfold wrongMass
  refine (sum_congr _ _ (fun _ => (0 : Rat)) ?_).trans (sum_zero _)
  intro w _
  cases hp : parity w
  · simp only [Bool.false_eq_true, ite_false]
    exact lawQ_even n c hn w hp
  · simp only [ite_true]
    exact lawP_odd n lam hn w hp

theorem witness_disjoint (n : Nat) (hn : n % 2 = 0) (lam c : Rat) (w : List Bool) :
    lawP n lam w * lawQ n c w = 0 := by
  cases hp : parity w
  · rw [lawQ_even n c hn w hp]
    grind
  · rw [lawP_odd n lam hn w hp]
    grind

/-- The noisy family on `n = 2k + 2` readers read by the parity of all the
bits: with `c = 1/n`, every reader has wrong mass `2δ + (1 − 2δ)(λ + 1/n)`,
the parity has wrong mass `2δ`, optimal for `δ ≤ 1/2`, and the information is
`(1 − 2δ)²`. -/
theorem noisy_parity_even_all (k : Nat) (lam c δ : Rat) (l0 : 0 ≤ lam) (l1 : lam ≤ 1)
    (c0 : 0 ≤ c) (hc : c * ((2 * k + 2 : Nat) : Rat) = 1) (d0 : 0 ≤ δ) (d1 : δ ≤ 1) :
    let n := 2 * k + 2
    let P := fun w => mix δ (lawP n lam w) (lawQ n c w)
    let Q := fun w => mix δ (lawQ n c w) (lawP n lam w)
    sum (words n) P = 1 ∧ sum (words n) Q = 1 ∧ (∀ w, 0 ≤ P w ∧ 0 ≤ Q w) ∧
    (∀ i, i < n → wrongMass (words n) P Q (bit i) = 2 * δ + (1 - 2 * δ) * (lam + c)) ∧
    wrongMass (words n) P Q parity = 2 * δ ∧
    (2 * δ ≤ 1 → ∀ d : List Bool → Bool, 2 * δ ≤ wrongMass (words n) P Q d) ∧
    information (words n) P Q = (1 - 2 * δ) * (1 - 2 * δ) := by
  intro n P Q
  have hn : n % 2 = 0 := by omega
  obtain ⟨nP, nQ, nn, single, joint, best, info⟩ :=
    mixed_family (words n) (lawP n lam) (lawQ n c) δ d0 d1
      (lawP_nonneg n lam l0 l1) (lawQ_nonneg n c c0) (lawP_sum n lam)
      ((lawQ_sum n c).trans hc) (fun w _ => witness_disjoint n hn lam c w) parity
      (witness_parity n hn lam c)
  refine ⟨nP, nQ, nn, ?_, joint, best, info⟩
  intro i hi
  rw [single (bit i) ((lam + c) / 2) (by rw [witness_single n i hi]; grind)]
  grind

/-! La caratterizzazione. -/

/-- Negating a decoder exchanges right and wrong. -/
theorem wrong_not {X : Type} (xs : List X) (P Q : X → Rat) (d : X → Bool) :
    wrongMass xs P Q (fun x => !d x) = sum xs P + sum xs Q - wrongMass xs P Q d := by
  unfold wrongMass
  have h : sum xs (fun x => (if (!d x) = true then P x else Q x) +
      (if d x = true then P x else Q x)) = sum xs (fun x => P x + Q x) := by
    apply sum_congr
    intro x _
    cases d x <;> simp <;> grind
  rw [sum_add, sum_add] at h
  grind

/-- The witness for wrong masses at most one, with every reader reading its
own bit. -/
theorem witness (k : Nat) (W m : Rat) (W0 : 0 ≤ W) (W1 : W ≤ 1) (m1 : m ≤ 1)
    (le : 1 + ((2 * k + 1 : Nat) : Rat) * W ≤ ((2 * k + 2 : Nat) : Rat) * m) :
    ∃ P Q : List Bool → Rat, (∀ w, 0 ≤ P w ∧ 0 ≤ Q w) ∧
      sum (words (2 * k + 2)) P = 1 ∧ sum (words (2 * k + 2)) Q = 1 ∧
      wrongMass (words (2 * k + 2)) P Q parity = W ∧
      (∀ d : List Bool → Bool, W ≤ wrongMass (words (2 * k + 2)) P Q d) ∧
      ∀ i, i < 2 * k + 2 → wrongMass (words (2 * k + 2)) P Q (bit i) = m := by
  have sz : ((2 * k + 2 : Nat) : Rat) = ((2 * k + 1 : Nat) : Rat) + 1 := cast_succ (2 * k + 1)
  have r0 : (0 : Rat) ≤ ((2 * k + 1 : Nat) : Rat) := Rat.natCast_nonneg
  rw [sz] at le
  obtain ⟨c, hc⟩ : ∃ c : Rat, c * (((2 * k + 1 : Nat) : Rat) + 1) = 1 :=
    ⟨1 / (((2 * k + 1 : Nat) : Rat) + 1), Rat.div_mul_cancel (by grind)⟩
  have c0 : 0 ≤ c := by
    apply Rat.not_lt.mp
    intro neg
    have := Rat.mul_pos (show 0 < -c by grind)
      (show 0 < ((2 * k + 1 : Nat) : Rat) + 1 by grind)
    grind
  rcases Classical.em (W < 1) with lt | top
  · obtain ⟨x, hx⟩ : ∃ x : Rat, x * (1 - W) = m - W :=
      ⟨(m - W) / (1 - W), Rat.div_mul_cancel (by grind)⟩
    have x1 : x ≤ 1 := by
      apply Rat.not_lt.mp
      intro big
      have := Rat.mul_pos (show 0 < x - 1 by grind) (show 0 < 1 - W by grind)
      grind
    have xc : c ≤ x := by
      apply Rat.not_lt.mp
      intro small
      have p := Rat.mul_pos (Rat.mul_pos (show 0 < c - x by grind) (show 0 < 1 - W by grind))
        (show 0 < ((2 * k + 1 : Nat) : Rat) + 1 by grind)
      have e : (c - x) * (1 - W) * (((2 * k + 1 : Nat) : Rat) + 1) =
          (1 - W) * (c * (((2 * k + 1 : Nat) : Rat) + 1)) -
            (x * (1 - W)) * (((2 * k + 1 : Nat) : Rat) + 1) := by grind
      rw [hc, hx] at e
      grind
    obtain ⟨nP, nQ, nn, single, joint, best, _⟩ :=
      noisy_parity_even_all k (x - c) c (W / 2) (by grind) (by grind) c0 (by rw [sz]; exact hc)
        (by grind) (by grind)
    refine ⟨_, _, nn, nP, nQ, by rw [joint]; grind, ?_, ?_⟩
    · intro d
      have := best (by grind) d
      grind
    · intro i hi
      rw [single i hi]
      have e : (1 - 2 * (W / 2)) * (x - c + c) = x * (1 - W) := by grind
      rw [e, hx]
      grind
  · have w1 : W = 1 := by grind
    have me : m = 1 := by
      rw [w1] at le
      apply Rat.le_antisymm m1
      apply Rat.not_lt.mp
      intro small
      have := Rat.mul_pos (show 0 < 1 - m by grind)
        (show 0 < ((2 * k + 1 : Nat) : Rat) + 1 by grind)
      grind
    obtain ⟨nP, nQ, nn, single, joint, best, _⟩ :=
      noisy_parity_even_all k 0 c (1 / 2) (by decide +kernel) (by decide +kernel) c0
        (by rw [sz]; exact hc) (by decide +kernel) (by decide +kernel)
    refine ⟨_, _, nn, nP, nQ, by rw [joint, w1]; decide +kernel, ?_, ?_⟩
    · intro d
      have := best (by decide +kernel) d
      grind
    · intro i hi
      rw [single i hi, me]
      grind

/-- The characterization for an even number `n = 2k + 2` of readers. Two laws
on the words of `n` bits for which the parity of all the bits is an optimal
decoder of wrong mass `W` and every reader, with some polarity, has the same
wrong mass `m`, exist exactly when
`1 + (n − 1) W ≤ n m` and `1 + (n − 1) W ≤ n (2 − m)`.
In errors, `W = 2δ` and `m = 2e`: `δ + (1 − 2δ)/(2n) ≤ e ≤ 1 − δ − (1 − 2δ)/(2n)`. -/
theorem even_parity_errors_iff (k : Nat) (W m : Rat) (W0 : 0 ≤ W) (W1 : W ≤ 1) :
    (∃ (P Q : List Bool → Rat) (s : List Bool), s.length = 2 * k + 2 ∧
      (∀ w, 0 ≤ P w ∧ 0 ≤ Q w) ∧
      sum (words (2 * k + 2)) P = 1 ∧ sum (words (2 * k + 2)) Q = 1 ∧
      wrongMass (words (2 * k + 2)) P Q parity = W ∧
      (∀ d : List Bool → Bool, W ≤ wrongMass (words (2 * k + 2)) P Q d) ∧
      ∀ i, i < 2 * k + 2 →
        wrongMass (words (2 * k + 2)) P Q (fun w => bit i w ^^ bit i s) = m) ↔
    1 + ((2 * k + 1 : Nat) : Rat) * W ≤ ((2 * k + 2 : Nat) : Rat) * m ∧
      1 + ((2 * k + 1 : Nat) : Rat) * W ≤ ((2 * k + 2 : Nat) : Rat) * (2 - m) := by
  constructor
  · rintro ⟨P, Q, s, len, _, nP, nQ, joint, best, single⟩
    have opt := optimal_pointwise (2 * k + 2) P Q (by rw [joint]; exact best)
    constructor
    · have h := even_optimal_obstruction k P Q s len nP nQ opt
      rw [joint, sum_congr _ _ (fun _ => m) (fun i hi => single i (List.mem_range.mp hi)),
        FiniteIdentifiability.sum_const, List.length_range] at h
      exact h
    · have h := even_optimal_obstruction k P Q (flips s (List.replicate (2 * k + 2) true))
        (by rw [flips_length, len]) nP nQ opt
      rw [joint, sum_congr _ _ (fun _ => 2 - m) ?_,
        FiniteIdentifiability.sum_const, List.length_range] at h
      · exact h
      · intro i hi
        have il := List.mem_range.mp hi
        have e : (fun w => bit i w ^^ bit i (flips s (List.replicate (2 * k + 2) true))) =
            fun w => !(bit i w ^^ bit i s) := by
          funext w
          rw [flips_bit s _ i (by omega), bit_replicate _ i true il]
          cases bit i w <;> cases bit i s <;> rfl
        rw [e, wrong_not, nP, nQ, single i il]
        grind
  · rintro ⟨lo, hi⟩
    rcases Classical.em (m ≤ 1) with small | big
    · obtain ⟨P, Q, nn, nP, nQ, joint, best, single⟩ := witness k W m W0 W1 small lo
      refine ⟨P, Q, List.replicate (2 * k + 2) false, by simp, nn, nP, nQ, joint, best, ?_⟩
      intro i il
      have e : (fun w => bit i w ^^ bit i (List.replicate (2 * k + 2) false)) = bit i := by
        funext w
        rw [bit_replicate _ i false il]
        simp
      rw [e, single i il]
    · obtain ⟨P, Q, nn, nP, nQ, joint, best, single⟩ :=
        witness k W (2 - m) W0 W1 (by grind) hi
      refine ⟨P, Q, List.replicate (2 * k + 2) true, by simp, nn, nP, nQ, joint, best, ?_⟩
      intro i il
      have e : (fun w => bit i w ^^ bit i (List.replicate (2 * k + 2) true)) =
          fun w => !bit i w := by
        funext w
        rw [bit_replicate _ i true il]
        simp
      rw [e, wrong_not, nP, nQ, single i il]
      grind

/-- Four readers and joint error `1/100` by the parity of all the bits: the
individual error `53/400` is reached and `13/100` is not. -/
theorem four_readers_point :
    (∃ (P Q : List Bool → Rat) (s : List Bool), s.length = 4 ∧
      (∀ w, 0 ≤ P w ∧ 0 ≤ Q w) ∧ sum (words 4) P = 1 ∧ sum (words 4) Q = 1 ∧
      wrongMass (words 4) P Q parity = 2 * (1/100) ∧
      (∀ d : List Bool → Bool, 2 * (1/100) ≤ wrongMass (words 4) P Q d) ∧
      ∀ i, i < 4 → wrongMass (words 4) P Q (fun w => bit i w ^^ bit i s) = 2 * (53/400)) ∧
    ¬ ∃ (P Q : List Bool → Rat) (s : List Bool), s.length = 4 ∧
      (∀ w, 0 ≤ P w ∧ 0 ≤ Q w) ∧ sum (words 4) P = 1 ∧ sum (words 4) Q = 1 ∧
      wrongMass (words 4) P Q parity = 2 * (1/100) ∧
      (∀ d : List Bool → Bool, 2 * (1/100) ≤ wrongMass (words 4) P Q d) ∧
      ∀ i, i < 4 → wrongMass (words 4) P Q (fun w => bit i w ^^ bit i s) = 2 * (13/100) := by
  constructor
  · exact (even_parity_errors_iff 1 (2 * (1/100)) (2 * (53/400)) (by decide +kernel)
      (by decide +kernel)).mpr (by decide +kernel)
  · intro h
    have := (even_parity_errors_iff 1 (2 * (1/100)) (2 * (13/100)) (by decide +kernel)
      (by decide +kernel)).mp h
    revert this
    decide +kernel

end Universe.EvenReaders
