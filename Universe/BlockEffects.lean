/-
Registri a blocchi contro ogni effetto, e soglie come tagli.

Un effetto sul frammento è un peso `M` sulle configurazioni visibili con
forma quadratica fra zero e la norma (`Effect`). La matrice ridotta è una
matrice di Gram: `E = entry 1 0` e `O = entry 0 1` sono positive, e la
differenza dei due rami è `(a² − b²)(E − O)` per ogni disposizione
(`entry_diff`). Quindi ogni effetto ha somma degli errori almeno
`b² (tr E + tr O)` (`every_effect`), senza ipotesi sulla disposizione.

Se un blocco è tutto visibile la lettura della sua parità raggiunge il
limite (`parity_attains`); sull'elenco completo delle configurazioni
`tr E = tr O = T`, la massa è `(a² + b²) T` e l'ottimo è `2 b² T`
(`whole_block`). Se manca un bit in ogni blocco ogni effetto sbaglia la
massa intera (`blind_fragment`). I due casi esauriscono le disposizioni
(`layout_dichotomy`). `complex_effect` riduce un effetto hermitiano su
`ℚ(i)` alla sua parte reale.

Soglie. `two_state_bound` è il limite di Helstrom al quadrato per due stati
di uguale norma in dimensione qualunque, dalla sola compressione
dell'effetto ai due stati: `(p − q)² ≤ N² − |g|²`. `qubit_cut` dice che su
un qubit un guadagno razionale `t ≥ 0` è raggiunto da un effetto
esattamente quando `4 t² ≤ |r − r'|²`: la soglia è un taglio e non serve
alcuna radice. `maximum_iff` dice quando il taglio ha un massimo.
`block_cut` è la soglia dei blocchi nella forma `V² ≤ 4 ε (1 − ε)`.
-/
import Universe.BlockStates
import Universe.EffectsGeneral
import Universe.VisibilityCut

namespace Universe.BlockEffects
open Universe.BlockRecords
open Universe.BlockStates
open Universe.Ring (Gauss)
open Universe.JointReaders (sum sum_cons sum_congr sum_mul sum_le sum_nonneg sq_nonneg le_of_sq)

/-! Somme. -/

theorem sum_add {α : Type} (s : List α) (f g : α → Rat) :
    sum s (fun i => f i + g i) = sum s f + sum s g := by
  induction s with
  | nil => exact (Rat.add_zero 0).symm
  | cons i s ih => rw [sum_cons, sum_cons, sum_cons, ih]; grind

theorem sum_zero {α : Type} (s : List α) : sum s (fun _ => (0 : Rat)) = 0 := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [sum_cons, ih]; grind

theorem sum_append {α : Type} (s t : List α) (f : α → Rat) :
    sum (s ++ t) f = sum s f + sum t f := by
  induction s with
  | nil => exact (Rat.zero_add _).symm
  | cons i s ih => rw [List.cons_append, sum_cons, sum_cons, ih]; grind

theorem sum_map {α β : Type} (s : List α) (g : α → β) (f : β → Rat) :
    sum (s.map g) f = sum s (fun i => f (g i)) := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [List.map_cons, sum_cons, sum_cons, ih]

theorem sum_flatMap {α β : Type} (s : List α) (g : α → List β) (f : β → Rat) :
    sum (s.flatMap g) f = sum s (fun i => sum (g i) f) := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [List.flatMap_cons, sum_append, sum_cons, ih]

theorem sumWords_add (n : Nat) (f g : List Bool → Rat) :
    sumWords n (fun w => f w + g w) = sumWords n f + sumWords n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [sumWords, ih]; grind

theorem sumWords_le (n : Nat) (f g : List Bool → Rat) (h : ∀ w, f w ≤ g w) :
    sumWords n f ≤ sumWords n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    simp only [sumWords]
    have h1 := ih (fun w => f (false :: w)) (fun w => g (false :: w)) fun w => h _
    have h2 := ih (fun w => f (true :: w)) (fun w => g (true :: w)) fun w => h _
    grind

theorem sumHidden_add (ks : List Nat) (f g : List (List Bool) → Rat) :
    sumHidden ks (fun hs => f hs + g hs) = sumHidden ks f + sumHidden ks g := by
  induction ks generalizing f g with
  | nil => rfl
  | cons k ks ih => simp only [sumHidden, ih, sumWords_add]

theorem sumHidden_le (ks : List Nat) (f g : List (List Bool) → Rat) (h : ∀ hs, f hs ≤ g hs) :
    sumHidden ks f ≤ sumHidden ks g := by
  induction ks generalizing f g with
  | nil => exact h []
  | cons k ks ih =>
    simp only [sumHidden]
    exact sumWords_le _ _ _ fun w => ih _ _ fun hs => h _

theorem sumHidden_zero (ks : List Nat) : sumHidden ks (fun _ => (0 : Rat)) = 0 := by
  have h := sumHidden_mul ks 0 (fun _ => (0 : Rat))
  simp only [Rat.zero_mul] at h
  exact h

/-- A finite sum commutes with the partial trace. -/
theorem sumHidden_sum {α : Type} (ks : List Nat) (s : List α)
    (F : α → List (List Bool) → Rat) :
    sum s (fun x => sumHidden ks (F x)) = sumHidden ks (fun hs => sum s (fun x => F x hs)) := by
  induction s with
  | nil => exact (sumHidden_zero ks).symm
  | cons i s ih =>
    simp only [sum_cons]
    rw [ih, ← sumHidden_add]

/-! La decomposizione dei due rami. -/

theorem coeff_split (a b : Rat) (s : List Bool) :
    coeff a b s = a * coeff 1 0 s + b * coeff 0 1 s := by
  by_cases h1 : s.all (fun x => !x) <;> by_cases h2 : s.all id <;> simp [coeff, h1, h2] <;>
    grind

theorem coeff_orth (s : List Bool) : coeff 1 0 s * coeff 0 1 s = 0 := by
  by_cases h1 : s.all (fun x => !x) <;> by_cases h2 : s.all id <;> simp [coeff, h1, h2]

/-- The difference of the two branches is `(a² − b²)(E − O)`, for every
layout and off the diagonal as well. The cross terms cancel. -/
theorem entry_diff (a b : Rat) (ks : List Nat) (xs ys : List (List Bool)) :
    entry a b ks xs ys - entry b a ks xs ys =
      (a * a - b * b) * (entry 1 0 ks xs ys - entry 0 1 ks xs ys) := by
  have h : entry a b ks xs ys = entry b a ks xs ys +
      ((a * a - b * b) * entry 1 0 ks xs ys + (b * b - a * a) * entry 0 1 ks xs ys) := by
    unfold entry
    rw [← sumHidden_mul, ← sumHidden_mul, ← sumHidden_add, ← sumHidden_add]
    apply sumHidden_congr
    intro hs _
    simp only [amp]
    rw [coeff_split a b ((glue xs hs).map parity), coeff_split a b ((glue ys hs).map parity),
      coeff_split b a ((glue xs hs).map parity), coeff_split b a ((glue ys hs).map parity)]
    grind
  grind

/-- On the diagonal the reduced matrix is `a² E + b² O`. -/
theorem entry_diag (a b : Rat) (ks : List Nat) (xs : List (List Bool)) :
    entry a b ks xs xs = a * a * entry 1 0 ks xs xs + b * b * entry 0 1 ks xs xs := by
  unfold entry
  rw [← sumHidden_mul, ← sumHidden_mul, ← sumHidden_add]
  apply sumHidden_congr
  intro hs _
  simp only [amp]
  have o := coeff_orth ((glue xs hs).map parity)
  rw [coeff_split a b ((glue xs hs).map parity)]
  grind

/-! Effetti. -/

abbrev Config := List (List Bool)
abbrev Weight := Config → Config → Rat

/-- The quadratic form `Σ w x · M x y · w y` on the configurations `cs`. -/
def quad (M : Weight) (cs : List Config) (w : Config → Rat) : Rat :=
  sum cs (fun x => sum cs (fun y => w x * M x y * w y))

/-- `0 ≤ M ≤ 1` on the configurations `cs`: every real vector has quadratic
form between zero and its squared norm. No restriction on the entries. -/
def Effect (M : Weight) (cs : List Config) : Prop :=
  ∀ w : Config → Rat, 0 ≤ quad M cs w ∧ quad M cs w ≤ sum cs (fun x => w x * w x)

/-- Sum of the two errors when `M` accepts the branch `(a, b)`: twice the
error at equal priors, on unnormalized states. -/
def errorSum (a b : Rat) (ks : List Nat) (M : Weight) (cs : List Config) : Rat :=
  (trace a b ks cs - response a b ks M cs) + response b a ks M cs

/-- The response is a partial trace of quadratic forms: the reduced matrix
is the Gram matrix of the vectors `x ↦ amp (glue x hs)`. -/
theorem response_gram (c d : Rat) (ks : List Nat) (M : Weight) (cs : List Config) :
    response c d ks M cs =
      sumHidden ks (fun hs => quad M cs (fun x => amp c d (glue x hs))) := by
  unfold response quad entry
  rw [← sumHidden_sum]
  apply sum_congr
  intro x _
  rw [← sumHidden_sum]
  apply sum_congr
  intro y _
  rw [← sumHidden_mul]
  apply sumHidden_congr
  intro hs _
  grind

theorem trace_gram (c d : Rat) (ks : List Nat) (cs : List Config) :
    trace c d ks cs =
      sumHidden ks (fun hs => sum cs (fun x => amp c d (glue x hs) * amp c d (glue x hs))) := by
  unfold trace entry
  rw [← sumHidden_sum]

/-- An effect on a reduced state answers between zero and the trace. -/
theorem response_bounds (c d : Rat) (ks : List Nat) (M : Weight) (cs : List Config)
    (hM : Effect M cs) :
    0 ≤ response c d ks M cs ∧ response c d ks M cs ≤ trace c d ks cs := by
  rw [response_gram, trace_gram]
  constructor
  · rw [← sumHidden_zero ks]
    exact sumHidden_le _ _ _ fun hs => (hM _).1
  · exact sumHidden_le _ _ _ fun hs => (hM _).2

theorem response_diff (a b : Rat) (ks : List Nat) (M : Weight) (cs : List Config) :
    response a b ks M cs - response b a ks M cs =
      (a * a - b * b) * (response 1 0 ks M cs - response 0 1 ks M cs) := by
  have h : response a b ks M cs = response b a ks M cs +
      ((a * a - b * b) * response 1 0 ks M cs + (b * b - a * a) * response 0 1 ks M cs) := by
    unfold response
    rw [← sum_mul, ← sum_mul, ← sum_add, ← sum_add]
    apply sum_congr
    intro x _
    rw [← sum_mul, ← sum_mul, ← sum_add, ← sum_add]
    apply sum_congr
    intro y _
    have e := entry_diff a b ks x y
    grind
  grind

theorem trace_split (a b : Rat) (ks : List Nat) (cs : List Config) :
    trace a b ks cs = a * a * trace 1 0 ks cs + b * b * trace 0 1 ks cs := by
  unfold trace
  rw [← sum_mul, ← sum_mul, ← sum_add]
  apply sum_congr
  intro x _
  exact entry_diag a b ks x

/-- No effect separates the branches by more than `(a² − b²) tr E`. -/
theorem gain_le (a b : Rat) (ks : List Nat) (M : Weight) (cs : List Config)
    (hM : Effect M cs) (ord : b * b ≤ a * a) :
    response a b ks M cs - response b a ks M cs ≤ (a * a - b * b) * trace 1 0 ks cs := by
  rw [response_diff]
  have h1 := (response_bounds 1 0 ks M cs hM).2
  have h0 := (response_bounds 0 1 ks M cs hM).1
  exact Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)

/-- Every effect, every layout, every list of configurations: the sum of the
two errors is at least `b² (tr E + tr O)`. -/
theorem every_effect (a b : Rat) (ks : List Nat) (M : Weight) (cs : List Config)
    (hM : Effect M cs) (ord : b * b ≤ a * a) :
    b * b * (trace 1 0 ks cs + trace 0 1 ks cs) ≤ errorSum a b ks M cs := by
  have g := gain_le a b ks M cs hM ord
  have t := trace_split a b ks cs
  unfold errorSum
  grind

/-! La lettura della parità di un blocco. -/

/-- Accept when block `j` is even: a diagonal projector. -/
def parityEffect (j : Nat) : Weight :=
  fun x y => if x = y ∧ parity (x[j]?.getD []) = false then 1 else 0

theorem sum_indicator (cs : List Config) (nd : cs.Nodup) (x : Config) (hx : x ∈ cs)
    (g : Config → Rat) : sum cs (fun y => if x = y then g y else 0) = g x := by
  induction cs with
  | nil => simp at hx
  | cons c cs ih =>
    obtain ⟨hc, nd'⟩ := List.nodup_cons.mp nd
    rw [sum_cons]
    by_cases e : x = c
    · subst e
      have z : sum cs (fun y => if x = y then g y else 0) = 0 := by
        refine (sum_congr cs _ (fun _ => (0 : Rat)) ?_).trans (sum_zero cs)
        intro y hy
        have : x ≠ y := fun e => hc (e ▸ hy)
        simp [this]
      rw [z]
      simp only [ite_true]
      grind
    · have hx' : x ∈ cs := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h e
        · exact h
      rw [ih nd' hx']
      simp only [e, ite_false]
      grind

theorem parity_quad (j : Nat) (cs : List Config) (nd : cs.Nodup) (w : Config → Rat) :
    quad (parityEffect j) cs w =
      sum cs (fun x => if parity (x[j]?.getD []) = false then w x * w x else 0) := by
  unfold quad
  apply sum_congr
  intro x hx
  by_cases p : parity (x[j]?.getD []) = false
  · have e : sum cs (fun y => w x * parityEffect j x y * w y) =
        sum cs (fun y => if x = y then w x * w y else 0) := by
      apply sum_congr
      intro y _
      by_cases q : x = y
      · subst q
        simp [parityEffect, p]
      · simp [parityEffect, q]
    rw [e, sum_indicator cs nd x hx (fun y => w x * w y)]
    simp [p]
  · have e : sum cs (fun y => w x * parityEffect j x y * w y) = sum cs (fun _ => (0 : Rat)) := by
      apply sum_congr
      intro y _
      simp [parityEffect, p]
    rw [e, sum_zero]
    simp [p]

/-- On distinct configurations the parity reading is an effect. -/
theorem parity_effect (j : Nat) (cs : List Config) (nd : cs.Nodup) :
    Effect (parityEffect j) cs := by
  intro w
  rw [parity_quad j cs nd]
  constructor
  · apply sum_nonneg
    intro x _
    split
    · exact sq_nonneg _
    · exact Rat.le_refl
  · apply sum_le
    intro x _
    split
    · exact Rat.le_refl
    · exact sq_nonneg _

/-- If block `j` is wholly visible its parity reading answers `c² tr E`. -/
theorem parity_response (c d : Rat) (ks : List Nat) (j : Nat) (cs : List Config)
    (nd : cs.Nodup) (hk : ks[j]? = some 0) (has : ∀ xs ∈ cs, ∃ x, xs[j]? = some x) :
    response c d ks (parityEffect j) cs = c * c * trace 1 0 ks cs := by
  unfold response trace
  rw [← sum_mul]
  apply sum_congr
  intro x hx
  obtain ⟨z, hz⟩ := has x hx
  have e : sum cs (fun y => parityEffect j x y * entry c d ks x y) =
      sum cs (fun y => if x = y then
        (if parity (x[j]?.getD []) = false then entry c d ks x y else 0) else 0) := by
    apply sum_congr
    intro y _
    by_cases q : x = y
    · subst q
      by_cases p : parity (x[j]?.getD []) = false <;> simp [parityEffect, p]
    · simp [parityEffect, q]
  rw [e, sum_indicator cs nd x hx
    (fun y => if parity (x[j]?.getD []) = false then entry c d ks x y else 0)]
  have pz : parity (x[j]?.getD []) = parity z := by rw [hz]; rfl
  rw [pz]
  cases p : parity z with
  | false =>
    simp only [ite_true]
    exact full_block_even c d ks x j z hk hz p
  | true =>
    have o := full_block_odd 1 0 ks x j z hk hz p
    simp only [Bool.true_eq_false, ite_false]
    rw [o]
    grind

/-- The exhibited reading reaches the bound of `every_effect` exactly. -/
theorem parity_attains (a b : Rat) (ks : List Nat) (j : Nat) (cs : List Config)
    (nd : cs.Nodup) (hk : ks[j]? = some 0) (has : ∀ xs ∈ cs, ∃ x, xs[j]? = some x) :
    errorSum a b ks (parityEffect j) cs = b * b * (trace 1 0 ks cs + trace 0 1 ks cs) := by
  unfold errorSum
  rw [parity_response a b ks j cs nd hk has, parity_response b a ks j cs nd hk has,
    trace_split a b ks cs]
  grind

/-! L'elenco completo delle configurazioni visibili. -/

/-- All binary words of length `n`. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

/-- All visible configurations: one word of width `ws[i]` for block `i`. -/
def configs : List Nat → List Config
  | [] => [[]]
  | w :: ws => (words w).flatMap (fun x => (configs ws).map (x :: ·))

theorem sum_words (n : Nat) (f : List Bool → Rat) : sum (words n) f = sumWords n f := by
  induction n generalizing f with
  | zero => simp [words, sum, sumWords]; grind
  | succ n ih => simp only [words, sum_append, sum_map, ih, sumWords]

theorem sum_configs (ws : List Nat) (f : Config → Rat) :
    sum (configs ws) f = sumHidden ws f := by
  induction ws generalizing f with
  | nil => simp [configs, sum, sumHidden]; grind
  | cons w ws ih =>
    simp only [configs, sum_flatMap, sum_map, ih, sumHidden]
    exact sum_words w _

theorem mem_words (n : Nat) (x : List Bool) (h : x ∈ words n) : x.length = n := by
  induction n generalizing x with
  | zero => simp [words] at h; simp [h]
  | succ n ih =>
    simp only [words, List.mem_append, List.mem_map] at h
    rcases h with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;> simp [ih y hy]

theorem mem_configs (ws : List Nat) (xs : Config) (h : xs ∈ configs ws) :
    xs.map List.length = ws := by
  induction ws generalizing xs with
  | nil => simp [configs] at h; simp [h]
  | cons w ws ih =>
    simp only [configs, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x, hx, ys, hys, rfl⟩ := h
    simp [mem_words w x hx, ih ys hys]

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simp only [words]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.mpr (ih.imp fun h e => h (List.cons.inj e).2)
    · exact List.pairwise_map.mpr (ih.imp fun h e => h (List.cons.inj e).2)
    · intro a ha b hb
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
      simp

theorem configs_nodup (ws : List Nat) : (configs ws).Nodup := by
  induction ws with
  | nil => simp [configs]
  | cons w ws ih =>
    simp only [configs]
    unfold List.Nodup
    rw [List.pairwise_flatMap]
    constructor
    · intro x _
      exact List.pairwise_map.mpr (ih.imp fun h e => h (List.cons.inj e).2)
    · apply (words_nodup w).imp
      intro x y ne a ha b hb
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
      intro e
      exact ne (List.cons.inj e).1

/-- Every block has at least one bit, hidden (`ks`) or visible (`ws`). -/
def physical : List Nat → List Nat → Prop
  | [], [] => True
  | k :: ks, w :: ws => (0 < k ∨ 0 < w) ∧ physical ks ws
  | _, _ => False

theorem physical_layout (ks ws : List Nat) (xs : Config) (h : physical ks ws)
    (len : xs.map List.length = ws) : validLayout ks xs := by
  induction ks generalizing ws xs with
  | nil =>
    cases ws with
    | nil => cases xs <;> simp_all [validLayout]
    | cons w ws => simp [physical] at h
  | cons k ks ih =>
    cases ws with
    | nil => simp [physical] at h
    | cons w ws =>
      cases xs with
      | nil => simp at len
      | cons x xs =>
        simp only [List.map_cons, List.cons.injEq] at len
        obtain ⟨l1, l2⟩ := len
        obtain ⟨p1, p2⟩ := h
        refine ⟨?_, ih ws xs p2 l2⟩
        rcases p1 with p | p
        · exact .inl p
        · refine .inr ?_
          intro e
          subst e
          simp at l1
          omega

theorem physical_length (ks ws : List Nat) (h : physical ks ws) : ks.length = ws.length := by
  induction ks generalizing ws with
  | nil => cases ws <;> simp_all [physical]
  | cons k ks ih =>
    cases ws with
    | nil => simp [physical] at h
    | cons w ws => simp [ih ws h.2]

theorem sumWords_flip (n : Nat) (f : List Bool → Rat) :
    sumWords n (fun x => f (flipHead x)) = sumWords n f := by
  cases n with
  | zero => rfl
  | succ n => simp only [sumWords, flipHead, Bool.not_false, Bool.not_true]; grind

theorem sumHidden_flip (ws : List Nat) (f : Config → Rat) :
    sumHidden ws (fun xs => f (xs.map flipHead)) = sumHidden ws f := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    simp only [sumHidden, List.map_cons]
    rw [sumWords_flip w (fun x => sumHidden ws (fun xs => f (x :: xs.map flipHead)))]
    apply sumWords_congr
    intro x _
    exact ih (fun xs => f (x :: xs))

/-- On all visible configurations the even and the odd mass coincide. -/
theorem trace_symmetric (ks ws : List Nat) (ne : ks ≠ []) (h : physical ks ws) :
    trace 0 1 ks (configs ws) = trace 1 0 ks (configs ws) := by
  unfold trace
  rw [sum_configs, sum_configs,
    ← sumHidden_flip ws (fun xs => entry 1 0 ks xs xs)]
  apply sumHidden_congr
  intro xs len
  exact (visible_flip_layout 1 0 ks xs ne (physical_layout ks ws xs h len)).symm

theorem configs_have (ks ws : List Nat) (j : Nat) (h : physical ks ws)
    (hk : ks[j]? = some 0) : ∀ xs ∈ configs ws, ∃ x, xs[j]? = some x := by
  intro xs hx
  have len := mem_configs ws xs hx
  have lt : j < ks.length := by
    apply Classical.byContradiction
    intro n
    rw [List.getElem?_eq_none (by omega)] at hk
    cases hk
  have l2 : xs.length = ws.length := by rw [← len]; simp
  have := physical_length ks ws h
  exact ⟨xs[j]'(by omega), List.getElem?_eq_getElem (by omega)⟩

/-- A fragment with a wholly visible block `j`, on all its configurations.
With `T = tr E`: the mass is `(a² + b²) T`, every effect has error sum at
least `2 b² T`, and the parity of block `j` is an effect that reaches it. -/
theorem whole_block (a b : Rat) (ks ws : List Nat) (j : Nat) (h : physical ks ws)
    (hk : ks[j]? = some 0) (ord : b * b ≤ a * a) :
    let cs := configs ws
    let T := trace 1 0 ks cs
    trace a b ks cs = (a * a + b * b) * T ∧
    (∀ M : Weight, Effect M cs → 2 * (b * b) * T ≤ errorSum a b ks M cs) ∧
    Effect (parityEffect j) cs ∧
    errorSum a b ks (parityEffect j) cs = 2 * (b * b) * T := by
  intro cs T
  have ne : ks ≠ [] := by
    intro e
    simp [e] at hk
  have s := trace_symmetric ks ws ne h
  refine ⟨?_, ?_, parity_effect j cs (configs_nodup ws), ?_⟩
  · have t := trace_split a b ks cs
    grind
  · intro M hM
    have e := every_effect a b ks M cs hM ord
    grind
  · have p := parity_attains a b ks j cs (configs_nodup ws) hk (configs_have ks ws j h hk)
    grind

/-- A fragment missing a bit of every block: every weight, effect or not,
has error sum equal to the whole mass. -/
theorem blind_fragment (a b : Rat) (ks : List Nat) (ne : ks ≠ []) (pos : ∀ k ∈ ks, 0 < k)
    (M : Weight) (cs : List Config) : errorSum a b ks M cs = trace a b ks cs := by
  have h := (blind_error a b ks ne pos M cs).1
  unfold errorSum
  grind

/-- The two cases are exhaustive: a block is wholly visible or every block
hides a bit. -/
theorem layout_dichotomy (ks : List Nat) :
    (∃ j : Nat, ks[j]? = some 0) ∨ (∀ k ∈ ks, 0 < k) := by
  induction ks with
  | nil => exact .inr (by simp)
  | cons k ks ih =>
    cases k with
    | zero => exact .inl ⟨0, by simp⟩
    | succ k =>
      rcases ih with ⟨j, hj⟩ | h
      · exact .inl ⟨j + 1, by simpa using hj⟩
      · refine .inr ?_
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · exact h i hi

/-- The optimal reading of every fragment is the one already exhibited.
For a physical layout the least error sum over all effects is `2 b² T` if a
block is wholly visible, reached by its parity, and the whole mass
`(a² + b²) T` otherwise, reached by every effect. -/
theorem optimal_reading (a b : Rat) (ks ws : List Nat) (ne : ks ≠ []) (h : physical ks ws)
    (ord : b * b ≤ a * a) :
    let cs := configs ws
    let T := trace 1 0 ks cs
    trace a b ks cs = (a * a + b * b) * T ∧
    ((∃ j : Nat, ks[j]? = some 0 ∧ Effect (parityEffect j) cs ∧
        errorSum a b ks (parityEffect j) cs = 2 * (b * b) * T ∧
        ∀ M : Weight, Effect M cs → 2 * (b * b) * T ≤ errorSum a b ks M cs) ∨
     ((∀ k ∈ ks, 0 < k) ∧ ∀ M : Weight, errorSum a b ks M cs = (a * a + b * b) * T)) := by
  intro cs T
  have s := trace_symmetric ks ws ne h
  have t : trace a b ks cs = (a * a + b * b) * T := by
    have := trace_split a b ks cs
    grind
  refine ⟨t, ?_⟩
  rcases layout_dichotomy ks with ⟨j, hj⟩ | pos
  · obtain ⟨_, low, eff, att⟩ := whole_block a b ks ws j h hj ord
    exact .inl ⟨j, hj, eff, att, low⟩
  · refine .inr ⟨pos, ?_⟩
    intro M
    rw [blind_fragment a b ks ne pos M cs, t]

/-! Effetti hermitiani su `ℚ(i)`. -/

/-- Real part of the Hermitian form `⟨z, G z⟩`. -/
def cquad (G : Config → Config → Gauss) (cs : List Config) (z : Config → Gauss) : Rat :=
  sum cs (fun x => sum cs (fun y => ((z x).conj * G x y * z y).re))

/-- `0 ≤ G ≤ 1` on Gauss vectors. -/
def ComplexEffect (G : Config → Config → Gauss) (cs : List Config) : Prop :=
  ∀ z : Config → Gauss, 0 ≤ cquad G cs z ∧
    cquad G cs z ≤ sum cs (fun x => Gauss.normSq (z x))

/-- The reduced matrices are real and symmetric, so only the real part of a
complex effect enters `Re Tr(G ρ)`, and that real part is an effect. -/
theorem complex_effect (G : Config → Config → Gauss) (cs : List Config)
    (h : ComplexEffect G cs) : Effect (fun x y => (G x y).re) cs := by
  intro w
  have q := h (fun x => ⟨w x, 0⟩)
  have e1 : cquad G cs (fun x => ⟨w x, 0⟩) = quad (fun x y => (G x y).re) cs w := by
    unfold cquad quad
    apply sum_congr
    intro x _
    apply sum_congr
    intro y _
    simp [Gauss.conj]
    grind
  have e2 : sum cs (fun x => Gauss.normSq (⟨w x, 0⟩ : Gauss)) = sum cs (fun x => w x * w x) := by
    apply sum_congr
    intro x _
    simp [Gauss.normSq]
    grind
  rw [e1, e2] at q
  exact q

/-! La massa è positiva, e la soglia dei blocchi come taglio. -/

theorem sumWords_ge (n : Nat) (f : List Bool → Rat) (h : ∀ w, 0 ≤ f w) :
    f (List.replicate n false) ≤ sumWords n f := by
  induction n generalizing f with
  | zero => exact Rat.le_refl
  | succ n ih =>
    simp only [sumWords, List.replicate_succ]
    have h1 := ih (fun w => f (false :: w)) fun w => h _
    have h2 : 0 ≤ sumWords n (fun w => f (true :: w)) := by
      have z := sumWords_le n (fun _ => 0) (fun w => f (true :: w)) fun w => h _
      have e := sumWords_mul n 0 (fun _ => (0 : Rat))
      simp only [Rat.zero_mul] at e
      rw [e] at z
      exact z
    grind

theorem sumHidden_ge (ks : List Nat) (f : List (List Bool) → Rat) (h : ∀ hs, 0 ≤ f hs) :
    f (ks.map (List.replicate · false)) ≤ sumHidden ks f := by
  induction ks generalizing f with
  | nil => exact Rat.le_refl
  | cons k ks ih =>
    simp only [sumHidden, List.map_cons]
    have h1 := ih (fun hs => f (List.replicate k false :: hs)) fun hs => h _
    have h2 := sumWords_ge k (fun w => sumHidden ks (fun hs => f (w :: hs))) (by
      intro w
      rw [← sumHidden_zero ks]
      exact sumHidden_le _ _ _ fun hs => h _)
    exact Rat.le_trans h1 h2

theorem parity_zeros (n : Nat) : parity (List.replicate n false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, parity, ih]

theorem glue_zeros (ks ws : List Nat) :
    ((glue (ws.map (List.replicate · false)) (ks.map (List.replicate · false))).map
      parity).all (fun x => !x) = true := by
  induction ks generalizing ws with
  | nil => simp [glue]
  | cons k ks ih =>
    cases ws with
    | nil =>
      have t := ih []
      simp only [List.map_nil] at t
      simp [glue, parity_zeros, t]
    | cons w ws =>
      have t := ih ws
      simp [glue, parity_zeros, t]

/-- The even mass on all configurations is at least one. -/
theorem mass_pos (ks ws : List Nat) : 1 ≤ trace 1 0 ks (configs ws) := by
  unfold trace
  rw [sum_configs]
  have diag : ∀ xs : Config, 0 ≤ entry 1 0 ks xs xs := by
    intro xs
    unfold entry
    rw [← sumHidden_zero ks]
    exact sumHidden_le _ _ _ fun hs => sq_nonneg _
  have h1 := sumHidden_ge ws (fun xs => entry 1 0 ks xs xs) diag
  have h2 := sumHidden_ge ks (fun hs =>
    amp 1 0 (glue (ws.map (List.replicate · false)) hs) *
      amp 1 0 (glue (ws.map (List.replicate · false)) hs)) fun hs => sq_nonneg _
  have one : amp 1 0 (glue (ws.map (List.replicate · false))
      (ks.map (List.replicate · false))) = 1 := by
    simp only [amp, coeff, glue_zeros ks ws, ite_true]
  rw [one] at h2
  have h3 : (1 : Rat) ≤ entry 1 0 ks (ws.map (List.replicate · false))
      (ws.map (List.replicate · false)) := by
    unfold entry
    grind
  exact Rat.le_trans h3 h1

/-- The threshold of a fragment with a wholly visible block, as a fraction
of the mass and without the branch weights: an error `ε ≤ 1/2` is reached
by some effect exactly when `b² ≤ ε (a² + b²)`. -/
theorem block_threshold (a b ε : Rat) (ks ws : List Nat) (j : Nat) (h : physical ks ws)
    (hk : ks[j]? = some 0) (ord : b * b ≤ a * a) :
    (∃ M : Weight, Effect M (configs ws) ∧
      errorSum a b ks M (configs ws) ≤ 2 * ε * trace a b ks (configs ws)) ↔
    b * b ≤ ε * (a * a + b * b) := by
  obtain ⟨tot, low, eff, att⟩ := whole_block a b ks ws j h hk ord
  have pos := mass_pos ks ws
  constructor
  · rintro ⟨M, hM, le⟩
    have l := low M hM
    rw [tot] at le
    apply Rat.not_lt.mp
    intro n
    have := Rat.mul_pos (show 0 < b * b - ε * (a * a + b * b) by grind)
      (show 0 < trace 1 0 ks (configs ws) by grind)
    grind
  · intro le
    refine ⟨parityEffect j, eff, ?_⟩
    rw [tot, att]
    have := Rat.mul_nonneg (show 0 ≤ ε * (a * a + b * b) - b * b by grind)
      (show 0 ≤ trace 1 0 ks (configs ws) by grind)
    grind

/-- The same threshold through the visibility `V = 2ab / (a² + b²)`: for
`ε ≤ 1/2` it reads `V² ≤ 4 ε (1 − ε)`, with no square root. -/
theorem block_cut (a b ε : Rat) (ks ws : List Nat) (j : Nat) (h : physical ks ws)
    (hk : ks[j]? = some 0) (ord : b * b ≤ a * a) (half : 2 * ε ≤ 1) :
    (∃ M : Weight, Effect M (configs ws) ∧
      errorSum a b ks M (configs ws) ≤ 2 * ε * trace a b ks (configs ws)) ↔
    (2 * a * b) * (2 * a * b) ≤
      4 * ε * (1 - ε) * ((a * a + b * b) * (a * a + b * b)) := by
  rw [block_threshold a b ε ks ws j h hk ord]
  have na := sq_nonneg a
  have nb := sq_nonneg b
  have n0 := Rat.mul_nonneg (show 0 ≤ 1 - 2 * ε by grind) (show 0 ≤ a * a + b * b by grind)
  constructor
  · intro le
    have := Rat.mul_nonneg
      (show 0 ≤ (a * a - b * b) - (1 - 2 * ε) * (a * a + b * b) by grind)
      (show 0 ≤ (a * a - b * b) + (1 - 2 * ε) * (a * a + b * b) by grind)
    grind
  · intro le
    have := le_of_sq (a := (1 - 2 * ε) * (a * a + b * b)) (b := a * a - b * b)
      (by grind) (by grind)
    grind

/-! Due stati qualunque: il limite di Helstrom senza radici. -/

/-- The Hermitian form with diagonal `p`, `q` and off-diagonal `f` on the
coefficients `(s, t)`: `p |s|² + q |t|² + 2 Re(conj s · t · f)`. -/
def form2 (p q : Rat) (f s t : Gauss) : Rat :=
  p * Gauss.normSq s + q * Gauss.normSq t + 2 * (s.conj * t * f).re

/-- A positive form has a positive determinant. -/
theorem psd2 (p q : Rat) (f : Gauss) (h : ∀ s t : Gauss, 0 ≤ form2 p q f s t) :
    0 ≤ p ∧ 0 ≤ q ∧ Gauss.normSq f ≤ p * q := by
  have h1 := h 1 0
  have h2 := h 0 1
  have h3 := h f ⟨-p, 0⟩
  have h4 := h ⟨-q, 0⟩ f.conj
  have h5 := h f ⟨-1, 0⟩
  simp [form2, Gauss.normSq, Gauss.conj] at h1 h2 h3 h4 h5 ⊢
  refine ⟨by grind, by grind, ?_⟩
  apply Rat.not_lt.mp
  intro n
  rcases Classical.em (0 < p) with hp | hp
  · have := Rat.mul_pos hp (show 0 < f.re * f.re + f.im * f.im - p * q by grind)
    grind
  · have hp := Rat.not_lt.mp hp
    rcases Classical.em (0 < q) with hq | hq
    · have := Rat.mul_pos hq (show 0 < f.re * f.re + f.im * f.im - p * q by grind)
      grind
    · have hq := Rat.not_lt.mp hq
      have p0 : p = 0 := by grind
      have q0 : q = 0 := by grind
      subst p0
      subst q0
      grind

/-- Two states `u`, `v` of squared norms `nu`, `nv` and overlap `g`, in any
dimension, and any effect `E`, of which only the compression is used:
`p = ⟨u, E u⟩`, `q = ⟨v, E v⟩`, `f = ⟨u, E v⟩`. The hypothesis is
`0 ≤ E ≤ 1` on the combinations `s u + t v`. The conclusion is the square of
the Helstrom bound: for unit vectors `(p − q)² ≤ 1 − |g|²`. -/
theorem two_state_bound (nu nv p q : Rat) (f g : Gauss)
    (h : ∀ s t : Gauss, 0 ≤ form2 p q f s t ∧ form2 p q f s t ≤ form2 nu nv g s t) :
    (p * nv - q * nu) * (p * nv - q * nu) ≤ nu * nv * (nu * nv - Gauss.normSq g) := by
  obtain ⟨p0, q0, hf⟩ := psd2 p q f fun s t => (h s t).1
  obtain ⟨p1, q1, hh⟩ := psd2 (nu - p) (nv - q) (g - f) (by
    intro s t
    have := (h s t).2
    simp [form2, Gauss.normSq, Gauss.conj] at this ⊢
    grind)
  simp only [Gauss.normSq, Gauss.re_sub, Gauss.im_sub] at hf hh ⊢
  have nn : 0 ≤ nu * nv := Rat.mul_nonneg (by grind) (by grind)
  have c1 := sq_nonneg (f.re * (g.im - f.im) - f.im * (g.re - f.re))
  have b0 : 0 ≤ (nu - p) * (nv - q) := Rat.mul_nonneg p1 q1
  have m1 := Rat.mul_nonneg (show 0 ≤ p * q - (f.re * f.re + f.im * f.im) by grind) b0
  have m2 := Rat.mul_nonneg (show 0 ≤ f.re * f.re + f.im * f.im by
      have := sq_nonneg f.re
      have := sq_nonneg f.im
      grind)
    (show 0 ≤ (nu - p) * (nv - q) -
      ((g.re - f.re) * (g.re - f.re) + (g.im - f.im) * (g.im - f.im)) by grind)
  have P0 : 0 ≤ p * (nu - p) := Rat.mul_nonneg p0 p1
  have Q0 : 0 ≤ q * (nv - q) := Rat.mul_nonneg q0 q1
  have xx : (f.re * (g.re - f.re) + f.im * (g.im - f.im)) *
      (f.re * (g.re - f.re) + f.im * (g.im - f.im)) ≤ p * (nu - p) * (q * (nv - q)) := by
    grind
  have sc := Rat.mul_nonneg (sq_nonneg (nu * nv))
    (show 0 ≤ p * (nu - p) * (q * (nv - q)) -
      (f.re * (g.re - f.re) + f.im * (g.im - f.im)) *
      (f.re * (g.re - f.re) + f.im * (g.im - f.im)) by grind)
  have c3 := sq_nonneg (nv * nv * (p * (nu - p)) - nu * nu * (q * (nv - q)))
  have R0 : 0 ≤ nv * nv * (p * (nu - p)) + nu * nu * (q * (nv - q)) :=
    Rat.add_nonneg (Rat.mul_nonneg (sq_nonneg nv) P0) (Rat.mul_nonneg (sq_nonneg nu) Q0)
  have y := le_of_sq (a := 2 * (nu * nv * (f.re * (g.re - f.re) + f.im * (g.im - f.im))))
    R0 (by grind)
  have m3 := Rat.mul_nonneg nn (show 0 ≤ p * q - (f.re * f.re + f.im * f.im) by grind)
  have m4 := Rat.mul_nonneg nn (show 0 ≤ (nu - p) * (nv - q) -
      ((g.re - f.re) * (g.re - f.re) + (g.im - f.im) * (g.im - f.im)) by grind)
  grind

/-! Un qubit: la soglia è un taglio. -/

open Universe.EffectsGeneral (Herm Valid)

/-- `Tr(ρ E) − Tr(ρ' E)` for the qubit states with Bloch vectors `(x, y, z)`
and `(x', y', z')`. The sum of the two errors is `1 − gain`. -/
def gain (x y z x' y' z' : Rat) (E : Herm) : Rat :=
  EffectsGeneral.response x y z E - EffectsGeneral.response x' y' z' E

private theorem ball (E : Herm) (hE : Valid E) :
    (E.p - E.q) * (E.p - E.q) + 4 * (E.re * E.re + E.im * E.im) ≤ 1 := by
  obtain ⟨p0, p1, q0, q1, d0, d1⟩ := hE
  rcases (Rat.le_total : E.p + E.q ≤ 1 ∨ 1 ≤ E.p + E.q) with h | h
  · have := Rat.mul_nonneg (show 0 ≤ 1 - (E.p + E.q) by grind)
      (show 0 ≤ 1 + (E.p + E.q) by grind)
    grind
  · have := Rat.mul_nonneg (show 0 ≤ (E.p + E.q) - 1 by grind)
      (show 0 ≤ 3 - (E.p + E.q) by grind)
    grind

/-- Every effect: twice the gain is at most the distance of the Bloch
vectors, squared. -/
theorem qubit_upper (x y z x' y' z' : Rat) (E : Herm) (hE : Valid E) :
    4 * (gain x y z x' y' z' E * gain x y z x' y' z' E) ≤
      (x - x') * (x - x') + (y - y') * (y - y') + (z - z') * (z - z') := by
  have b := ball E hE
  have l1 := sq_nonneg ((z - z') * (2 * E.re) - (x - x') * (E.p - E.q))
  have l2 := sq_nonneg ((z - z') * (2 * E.im) + (y - y') * (E.p - E.q))
  have l3 := sq_nonneg ((x - x') * (2 * E.im) + (y - y') * (2 * E.re))
  have d : 0 ≤ (x - x') * (x - x') + (y - y') * (y - y') + (z - z') * (z - z') := by
    have := sq_nonneg (x - x')
    have := sq_nonneg (y - y')
    have := sq_nonneg (z - z')
    grind
  have m := Rat.mul_nonneg d (show 0 ≤ 1 -
    ((E.p - E.q) * (E.p - E.q) + 4 * (E.re * E.re + E.im * E.im)) by grind)
  have e : 2 * gain x y z x' y' z' E =
      (z - z') * (E.p - E.q) + (x - x') * (2 * E.re) - (y - y') * (2 * E.im) := by
    simp only [gain, EffectsGeneral.response]
    grind
  have s : 4 * (gain x y z x' y' z' E * gain x y z x' y' z' E) =
      (2 * gain x y z x' y' z' E) * (2 * gain x y z x' y' z' E) := by grind
  rw [s, e]
  grind

/-- The cut. A rational gain `t ≥ 0` is reached by some effect exactly when
`4 t² ≤ |r − r'|²`. The threshold `|r − r'| / 2` never appears. -/
theorem qubit_cut (x y z x' y' z' t : Rat) (ht : 0 ≤ t) :
    (∃ E : Herm, Valid E ∧ t ≤ gain x y z x' y' z' E) ↔
      4 * (t * t) ≤ (x - x') * (x - x') + (y - y') * (y - y') + (z - z') * (z - z') := by
  constructor
  · rintro ⟨E, hE, le⟩
    have u := qubit_upper x y z x' y' z' E hE
    have := Rat.mul_nonneg (show 0 ≤ gain x y z x' y' z' E - t by grind)
      (show 0 ≤ gain x y z x' y' z' E + t by grind)
    grind
  · intro le
    have sx := sq_nonneg (x - x')
    have sy := sq_nonneg (y - y')
    have sz := sq_nonneg (z - z')
    rcases Classical.em
      (0 < (x - x') * (x - x') + (y - y') * (y - y') + (z - z') * (z - z')) with pos | zero
    · let l := t / ((x - x') * (x - x') + (y - y') * (y - y') + (z - z') * (z - z'))
      have hl : l * ((x - x') * (x - x') + (y - y') * (y - y') + (z - z') * (z - z')) = t :=
        Rat.div_mul_cancel (Rat.ne_of_gt pos)
      have tt : t * t = l * l *
          (((x - x') * (x - x') + (y - y') * (y - y') + (z - z') * (z - z')) *
           ((x - x') * (x - x') + (y - y') * (y - y') + (z - z') * (z - z'))) := by
        rw [← hl]
        grind
      have k : 4 * (l * l) *
          ((x - x') * (x - x') + (y - y') * (y - y') + (z - z') * (z - z')) ≤ 1 := by
        apply Rat.not_lt.mp
        intro n
        have := Rat.mul_pos pos (show 0 < 4 * (l * l) *
          ((x - x') * (x - x') + (y - y') * (y - y') + (z - z') * (z - z')) - 1 by grind)
        grind
      have ll := sq_nonneg l
      have w := Rat.mul_nonneg ll
        (show 0 ≤ (x - x') * (x - x') + (y - y') * (y - y') by grind)
      have a1 := le_of_sq (a := l * (z - z')) (b := 1 / 2) (by grind) (by grind)
      have a2 := le_of_sq (a := -(l * (z - z'))) (b := 1 / 2) (by grind) (by grind)
      refine ⟨⟨1 / 2 + l * (z - z'), 1 / 2 - l * (z - z'), l * (x - x'), -(l * (y - y'))⟩,
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · show 0 ≤ 1 / 2 + l * (z - z')
        grind
      · show 1 / 2 + l * (z - z') ≤ 1
        grind
      · show 0 ≤ 1 / 2 - l * (z - z')
        grind
      · show 1 / 2 - l * (z - z') ≤ 1
        grind
      · show l * (x - x') * (l * (x - x')) + -(l * (y - y')) * -(l * (y - y')) ≤
          (1 / 2 + l * (z - z')) * (1 / 2 - l * (z - z'))
        grind
      · show l * (x - x') * (l * (x - x')) + -(l * (y - y')) * -(l * (y - y')) ≤
          (1 - (1 / 2 + l * (z - z'))) * (1 - (1 / 2 - l * (z - z')))
        grind
      · simp only [gain, EffectsGeneral.response]
        grind
    · have zero := Rat.not_lt.mp zero
      refine ⟨⟨0, 0, 0, 0⟩, by unfold Valid; decide +kernel, ?_⟩
      have t0 : t ≤ 0 := by
        apply Rat.not_lt.mp
        intro n
        have := Rat.mul_pos n n
        grind
      simp only [gain, EffectsGeneral.response]
      grind

/-- The cut has a greatest element exactly when the squared distance is a
rational square. Otherwise every effect can be improved. -/
theorem maximum_iff (x y z x' y' z' : Rat) :
    (∃ E : Herm, Valid E ∧ 4 * (gain x y z x' y' z' E * gain x y z x' y' z' E) =
      (x - x') * (x - x') + (y - y') * (y - y') + (z - z') * (z - z')) ↔
    ∃ s : Rat, s * s =
      (x - x') * (x - x') + (y - y') * (y - y') + (z - z') * (z - z') := by
  constructor
  · rintro ⟨E, _, e⟩
    exact ⟨2 * gain x y z x' y' z' E, by grind⟩
  · rintro ⟨s, hs⟩
    have abs : ∃ r : Rat, 0 ≤ r ∧ r * r = s * s := by
      rcases (Rat.le_total : 0 ≤ s ∨ s ≤ 0) with h | h
      · exact ⟨s, h, rfl⟩
      · exact ⟨-s, by grind, by grind⟩
    obtain ⟨r, r0, rr⟩ := abs
    obtain ⟨E, hE, le⟩ := (qubit_cut x y z x' y' z' (r / 2) (by grind)).mpr (by grind)
    have u := qubit_upper x y z x' y' z' E hE
    have g := le_of_sq (a := 2 * gain x y z x' y' z' E) (b := r) r0 (by grind)
    exact ⟨E, hE, by
      have : 2 * gain x y z x' y' z' E = r := by grind
      grind⟩

/-- Pure states: unit Bloch vectors, squared overlap `V² = (1 + r · r') / 2`.
An error `ε ≤ 1/2` is reached by some effect exactly when `V² ≤ 4 ε (1 − ε)`.
With real numbers this is `ε ≥ (1 − √(1 − V²)) / 2`. -/
theorem threshold_cut (x y z x' y' z' ε : Rat)
    (unit : x * x + y * y + z * z = 1) (unit' : x' * x' + y' * y' + z' * z' = 1)
    (half : 2 * ε ≤ 1) :
    (∃ E : Herm, Valid E ∧ 1 - gain x y z x' y' z' E ≤ 2 * ε) ↔
      (1 + (x * x' + y * y' + z * z')) / 2 ≤ 4 * ε * (1 - ε) := by
  have c := qubit_cut x y z x' y' z' (1 - 2 * ε) (by grind)
  constructor
  · rintro ⟨E, hE, le⟩
    have := c.mp ⟨E, hE, by grind⟩
    grind
  · intro le
    obtain ⟨E, hE, ge⟩ := c.mpr (by grind)
    exact ⟨E, hE, by grind⟩

/-! Punti di regressione. -/

/-- Blocks `(2, 2, 1)` with `(a, b) = (4/5, 3/5)`: the fragment made of the
last block alone has mass 4 and least error sum `2 · 9/25 · 4 = 72/25`,
that is error `9/25`. -/
theorem single_block_point :
    physical [2, 2, 0] [0, 0, 1] ∧
    trace (4/5) (3/5) [2, 2, 0] (configs [0, 0, 1]) = 4 ∧
    errorSum (4/5) (3/5) [2, 2, 0] (parityEffect 2) (configs [0, 0, 1]) = 72/25 ∧
    ∀ M : Weight, Effect M (configs [0, 0, 1]) →
      72/25 ≤ errorSum (4/5) (3/5) [2, 2, 0] M (configs [0, 0, 1]) := by
  have ph : physical [2, 2, 0] [0, 0, 1] := by simp [physical]
  have T : trace 1 0 [2, 2, 0] (configs [0, 0, 1]) = 4 := by decide +kernel
  obtain ⟨tot, low, _, att⟩ := whole_block (4/5) (3/5) [2, 2, 0] [0, 0, 1] 2 ph rfl
    (by decide +kernel)
  rw [T] at tot low att
  refine ⟨ph, by rw [tot]; decide +kernel, by rw [att]; decide +kernel, ?_⟩
  intro M hM
  have := low M hM
  grind

/-- One bit from each pair of the same blocks: blind, whatever the weight. -/
theorem blind_point (M : Weight) :
    trace (4/5) (3/5) [1, 1, 1] (configs [1, 1, 0]) = 4 ∧
    errorSum (4/5) (3/5) [1, 1, 1] M (configs [1, 1, 0]) = 4 := by
  have t : trace (4/5) (3/5) [1, 1, 1] (configs [1, 1, 0]) = 4 := by decide +kernel
  refine ⟨t, ?_⟩
  rw [blind_fragment (4/5) (3/5) [1, 1, 1] (by simp) (by decide) M, t]

/-- `|0⟩` against `|+⟩`: `V² = 1/2` and the threshold
`(1 − √(1/2)) / 2 ≈ 0.1464` is irrational. Error `3/20` is reached, error
`7/50` is not, and no effect reaches the threshold. -/
theorem irrational_point :
    (∃ E : Herm, Valid E ∧ 1 - gain 0 0 1 1 0 0 E ≤ 2 * (3/20)) ∧
    (¬ ∃ E : Herm, Valid E ∧ 1 - gain 0 0 1 1 0 0 E ≤ 2 * (7/50)) ∧
    ¬ ∃ E : Herm, Valid E ∧ 4 * (gain 0 0 1 1 0 0 E * gain 0 0 1 1 0 0 E) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (threshold_cut 0 0 1 1 0 0 (3/20) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).mpr (by decide +kernel)
  · intro h
    have := (threshold_cut 0 0 1 1 0 0 (7/50) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).mp h
    exact absurd this (by decide +kernel)
  · rintro ⟨E, hE, e⟩
    have m := (maximum_iff 0 0 1 1 0 0).mp ⟨E, hE, by rw [e]; decide +kernel⟩
    obtain ⟨s, hs⟩ := m
    exact VisibilityCut.irrational s (by rw [hs]; decide +kernel)

end Universe.BlockEffects
