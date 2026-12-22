/-
Un contributo di ogni lettore che non dipende dall'ordine.

Una coalizione è una maschera `List Bool`; un gioco `v` le assegna un
razionale. `value` è la media sugli ordini d'arrivo dell'incremento
marginale, raggruppata secondo chi arriva per ultimo: è il valore di
Shapley. `efficiency`, `symmetry`, `null` e `nonneg` ne sono le proprietà.
`dividend` è l'inversione di Möbius di `v` (`mobius`) e `shapley_share`
dice che il valore divide ogni dividendo in parti uguali fra i membri.
Per i lettori il gioco è `info`: l'informazione sul ramo delle letture
congiunte. `info_drop` è la monotonia, da cui `reader_nonneg`.
Il valore da solo non separa copie e parità (`copies_parity`): lo fa il
segno del dividendo della coppia. `two` e `three` scrivono la media sui
due e sui sei ordini; per più lettori la media esplicita sulle
permutazioni non è formalizzata.
-/
import Universe.RecordSeparation
import Universe.TripleReaders

namespace Universe.ShapleyReaders

open Universe.JointReaders Universe.ReaderIndependence
open Universe.FiniteIdentifiability (sum_add sum_const)
open Universe.ObserverInformation (information energy residual)

/-! Somme finite: scambio ed estrazione di un termine. -/

theorem sum_zero {α : Type} (s : List α) : sum s (fun _ => (0 : Rat)) = 0 := by
  rw [sum_const, Rat.mul_zero]

theorem sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Rat) :
    sum xs (fun x => sum ys (f x)) = sum ys (fun y => sum xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (sum_zero ys).symm
  | cons x xs ih =>
    simp only [sum_cons]
    rw [ih, sum_add]

theorem range_pick (n a : Nat) (ha : a < n) (f : Nat → Rat) :
    sum (List.range n) (fun k => if k = a then f k else 0) = f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, sum_append, sum_cons]
    by_cases h : a = n
    · subst h
      rw [sum_congr (List.range a) _ (fun _ => 0) fun k hk => by
        have := List.mem_range.mp hk
        simp; omega, sum_zero]
      simp [sum] <;> grind
    · rw [ih (by omega)]
      have : n ≠ a := fun e => h e.symm
      simp [sum, this] <;> grind

/-! Coalizioni. -/

def has (S : List Bool) (i : Nat) : Bool := S.getD i false

def drop (S : List Bool) (i : Nat) : List Bool := S.set i false

def join (S : List Bool) (i : Nat) : List Bool := S.set i true

def blank (n : Nat) : List Bool := List.replicate n false

def card (S : List Bool) : Rat :=
  sum (List.range S.length) fun k => if has S k then 1 else 0

theorem has_lt {S : List Bool} {i : Nat} (h : has S i = true) : i < S.length := by
  unfold has at h
  apply Classical.byContradiction
  intro k
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
  simp at h

theorem has_drop (S : List Bool) (j k : Nat) :
    has (drop S j) k = (has S k && k != j) := by
  unfold has drop
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : j = k
  · subst e
    by_cases l : j < S.length <;> simp [l]
  · have : k ≠ j := fun h => e h.symm
    simp [e, this]

theorem has_join (S : List Bool) (j k : Nat) (hj : j < S.length) :
    has (join S j) k = (has S k || k == j) := by
  unfold has join
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : j = k
  · subst e
    simp [hj]
  · have : k ≠ j := fun h => e h.symm
    simp [e, this]

theorem drop_length (S : List Bool) (j : Nat) : (drop S j).length = S.length :=
  List.length_set ..

theorem card_nonneg (S : List Bool) : 0 ≤ card S :=
  sum_nonneg _ _ fun k _ => by split <;> decide +kernel

theorem card_drop (S : List Bool) (j : Nat) (h : has S j = true) :
    card (drop S j) = card S - 1 := by
  have e := range_pick S.length j (has_lt h) (fun _ => 1)
  unfold card drop
  rw [List.length_set]
  change sum _ (fun k => if has (drop S j) k then 1 else 0) = _
  rw [sum_congr _ _ (fun k => (if has S k then 1 else 0) + -1 * (if k = j then 1 else 0))
    fun k _ => by
      rw [has_drop]
      by_cases a : k = j
      · subst a; simp [h] <;> grind
      · simp [a] <;> grind,
    sum_add, sum_mul, e]
  grind

theorem card_pos (S : List Bool) (i : Nat) (h : has S i = true) : 1 ≤ card S := by
  have a := card_drop S i h
  have b := card_nonneg (drop S i)
  grind

theorem blank_of (S : List Bool) (h : ∀ k, has S k = false) : S = blank S.length := by
  induction S with
  | nil => rfl
  | cons b S ih =>
    have h0 := h 0
    have e := ih fun k => h (k+1)
    simp only [has, List.getD_cons_zero] at h0
    subst h0
    simp only [blank, List.length_cons, List.replicate_succ]
    exact congrArg _ e

/-! Il valore: media sugli ordini, raggruppata per ultimo arrivato. -/

/-- With probability 1/|S| reader `i` arrives last and adds `v S - v (S∖i)`;
otherwise another reader `j` arrives last and `i` keeps its value in `S∖j`.
The first argument after `i` is fuel: at least the number of readers in `S`. -/
def value (v : List Bool → Rat) (i : Nat) : Nat → List Bool → Rat
  | 0, _ => 0
  | n+1, S =>
    if has S i then
      (v S - v (drop S i) + sum (List.range S.length) fun j =>
        if has S j && j != i then value v i n (drop S j) else 0) / card S
    else 0

/-- The Shapley value of reader `i` in coalition `S`. -/
def shapley (v : List Bool → Rat) (S : List Bool) (i : Nat) : Rat :=
  value v i S.length S

theorem value_out (v : List Bool → Rat) (i n : Nat) (S : List Bool)
    (h : has S i = false) : value v i n S = 0 := by
  cases n <;> simp [value, h]

theorem value_step (v : List Bool → Rat) (i n : Nat) (S : List Bool)
    (h : has S i = true) :
    card S * value v i (n+1) S =
      v S - v (drop S i) + sum (List.range S.length) fun j =>
        if has S j && j != i then value v i n (drop S j) else 0 := by
  have c := card_pos S i h
  have inv := Rat.mul_inv_cancel (card S) (by grind)
  simp only [value, h, ite_true, Rat.div_def]
  grind

/-- The values of the readers add up to what the coalition reads. -/
theorem efficiency_fuel (v : List Bool → Rat) (n : Nat) (S : List Bool)
    (hn : card S ≤ n) :
    sum (List.range S.length) (fun i => value v i n S) = v S - v (blank S.length) := by
  induction n generalizing S with
  | zero =>
    have all (k : Nat) : has S k = false := by
      apply Classical.byContradiction
      intro h
      have := card_pos S k (by simpa using h)
      have z : ((0 : Nat) : Rat) = 0 := rfl
      grind
    rw [← blank_of S all, sum_congr _ (fun i => value v i 0 S) (fun _ => 0) fun i _ => rfl,
      sum_zero]
    grind
  | succ n ih =>
    by_cases all : ∀ k, has S k = false
    · rw [← blank_of S all, sum_congr _ _ (fun _ => 0) fun i _ => value_out v i _ S (all i),
        sum_zero]
      grind
    · have ⟨i0, h0⟩ : ∃ k, has S k = true := by
        apply Classical.byContradiction
        intro h
        exact all fun k => by
          cases e : has S k
          · rfl
          · exact False.elim (h ⟨k, e⟩)
      have c := card_pos S i0 h0
      have inv := Rat.mul_inv_cancel (card S) (by grind)
      let R := List.range S.length
      let A : Nat → Rat := fun i => if has S i then v S - v (drop S i) else 0
      let B : Nat → Rat := fun i => sum R fun j =>
        if has S i && (has S j && j != i) then value v i n (drop S j) else 0
      have step : card S * sum R (fun i => value v i (n+1) S) = sum R (fun i => A i + B i) := by
        rw [← sum_mul]
        apply sum_congr
        intro i _
        cases h : has S i
        · rw [value_out v i _ S h]
          simp [A, B, h, sum_zero] <;> grind
        · rw [value_step v i n S h]
          simp [A, B, h, R]
      have inner (j : Nat) : sum R (fun i =>
          if has S i && (has S j && j != i) then value v i n (drop S j) else 0) =
          if has S j then v (drop S j) - v (blank S.length) else 0 := by
        cases h : has S j
        · simp only [Bool.false_and, Bool.and_false]
          exact sum_zero R
        · have hc : card (drop S j) ≤ n := by
            have := card_drop S j h
            have z : ((n+1 : Nat) : Rat) = (n : Rat) + 1 := by simp
            grind
          have k := ih (drop S j) hc
          rw [drop_length] at k
          simp only [eq_self, ite_true]
          rw [← k]
          apply sum_congr
          intro i _
          have hd := has_drop S j i
          cases hi : has S i
          · rw [value_out v i n _ (by rw [hd, hi]; rfl)]
            simp
          · by_cases ji : j = i
            · subst ji
              rw [value_out v j n _ (by rw [hd]; simp)]
              simp
            · simp [ji]
      have total : sum R (fun i => A i + B i) = card S * (v S - v (blank S.length)) := by
        rw [sum_add]
        change sum R A + sum R (fun i => sum R fun j =>
          if has S i && (has S j && j != i) then value v i n (drop S j) else 0) = _
        rw [sum_swap, sum_congr R _ _ fun j _ => inner j, ← sum_add]
        unfold card
        rw [Rat.mul_comm, ← sum_mul]
        apply sum_congr
        intro i _
        cases h : has S i <;> simp [A, h] <;> grind
      rw [total] at step
      change card S * sum (List.range S.length) (fun i => value v i (n+1) S) = _ at step
      grind

theorem card_le_length (S : List Bool) : card S ≤ S.length := by
  have h := sum_le (List.range S.length) (fun k => if has S k then (1 : Rat) else 0)
    (fun _ => 1) fun k _ => by split <;> decide +kernel
  rw [sum_const, List.length_range, Rat.mul_one] at h
  exact h

/-- Efficiency: the Shapley values add up to the value of the coalition. -/
theorem efficiency (v : List Bool → Rat) (S : List Bool) :
    sum (List.range S.length) (shapley v S) = v S - v (blank S.length) :=
  efficiency_fuel v S.length S (card_le_length S)

/-- If readers never lower the value, every Shapley value is nonnegative. -/
theorem nonneg (v : List Bool → Rat) (i n m : Nat)
    (mono : ∀ T j, T.length = m → has T j = true → v (drop T j) ≤ v T)
    (S : List Bool) (hS : S.length = m) : 0 ≤ value v i n S := by
  induction n generalizing S with
  | zero => exact Rat.le_refl
  | succ n ih =>
    cases h : has S i
    · rw [value_out v i _ S h]; exact Rat.le_refl
    · have c := card_pos S i h
      have e := value_step v i n S h
      have m1 := mono S i hS h
      have s := sum_nonneg (List.range S.length) (fun j =>
        if has S j && j != i then value v i n (drop S j) else 0) fun j _ => by
          split
          · exact ih (drop S j) (by rw [drop_length, hS])
          · exact Rat.le_refl
      have p : 0 ≤ card S * value v i (n+1) S := by grind
      apply Classical.byContradiction
      intro neg
      have := Rat.mul_nonneg (show 0 ≤ card S by grind) (show 0 ≤ -value v i (n+1) S by grind)
      have := Rat.mul_nonneg (show 0 ≤ card S - 1 by grind)
        (show 0 ≤ -value v i (n+1) S by grind)
      grind

/-- A reader that never changes the value has Shapley value zero. -/
theorem null (v : List Bool → Rat) (i n : Nat)
    (h : ∀ T, has T i = true → v (drop T i) = v T) (S : List Bool) :
    value v i n S = 0 := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    cases k : has S i
    · exact value_out v i _ S k
    · have c := card_pos S i k
      have e := value_step v i n S k
      rw [h S k, sum_congr _ _ (fun _ => 0) fun j _ => by
        split
        · exact ih (drop S j)
        · rfl, sum_zero] at e
      have z : card S * value v i (n+1) S = 0 := by grind
      rcases Rat.mul_eq_zero.mp z with z | z
      · grind
      · exact z

/-! Simmetria: due lettori intercambiabili hanno lo stesso valore. -/

theorem mask_ext (S T : List Bool) (hl : S.length = T.length)
    (h : ∀ k, has S k = has T k) : S = T := by
  induction S generalizing T with
  | nil =>
    cases T with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons a S ih =>
    cases T with
    | nil => simp at hl
    | cons b T =>
      have h0 := h 0
      simp only [has, List.getD_cons_zero] at h0
      rw [h0, ih T (by simpa using hl) fun k => h (k+1)]

theorem join_length (S : List Bool) (j : Nat) : (join S j).length = S.length :=
  List.length_set ..

private theorem cancel (c x y : Rat) (hc : 1 ≤ c) (h : c * x = c * y) : x = y := by
  have z : c * (x - y) = 0 := by grind
  rcases Rat.mul_eq_zero.mp z with z | z <;> grind

/-- Readers `i` and `j` are interchangeable: joining either one to a
coalition that contains neither gives the same value. -/
def Interchangeable (v : List Bool → Rat) (i j : Nat) : Prop :=
  ∀ T, has T i = false → has T j = false → v (join T i) = v (join T j)

private theorem symmetry_apart (v : List Bool → Rat) (i j : Nat) (ne : i ≠ j)
    (sym : Interchangeable v i j) (n : Nat) (T : List Bool)
    (li : i < T.length) (lj : j < T.length)
    (hi : has T i = false) (hj : has T j = false) :
    value v i n (join T i) = value v j n (join T j) := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    have ki : has (join T i) i = true := by rw [has_join _ _ _ li]; simp
    have kj : has (join T j) j = true := by rw [has_join _ _ _ lj]; simp
    have di : drop (join T i) i = T := mask_ext _ _ (by rw [drop_length, join_length])
      fun k => by
        rw [has_drop, has_join _ _ _ li]
        grind
    have dj : drop (join T j) j = T := mask_ext _ _ (by rw [drop_length, join_length])
      fun k => by
        rw [has_drop, has_join _ _ _ lj]
        grind
    have ci := card_drop _ i ki
    have cj := card_drop _ j kj
    rw [di] at ci
    rw [dj] at cj
    have ei := value_step v i n _ ki
    have ej := value_step v j n _ kj
    rw [di, join_length] at ei
    rw [dj, join_length] at ej
    have c := card_nonneg T
    have sums : sum (List.range T.length) (fun k =>
        if has (join T i) k && k != i then value v i n (drop (join T i) k) else 0) =
        sum (List.range T.length) (fun k =>
        if has (join T j) k && k != j then value v j n (drop (join T j) k) else 0) := by
      apply sum_congr
      intro k _
      rw [has_join _ _ _ li, has_join _ _ _ lj]
      by_cases e1 : k = i
      · subst e1; simp [hi, ne]
      · by_cases e2 : k = j
        · subst e2; simp [hj]
        · cases hk : has T k
          · simp [e1, e2]
          · have a : drop (join T i) k = join (drop T k) i :=
              mask_ext _ _ (by simp [drop_length, join_length]) fun l => by
                rw [has_drop, has_join _ _ _ li,
                  has_join _ _ _ (by rw [drop_length]; exact li), has_drop]
                grind
            have b : drop (join T j) k = join (drop T k) j :=
              mask_ext _ _ (by simp [drop_length, join_length]) fun l => by
                rw [has_drop, has_join _ _ _ lj,
                  has_join _ _ _ (by rw [drop_length]; exact lj), has_drop]
                grind
            have r := ih (drop T k) (by rw [drop_length]; exact li)
              (by rw [drop_length]; exact lj) (by rw [has_drop, hi]; rfl)
              (by rw [has_drop, hj]; rfl)
            simp [e1, e2, a, b, r]
    rw [sums, sym T hi hj] at ei
    exact cancel (card T + 1) _ _ (by grind) (by grind)

/-- Symmetry: interchangeable readers have the same Shapley value. -/
theorem symmetry_fuel (v : List Bool → Rat) (i j : Nat) (ne : i ≠ j)
    (sym : Interchangeable v i j) (n : Nat) (S : List Bool)
    (hi : has S i = true) (hj : has S j = true) :
    value v i n S = value v j n S := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    have li := has_lt hi
    have lj := has_lt hj
    let T := drop (drop S i) j
    have lT : T.length = S.length := by simp [T, drop_length]
    have ti : has T i = false := by simp [T, has_drop]
    have tj : has T j = false := by simp [T, has_drop]
    have di : drop S i = join T j := mask_ext _ _ (by simp [drop_length, join_length, T])
      fun k => by
        rw [has_join _ _ _ (by rw [lT]; exact lj)]
        simp only [T, has_drop]
        grind
    have dj : drop S j = join T i := mask_ext _ _ (by simp [drop_length, join_length, T])
      fun k => by
        rw [has_join _ _ _ (by rw [lT]; exact li)]
        simp only [T, has_drop]
        grind
    have ei := value_step v i n S hi
    have ej := value_step v j n S hj
    let R := List.range S.length
    let rest : (Nat → Rat) → Nat → Rat := fun w k =>
      if has S k && k != i && k != j then w k else 0
    have si : sum R (fun k => if has S k && k != i then value v i n (drop S k) else 0) =
        value v i n (drop S j) + sum R (rest fun k => value v i n (drop S k)) := by
      rw [← range_pick S.length j lj (fun _ => value v i n (drop S j)), ← sum_add]
      apply sum_congr
      intro k _
      simp only [rest]
      grind
    have sj : sum R (fun k => if has S k && k != j then value v j n (drop S k) else 0) =
        value v j n (drop S i) + sum R (rest fun k => value v j n (drop S k)) := by
      rw [← range_pick S.length i li (fun _ => value v j n (drop S i)), ← sum_add]
      apply sum_congr
      intro k _
      simp only [rest]
      grind
    have rests : sum R (rest fun k => value v i n (drop S k)) =
        sum R (rest fun k => value v j n (drop S k)) := by
      apply sum_congr
      intro k _
      by_cases e1 : k = i
      · simp [rest, e1]
      · by_cases e2 : k = j
        · simp [rest, e2]
        · cases hk : has S k
          · simp [rest, hk]
          · have r := ih (drop S k) (by rw [has_drop]; grind) (by rw [has_drop]; grind)
            simp [rest, hk, e1, e2, r]
    have apart := symmetry_apart v i j ne sym n T (by rw [lT]; exact li)
      (by rw [lT]; exact lj) ti tj
    rw [← dj, ← di] at apart
    have vs := sym T ti tj
    rw [← dj, ← di] at vs
    change card S * _ = _ - _ + sum R _ at ei
    change card S * _ = _ - _ + sum R _ at ej
    rw [si, apart, rests] at ei
    rw [sj] at ej
    exact cancel (card S) _ _ (card_pos S i hi) (by grind)

theorem symmetry (v : List Bool → Rat) (i j : Nat) (sym : Interchangeable v i j)
    (S : List Bool) (hi : has S i = true) (hj : has S j = true) :
    shapley v S i = shapley v S j := by
  by_cases ne : i = j
  · rw [ne]
  · exact symmetry_fuel v i j ne sym S.length S hi hj

/-! Dividendi: inversione di Möbius sul reticolo delle coalizioni. -/

/-- Harsanyi dividend `d(S) = Σ_{T ⊆ S} (−1)^(|S|−|T|) v(T)`,
one coordinate at a time. -/
def dividend (v : List Bool → Rat) : List Bool → Rat
  | [] => v []
  | false :: S => dividend (fun T => v (false :: T)) S
  | true :: S => dividend (fun T => v (true :: T)) S - dividend (fun T => v (false :: T)) S

/-- Sum of `f` over the subcoalitions of `S`. -/
def below (f : List Bool → Rat) : List Bool → Rat
  | [] => f []
  | false :: S => below (fun T => f (false :: T)) S
  | true :: S => below (fun T => f (true :: T)) S + below (fun T => f (false :: T)) S

theorem below_sub (f g : List Bool → Rat) (S : List Bool) :
    below (fun T => f T - g T) S = below f S - below g S := by
  induction S generalizing f g with
  | nil => rfl
  | cons b S ih => cases b <;> simp only [below, ih] <;> grind

/-- Möbius inversion: the value of a coalition is the sum of the
dividends of its subcoalitions. -/
theorem mobius (v : List Bool → Rat) (S : List Bool) : below (dividend v) S = v S := by
  induction S generalizing v with
  | nil => rfl
  | cons b S ih =>
    cases b
    · exact ih fun T => v (false :: T)
    · have e : below (fun T => dividend v (true :: T)) S =
          below (dividend fun T => v (true :: T)) S -
          below (dividend fun T => v (false :: T)) S := below_sub _ _ S
      have f : below (fun T => dividend v (false :: T)) S =
          below (dividend fun T => v (false :: T)) S := rfl
      simp only [below, e, f, ih]
      grind

/-- Each dividend is shared equally among the members of its coalition. -/
def share (v : List Bool → Rat) (S : List Bool) (i : Nat) : Rat :=
  below (fun T => if has T i then dividend v T / card T else 0) S

theorem below_zero (S : List Bool) : below (fun _ => 0) S = 0 := by
  induction S with
  | nil => rfl
  | cons b S ih => cases b <;> simp only [below, ih] <;> grind

theorem below_add (f g : List Bool → Rat) (S : List Bool) :
    below (fun T => f T + g T) S = below f S + below g S := by
  induction S generalizing f g with
  | nil => rfl
  | cons b S ih => cases b <;> simp only [below, ih] <;> grind

theorem below_mul (c : Rat) (f : List Bool → Rat) (S : List Bool) :
    below (fun T => c * f T) S = c * below f S := by
  induction S generalizing f with
  | nil => rfl
  | cons b S ih => cases b <;> simp only [below, ih] <;> grind

theorem below_sum {α : Type} (R : List α) (h : α → List Bool → Rat) (S : List Bool) :
    below (fun T => sum R fun j => h j T) S = sum R fun j => below (h j) S := by
  induction R with
  | nil => exact below_zero S
  | cons j R ih =>
    simp only [sum_cons]
    rw [below_add, ih]

/-- `T` is a subcoalition of `S`. -/
def Sub (T S : List Bool) : Prop := T.length = S.length ∧ ∀ k, has T k = true → has S k = true

theorem below_congr (f g : List Bool → Rat) (S : List Bool)
    (h : ∀ T, Sub T S → f T = g T) : below f S = below g S := by
  induction S generalizing f g with
  | nil => exact h [] ⟨rfl, fun _ k => k⟩
  | cons b S ih =>
    have lift (c : Bool) (hc : c = true → b = true) (T : List Bool) (hT : Sub T S) :
        Sub (c :: T) (b :: S) := by
      refine ⟨by simp [hT.1], fun k => ?_⟩
      cases k with
      | zero => simpa [has] using hc
      | succ k => exact hT.2 k
    cases b
    · exact ih _ _ fun T hT => h _ (lift false (fun e => e) T hT)
    · simp only [below]
      rw [ih _ _ fun T hT => h _ (lift true (fun e => e) T hT),
        ih _ _ fun T hT => h _ (lift false (fun _ => rfl) T hT)]

/-- Subcoalitions of `S` without `j` are the subcoalitions of `S∖j`. -/
theorem below_drop (f : List Bool → Rat) (S : List Bool) (j : Nat) :
    below f (drop S j) = below (fun T => if has T j then 0 else f T) S := by
  induction S generalizing f j with
  | nil => rfl
  | cons b S ih =>
    cases j with
    | zero =>
      cases b
      · rfl
      · have z : below (fun T => if has (true :: T) 0 then 0 else f (true :: T)) S = 0 :=
          below_zero S
        change below (fun T => f (false :: T)) S =
          below (fun T => if has (true :: T) 0 then 0 else f (true :: T)) S +
          below (fun T => f (false :: T)) S
        rw [z]
        grind
    | succ j =>
      cases b
      · exact ih (fun T => f (false :: T)) j
      · change below (fun T => f (true :: T)) (drop S j) +
          below (fun T => f (false :: T)) (drop S j) = _
        rw [ih, ih]
        rfl

theorem share_out (v : List Bool → Rat) (S : List Bool) (i : Nat) (h : has S i = false) :
    share v S i = 0 := by
  unfold share
  rw [below_congr _ (fun _ => 0) S fun T hT => by
    cases k : has T i
    · rfl
    · have := hT.2 i k
      rw [h] at this
      cases this]
  exact below_zero S

/-- The equal sharing of dividends obeys the last-arrival recursion. -/
theorem share_step (v : List Bool → Rat) (S : List Bool) (i : Nat) :
    card S * share v S i =
      v S - v (drop S i) + sum (List.range S.length) fun j =>
        if has S j && j != i then share v (drop S j) i else 0 := by
  let F : List Bool → Rat := fun T => if has T i then dividend v T / card T else 0
  have weight (T : List Bool) : card T * F T = if has T i then dividend v T else 0 := by
    cases k : has T i
    · simp [F, k]
    · have c := card_pos T i k
      have inv := Rat.mul_inv_cancel (card T) (by grind)
      simp only [F, k, ite_true, Rat.div_def]
      grind
  have top : below (fun T => card T * F T) S = v S - v (drop S i) := by
    have e : (fun T => card T * F T) =
        fun T => dividend v T - (if has T i then 0 else dividend v T) := by
      funext T
      rw [weight]
      split <;> grind
    rw [e, below_sub, mobius, ← below_drop, mobius]
  have gaps (T : List Bool) (hT : Sub T S) :
      sum (List.range S.length) (fun j =>
        if has S j && j != i then (if has T j then 0 else F T) else 0) =
      (card S - card T) * F T := by
    cases k : has T i
    · have z : F T = 0 := by simp [F, k]
      rw [z, sum_congr _ _ (fun _ => 0) fun j _ => by split <;> (try split) <;> rfl, sum_zero]
      grind
    · unfold card
      rw [hT.1, Rat.mul_comm]
      have d : F T * (sum (List.range S.length) (fun k => if has S k then (1 : Rat) else 0) -
          sum (List.range S.length) (fun k => if has T k then (1 : Rat) else 0)) =
          sum (List.range S.length) (fun j =>
          F T * ((if has S j then 1 else 0) + -1 * (if has T j then 1 else 0))) := by
        rw [sum_mul, sum_add, sum_mul]
        grind
      rw [d]
      apply sum_congr
      intro j _
      have sub := hT.2 j
      cases a : has S j <;> cases b : has T j <;> simp [a, b] at sub ⊢ <;> grind
  have rest : sum (List.range S.length) (fun j =>
      if has S j && j != i then share v (drop S j) i else 0) =
      card S * share v S i - (v S - v (drop S i)) := by
    rw [sum_congr _ _ (fun j => below (fun T =>
        if has S j && j != i then (if has T j then 0 else F T) else 0) S) fun j _ => by
          split
          · exact below_drop F S j
          · exact (below_zero S).symm,
      ← below_sum, below_congr _ (fun T => card S * F T + -1 * (card T * F T)) S
        fun T hT => by rw [gaps T hT]; grind,
      below_add, below_mul, below_mul, top]
    change card S * share v S i + _ = _
    grind
  rw [rest]
  grind

/-- For every number of readers the last-arrival average is the equal
sharing of the Harsanyi dividends: both are the Shapley value. -/
theorem share_eq (v : List Bool → Rat) (i n : Nat) (S : List Bool) (hn : card S ≤ n) :
    value v i n S = share v S i := by
  induction n generalizing S with
  | zero =>
    cases h : has S i
    · rw [share_out v S i h]; rfl
    · have := card_pos S i h
      have z : ((0 : Nat) : Rat) = 0 := rfl
      grind
  | succ n ih =>
    cases h : has S i
    · rw [share_out v S i h, value_out v i _ S h]
    · have a := value_step v i n S h
      have b := share_step v S i
      rw [sum_congr _ _ (fun j => if has S j && j != i then share v (drop S j) i else 0)
        fun j _ => by
          split
          · next k =>
            have hj : has S j = true := by grind
            have c := card_drop S j hj
            have z : ((n+1 : Nat) : Rat) = (n : Rat) + 1 := by simp
            rw [ih (drop S j) (by grind)]
          · rfl] at a
      exact cancel (card S) _ _ (card_pos S i h) (by grind)

theorem shapley_share (v : List Bool → Rat) (S : List Bool) (i : Nat) :
    shapley v S i = share v S i :=
  share_eq v i S.length S (card_le_length S)

/-- Increment of reader `i` when the readers of `order` join `S` one by one. -/
def along (v : List Bool → Rat) (i : Nat) : List Bool → List Nat → Rat
  | _, [] => 0
  | S, j :: rest => if j = i then v (join S i) - v S else along v i (join S j) rest

/-- Two readers: the value is the plain average over the two orders, and
equals the equal sharing of the dividends. -/
theorem two (v : List Bool → Rat) :
    (∀ i < 2, shapley v [true,true] i =
      (along v i (blank 2) [0,1] + along v i (blank 2) [1,0]) / 2) ∧
    shapley v [true,true] 0 =
      ((v [true,false] - v [false,false]) + (v [true,true] - v [false,true])) / 2 ∧
    shapley v [true,true] 1 =
      ((v [false,true] - v [false,false]) + (v [true,true] - v [true,false])) / 2 ∧
    dividend v [true,true] =
      v [true,true] - v [true,false] - v [false,true] + v [false,false] ∧
    (∀ i < 2, share v [true,true] i = shapley v [true,true] i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;>
      simp [shapley, value, along, join, blank, has, drop, card, sum, List.range,
        List.range.loop] <;> grind
  · simp [shapley, value, has, drop, card, sum, List.range, List.range.loop]
    grind
  · simp [shapley, value, has, drop, card, sum, List.range, List.range.loop]
    grind
  · simp [dividend]
    grind
  · intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;>
      simp [shapley, value, share, below, dividend, has, drop, card, sum, List.range,
        List.range.loop] <;> grind

/-- Three readers: the value is the plain average over the six orders, and
equals the equal sharing of the dividends. -/
theorem three (v : List Bool → Rat) :
    (∀ i < 3, shapley v [true,true,true] i =
      (along v i (blank 3) [0,1,2] + along v i (blank 3) [0,2,1] +
       along v i (blank 3) [1,0,2] + along v i (blank 3) [1,2,0] +
       along v i (blank 3) [2,0,1] + along v i (blank 3) [2,1,0]) / 6) ∧
    shapley v [true,true,true] 0 =
      (v [true,false,false] - v [false,false,false]) / 3 +
      (v [true,true,false] - v [false,true,false]) / 6 +
      (v [true,false,true] - v [false,false,true]) / 6 +
      (v [true,true,true] - v [false,true,true]) / 3 ∧
    dividend v [true,true,true] =
      v [true,true,true] - v [true,true,false] - v [true,false,true] - v [false,true,true] +
      v [true,false,false] + v [false,true,false] + v [false,false,true] -
      v [false,false,false] ∧
    (∀ i < 3, share v [true,true,true] i = shapley v [true,true,true] i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;>
      simp [shapley, value, along, join, blank, has, drop, card, sum, List.range,
        List.range.loop] <;> grind
  · simp [shapley, value, has, drop, card, sum, List.range, List.range.loop]
    grind
  · simp [dividend]
    grind
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;>
      simp [shapley, value, share, below, dividend, has, drop, card, sum, List.range,
        List.range.loop] <;> grind

/-! Il gioco dei lettori: informazione sul ramo delle letture congiunte. -/

/-- All words of `n` binary readings. -/
def cube : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (cube n).map (false :: ·) ++ (cube n).map (true :: ·)

theorem mem_cube (n : Nat) (x : List Bool) : x ∈ cube n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [cube]
  | succ n ih =>
    cases x with
    | nil => simp [cube]
    | cons b x => cases b <;> simp [cube, ih]

theorem cube_pick (n : Nat) (a : List Bool) (ha : a.length = n) (f : List Bool → Rat) :
    sum (cube n) (fun x => if a = x then f x else 0) = f a := by
  induction n generalizing a f with
  | zero =>
    have : a = [] := List.length_eq_zero_iff.mp ha
    subst this
    simp [cube, sum] <;> grind
  | succ n ih =>
    cases a with
    | nil => simp at ha
    | cons b a =>
      have l : a.length = n := by simpa using ha
      simp only [cube, sum_append, sum_map]
      cases b
      · rw [sum_congr (cube n) (fun x => if false :: a = true :: x then f (true :: x) else 0)
          (fun _ => 0) fun x _ => by simp, sum_zero,
          sum_congr (cube n) (fun x => if false :: a = false :: x then f (false :: x) else 0)
          (fun x => if a = x then f (false :: x) else 0) fun x _ => by simp,
          ih a l fun x => f (false :: x)]
        grind
      · rw [sum_congr (cube n) (fun x => if true :: a = false :: x then f (false :: x) else 0)
          (fun _ => 0) fun x _ => by simp, sum_zero,
          sum_congr (cube n) (fun x => if true :: a = true :: x then f (true :: x) else 0)
          (fun x => if a = x then f (true :: x) else 0) fun x _ => by simp,
          ih a l fun x => f (true :: x)]
        grind

/-- A reading seen by coalition `S`: the readers outside `S` are erased. -/
def mask (S x : List Bool) : List Bool := List.zipWith (· && ·) S x

/-- Marginal law of the readers in `S`. -/
def push (n : Nat) (S : List Bool) (P : List Bool → Rat) (y : List Bool) : Rat :=
  sum (cube n) fun x => if mask S x = y then P x else 0

/-- The game: branch information read by coalition `S`. -/
def info (n : Nat) (P Q : List Bool → Rat) (S : List Bool) : Rat :=
  information (cube n) (push n S P) (push n S Q)

theorem push_nonneg (n : Nat) (S : List Bool) (P : List Bool → Rat) (hp : ∀ x, 0 ≤ P x)
    (y : List Bool) : 0 ≤ push n S P y :=
  sum_nonneg _ _ fun x _ => by
    split
    · exact hp x
    · exact Rat.le_refl

private theorem energy_zero : energy 0 0 = 0 := by decide +kernel

/-- Data processing: merging outcomes cannot raise the branch information. -/
theorem coarse {X Z : Type} [DecidableEq Z] (xs : List X) (zs : List Z) (g : X → Z)
    (P Q : X → Rat) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (pick : ∀ x ∈ xs, ∀ f : Z → Rat, sum zs (fun z => if g x = z then f z else 0) = f (g x)) :
    information zs (fun z => sum xs fun x => if g x = z then P x else 0)
      (fun z => sum xs fun x => if g x = z then Q x else 0) ≤ information xs P Q := by
  have row (z : Z) : energy (sum xs fun x => if g x = z then P x else 0)
      (sum xs fun x => if g x = z then Q x else 0) ≤
      sum xs (fun x => if g x = z then energy (P x) (Q x) else 0) := by
    have nP (x : X) : 0 ≤ (if g x = z then P x else 0) := by
      split
      · exact hp x
      · exact Rat.le_refl
    have nQ (x : X) : 0 ≤ (if g x = z then Q x else 0) := by
      split
      · exact hq x
      · exact Rat.le_refl
    have h := Universe.ObserverInformation.row_identity xs _ _ nP nQ
    have nn := sum_nonneg xs (fun x => residual (if g x = z then P x else 0)
      (if g x = z then Q x else 0) (sum xs fun x => if g x = z then P x else 0)
      (sum xs fun x => if g x = z then Q x else 0)) fun x _ =>
        Universe.ObserverInformation.residual_nonneg _ _ _ _ (nP x) (nQ x)
    have e := sum_congr xs (fun x => energy (if g x = z then P x else 0)
      (if g x = z then Q x else 0)) (fun x => if g x = z then energy (P x) (Q x) else 0)
      fun x _ => by split <;> first | rfl | exact energy_zero
    rw [e] at h
    grind
  have all := sum_le zs _ _ fun z _ => row z
  rw [sum_swap, sum_congr xs _ (fun x => energy (P x) (Q x)) fun x hx =>
    pick x hx fun _ => energy (P x) (Q x)] at all
  unfold information
  grind

theorem mask_length (S x : List Bool) (n : Nat) (hS : S.length = n) (hx : x.length = n) :
    (mask S x).length = n := by
  simp [mask, hS, hx]

theorem mask_self (S x : List Bool) : mask S (mask S x) = mask S x := by
  induction S generalizing x with
  | nil => rfl
  | cons a S ih =>
    cases x with
    | nil => rfl
    | cons b x =>
      have h := ih x
      simp only [mask] at h
      simp [mask, h]

theorem mask_drop (S x : List Bool) (j : Nat) :
    mask (drop S j) (mask S x) = mask (drop S j) x := by
  induction S generalizing x j with
  | nil => rfl
  | cons a S ih =>
    cases x with
    | nil => cases j <;> rfl
    | cons b x =>
      cases j with
      | zero =>
        have h := mask_self S x
        simp only [mask] at h
        simp [mask, drop, h]
      | succ j =>
        have h := ih x j
        simp only [mask, drop] at h
        simp [mask, drop, h]

/-- Marginalizing in two steps. -/
theorem push_push (n : Nat) (S D : List Bool) (hS : S.length = n)
    (sub : ∀ x, mask D (mask S x) = mask D x) (P : List Bool → Rat) (z : List Bool) :
    sum (cube n) (fun y => if mask D y = z then push n S P y else 0) = push n D P z := by
  unfold push
  rw [sum_congr (cube n) _ (fun y => sum (cube n) fun x =>
      if mask S x = y then (if mask D (mask S x) = z then P x else 0) else 0) fun y _ => by
        by_cases h : mask D y = z
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
          apply sum_congr
          intro x _
          by_cases k : mask S x = y
          · subst k; simp [h]
          · simp [k]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
          refine (sum_zero (cube n)).symm.trans (sum_congr _ _ _ fun x _ => ?_)
          by_cases k : mask S x = y
          · subst k; simp [h]
          · simp [k],
    sum_swap]
  apply sum_congr
  intro x hx
  rw [cube_pick n (mask S x) (mask_length S x n hS ((mem_cube n x).mp hx))
    (fun _ => if mask D (mask S x) = z then P x else 0), sub]

/-- Monotonicity: removing a reader cannot raise the information. -/
theorem info_drop (n : Nat) (P Q : List Bool → Rat) (hp : ∀ x, 0 ≤ P x)
    (hq : ∀ x, 0 ≤ Q x) (S : List Bool) (hS : S.length = n) (j : Nat) :
    info n P Q (drop S j) ≤ info n P Q S := by
  have h := coarse (cube n) (cube n) (mask (drop S j)) (push n S P) (push n S Q)
    (push_nonneg n S P hp) (push_nonneg n S Q hq) fun y hy f =>
      cube_pick n _ (mask_length _ y n (by rw [drop_length, hS]) ((mem_cube n y).mp hy)) f
  have eP : (fun z => sum (cube n) fun y => if mask (drop S j) y = z then push n S P y else 0)
      = push n (drop S j) P := funext fun z => push_push n S _ hS (fun x => mask_drop S x j) P z
  have eQ : (fun z => sum (cube n) fun y => if mask (drop S j) y = z then push n S Q y else 0)
      = push n (drop S j) Q := funext fun z => push_push n S _ hS (fun x => mask_drop S x j) Q z
  rw [eP, eQ] at h
  exact h

theorem mask_blank (n : Nat) (x : List Bool) (hx : x.length = n) :
    mask (blank n) x = blank n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases x with
    | nil => simp at hx
    | cons b x =>
      have h := ih x (by simpa using hx)
      simp only [mask, blank] at h
      simp [mask, blank, List.replicate_succ, h]

theorem mask_full (n : Nat) (x : List Bool) (hx : x.length = n) :
    mask (List.replicate n true) x = x := by
  induction n generalizing x with
  | zero =>
    have : x = [] := List.length_eq_zero_iff.mp hx
    subst this
    rfl
  | succ n ih =>
    cases x with
    | nil => simp at hx
    | cons b x =>
      have h := ih x (by simpa using hx)
      simp only [mask] at h
      simp [mask, List.replicate_succ, h]

private theorem energy_self (s : Rat) : energy s s = 0 := by
  have z : s - s = 0 := by grind
  rw [energy, Universe.ObserverInformation.bias, Rat.div_def, z]
  grind

/-- Nobody reads: with equal total masses the information is zero. -/
theorem info_blank (n : Nat) (P Q : List Bool → Rat)
    (norm : sum (cube n) P = sum (cube n) Q) : info n P Q (blank n) = 0 := by
  have e (P : List Bool → Rat) (y : List Bool) :
      push n (blank n) P y = if blank n = y then sum (cube n) P else 0 := by
    unfold push
    rw [sum_congr (cube n) _ (fun x => if blank n = y then P x else 0) fun x hx => by
      rw [mask_blank n x ((mem_cube n x).mp hx)]]
    by_cases h : blank n = y
    · simp [h]
    · simp [h, sum_zero]
  unfold info information
  rw [sum_congr (cube n) _ (fun _ => 0) fun y _ => by
    rw [e P y, e Q y, norm]
    split
    · exact energy_self _
    · exact energy_zero, sum_zero]
  decide +kernel

/-- Everybody reads: the information of the joint law. -/
theorem info_full (n : Nat) (P Q : List Bool → Rat) :
    info n P Q (List.replicate n true) = information (cube n) P Q := by
  have e (P : List Bool → Rat) (y : List Bool) (hy : y ∈ cube n) :
      push n (List.replicate n true) P y = P y := by
    unfold push
    rw [sum_congr (cube n) _ (fun x => if y = x then P x else 0) fun x hx => by
      rw [mask_full n x ((mem_cube n x).mp hx)]
      by_cases h : x = y
      · simp [h]
      · simp only [h, ite_false]
        split
        · next k => exact absurd k.symm h
        · rfl,
      cube_pick n y ((mem_cube n y).mp hy) P]
  unfold info information
  rw [sum_congr (cube n) _ (fun y => energy (P y) (Q y)) fun y hy => by
    rw [e P y hy, e Q y hy]]

/-- The Shapley value of a reader in the information game is nonnegative. -/
theorem reader_nonneg (n : Nat) (P Q : List Bool → Rat) (hp : ∀ x, 0 ≤ P x)
    (hq : ∀ x, 0 ≤ Q x) (S : List Bool) (hS : S.length = n) (i : Nat) :
    0 ≤ shapley (info n P Q) S i :=
  nonneg (info n P Q) i S.length n (fun T j hT _ => info_drop n P Q hp hq T hT j) S hS

/-- The Shapley values of the readers of `S` add up to what `S` reads. -/
theorem reader_efficiency (n : Nat) (P Q : List Bool → Rat)
    (norm : sum (cube n) P = sum (cube n) Q) (S : List Bool) (hS : S.length = n) :
    sum (List.range n) (shapley (info n P Q) S) = info n P Q S := by
  have h := efficiency (info n P Q) S
  rw [hS, info_blank n P Q norm] at h
  grind

/-- All readers together share exactly the information of the joint law. -/
theorem readers_share (n : Nat) (P Q : List Bool → Rat)
    (norm : sum (cube n) P = sum (cube n) Q) :
    sum (List.range n) (shapley (info n P Q) (List.replicate n true)) =
      information (cube n) P Q := by
  rw [reader_efficiency n P Q norm _ List.length_replicate, info_full]

/-! Due lettori: legame con l'incremento ordinato di `ObserverInformation`. -/

def law2 (P : Bool → Bool → Rat) : List Bool → Rat
  | [a, b] => P a b
  | _ => 0

theorem pair_bridge (P Q : Bool → Bool → Rat) :
    info 2 (law2 P) (law2 Q) [true,true] =
      information (pairs [false,true] [false,true]) (fun o => P o.1 o.2) (fun o => Q o.1 o.2) ∧
    info 2 (law2 P) (law2 Q) [true,false] =
      information [false,true] (fun x => sum [false,true] (P x))
        (fun x => sum [false,true] (Q x)) := by
  constructor <;>
    simp [info, push, cube, mask, sum, information, pairs, law2, energy_zero, Rat.add_zero,
      Rat.zero_add]

/-- With two readers, the value of the second is the average of its
information alone and of the ordered increment of `ObserverInformation`,
which is a sum of conditional variances. -/
theorem pair_value (P Q : Bool → Bool → Rat) (hp : ∀ x y, 0 ≤ P x y)
    (hq : ∀ x y, 0 ≤ Q x y) :
    let v := info 2 (law2 P) (law2 Q)
    shapley v [true,true] 1 = ((v [false,true] - v [false,false]) +
      sum [false,true] (fun x => sum [false,true] (fun y =>
        residual (P x y) (Q x y) (sum [false,true] (P x)) (sum [false,true] (Q x)))) / 2) / 2 := by
  intro v
  have h := Universe.ObserverInformation.contribution [false,true] [false,true] P Q hp hq
  rw [← (pair_bridge P Q).1, ← (pair_bridge P Q).2] at h
  rw [(two v).2.2.1, ← h]

/-- The dividend of a pair is bounded below by minus the information of
either reader: redundancy cannot exceed what one of them reads alone. -/
theorem pair_dividend (P Q : List Bool → Rat) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (norm : sum (cube 2) P = sum (cube 2) Q) :
    let v := info 2 P Q
    dividend v [true,true] = v [true,true] - v [true,false] - v [false,true] ∧
    -v [true,false] ≤ dividend v [true,true] ∧ -v [false,true] ≤ dividend v [true,true] := by
  intro v
  have z : v [false,false] = 0 := info_blank 2 P Q norm
  have a : v [true,false] ≤ v [true,true] := info_drop 2 P Q hp hq [true,true] rfl 1
  have b : v [false,true] ≤ v [true,true] := info_drop 2 P Q hp hq [true,true] rfl 0
  rw [(two v).2.2.2.1, z]
  grind

/-! Esempi esatti. -/

/-- Two registers repeating one label. -/
def copies (a b : Rat) : List Bool → Rat :=
  law2 fun x y => if x = y then Universe.RecordSeparation.repeatedMass a b x else 0

/-- Two registers whose parity carries the label; amplitudes as in `RecordSeparation`. -/
def paired (a b : Rat) : List Bool → Rat :=
  law2 fun x y => Universe.RecordSeparation.amp a b [x, y] *
    Universe.RecordSeparation.amp a b [x, y] / 2

/-- Same joint information and same Shapley values; dividends of opposite
sign. Copies are redundant, parity is synergic. -/
theorem copies_parity :
    let c := info 2 (copies (4/5) (3/5)) (copies (3/5) (4/5))
    let p := info 2 (paired (4/5) (3/5)) (paired (3/5) (4/5))
    c [true,true] = 49/625 ∧ p [true,true] = 49/625 ∧
    c [true,false] = 49/625 ∧ c [false,true] = 49/625 ∧
    p [true,false] = 0 ∧ p [false,true] = 0 ∧
    shapley c [true,true] 0 = 49/1250 ∧ shapley c [true,true] 1 = 49/1250 ∧
    shapley p [true,true] 0 = 49/1250 ∧ shapley p [true,true] 1 = 49/1250 ∧
    dividend c [true,true] = -49/625 ∧ dividend p [true,true] = 49/625 := by
  decide +kernel

def law3 (P : Bool → Bool → Bool → Rat) : List Bool → Rat
  | [a, b, c] => P a b c
  | _ => 0

/-- The three correlated readers of `TripleReaders`. -/
def triple (e : Rat) (branch : Bool) : List Bool → Rat :=
  law3 fun a b c => Universe.TripleReaders.law e branch (a, b, c)

theorem triple_values :
    let v := info 3 (triple (9/25) false) (triple (9/25) true)
    v [true,false,false] = 49/625 ∧ v [false,true,false] = 49/625 ∧
    v [false,false,true] = 49/625 ∧
    v [true,true,false] = 49/400 ∧ v [true,false,true] = 49/400 ∧
    v [false,true,true] = 49/400 ∧ v [true,true,true] = 1 ∧
    dividend v [true,true,false] = -343/10000 ∧ dividend v [true,false,true] = -343/10000 ∧
    dividend v [false,true,true] = -343/10000 ∧ dividend v [true,true,true] = 8677/10000 ∧
    shapley v [true,true,true] 0 = 1/3 ∧ shapley v [true,true,true] 1 = 1/3 ∧
    shapley v [true,true,true] 2 = 1/3 := by
  decide +kernel

/-- Readers 0 and 1 are the same noisy bit; reader 2 is independent.
All have error `e` in both branches. -/
def mixed (e : Rat) (branch : Bool) : List Bool → Rat :=
  law3 fun a b c => if a = b then
    (if a = branch then 1 - e else e) * (if c = branch then 1 - e else e) else 0

theorem mixed_values :
    let v := info 3 (mixed (9/25) false) (mixed (9/25) true)
    v [true,false,false] = 49/625 ∧ v [false,false,true] = 49/625 ∧
    v [true,true,false] = 49/625 ∧ v [true,false,true] = 49/337 ∧
    v [true,true,true] = 49/337 ∧
    dividend v [true,true,false] = -49/625 ∧ dividend v [true,false,true] = -2401/210625 ∧
    dividend v [false,true,true] = -2401/210625 ∧ dividend v [true,true,true] = 2401/210625 ∧
    shapley v [true,true,true] 0 = 23569/631875 ∧ shapley v [true,true,true] 1 = 23569/631875 ∧
    shapley v [true,true,true] 2 = 44737/631875 := by
  decide +kernel

end Universe.ShapleyReaders
