/-
Il conteggio della ridondanza quando delle ampiezze sono noti solo i quadrati.

Ipotesi di rappresentazione. Le ampiezze `a`, `b` della famiglia a blocchi
entrano solo attraverso `A = a²` e `B = b²`, razionali e non negativi, e
attraverso il prodotto `c = a b`, che resta un simbolo: nessuna delle tre
quantità è richiesta essere il quadrato o il prodotto di razionali. La
matrice ridotta di un frammento è `A · E + B · O + c · X`, dove `E`, `O` sono
le matrici dei rami `(1, 0)`, `(0, 1)` e `X` è il termine misto
(`reducedSq`, `reduced_squares`). Lo scambio dei rami scambia `A` e `B` e
lascia `c`.

Il termine in `c` non entra né nella massa né nella somma dei due errori di
un peso (`symbolic_mass`, `symbolic_error`): la somma degli errori è la
funzione `errorSq A B` dei soli quadrati. Su ampiezze razionali coincide con
`Universe.RedundancyCount.errorOf` (`error_squares`), quindi il conteggio su
`ℚ` è un caso particolare (`count_squares`). `redundancy_count_squares` è il
conteggio per `0 ≤ B ≤ A` razionali qualunque: la soglia `B / (A + B)` è
razionale anche quando `a`, `b` e la visibilità `2ab / (a² + b²)` non lo
sono. Gli effetti sono pesi razionali.
-/
import Universe.RedundancyCount

namespace Universe.RedundancySquares

open Universe.BlockRecords (apart packing_bound universal_upper)
open Universe.BlockStates
open Universe.BlockEffects
open Universe.RedundancyCount
open Universe.JointReaders (sum sum_cons sum_congr sum_mul sum_le sum_nonneg sq_nonneg le_of_sq)

/-! La rappresentazione attraverso i quadrati. -/

/-- The mixed term of the reduced matrix: the coefficient of `a b`. -/
def crossTerm (ns : List Nat) (F : Mask) (xs ys : Config) : Rat :=
  reduced 1 1 ns F xs ys - reduced 1 0 ns F xs ys - reduced 0 1 ns F xs ys

/-- The reduced matrix with the amplitudes given as `A = a²`, `B = b²` and
the symbol `c = a b`. -/
def reducedSq (A B c : Rat) (ns : List Nat) (F : Mask) (xs ys : Config) : Rat :=
  A * reduced 1 0 ns F xs ys + B * reduced 0 1 ns F xs ys + c * crossTerm ns F xs ys

/-- For rational amplitudes the representation is the reduced matrix. -/
theorem reduced_squares (a b : Rat) (ns : List Nat) (F : Mask) (xs ys : Config) :
    reduced a b ns F xs ys = reducedSq (a * a) (b * b) (a * b) ns F xs ys := by
  have key : ∀ c d : Rat, reduced c d ns F xs ys =
      sumHidden (hidden ns F) (fun hs =>
        c * c * (psi 1 0 ns F xs hs * psi 1 0 ns F ys hs) +
        (d * d * (psi 0 1 ns F xs hs * psi 0 1 ns F ys hs) +
        c * d * (psi 1 0 ns F xs hs * psi 0 1 ns F ys hs +
          psi 0 1 ns F xs hs * psi 1 0 ns F ys hs))) := by
    intro c d
    unfold reduced
    apply sumHidden_congr
    intro hs _
    simp only [psi, amp]
    rw [coeff_split c d ((weaveAll (cut ns F) xs hs).map parity),
      coeff_split c d ((weaveAll (cut ns F) ys hs).map parity)]
    grind
  have lin : ∀ c d : Rat, reduced c d ns F xs ys =
      c * c * sumHidden (hidden ns F) (fun hs => psi 1 0 ns F xs hs * psi 1 0 ns F ys hs) +
      (d * d * sumHidden (hidden ns F) (fun hs => psi 0 1 ns F xs hs * psi 0 1 ns F ys hs) +
      c * d * sumHidden (hidden ns F) (fun hs => psi 1 0 ns F xs hs * psi 0 1 ns F ys hs +
          psi 0 1 ns F xs hs * psi 1 0 ns F ys hs)) := by
    intro c d
    rw [key c d, sumHidden_add, sumHidden_add, sumHidden_mul, sumHidden_mul, sumHidden_mul]
  have h := lin a b
  have h11 := lin 1 1
  have h10 := lin 1 0
  have h01 := lin 0 1
  unfold reducedSq crossTerm
  grind

/-- Mass of a matrix on the visible configurations of the fragment. -/
def massOf (ns : List Nat) (F : Mask) (R : Config → Config → Rat) : Rat :=
  sum (configs (visible ns F)) (fun x => R x x)

/-- `Tr(M R)` on the visible configurations of the fragment. -/
def answerOf (ns : List Nat) (F : Mask) (R : Config → Config → Rat) (M : Weight) : Rat :=
  sum (configs (visible ns F)) (fun x =>
    sum (configs (visible ns F)) (fun y => M x y * R x y))

/-- The mass through the squares. -/
def massSq (A B : Rat) (ns : List Nat) (F : Mask) : Rat :=
  A * mass 1 0 ns F + B * mass 0 1 ns F

/-- The sum of the two errors through the squares. -/
def errorSq (A B : Rat) (ns : List Nat) (F : Mask) (M : Weight) : Rat :=
  A * errorOf 1 0 ns F M + B * errorOf 0 1 ns F M

theorem massOf_lin (A B c : Rat) (ns : List Nat) (F : Mask) (R S T : Config → Config → Rat) :
    massOf ns F (fun x y => A * R x y + B * S x y + c * T x y) =
      A * massOf ns F R + B * massOf ns F S + c * massOf ns F T := by
  unfold massOf
  rw [← sum_mul, ← sum_mul, ← sum_mul, ← sum_add, ← sum_add]

theorem answerOf_lin (A B c : Rat) (ns : List Nat) (F : Mask) (R S T : Config → Config → Rat)
    (M : Weight) :
    answerOf ns F (fun x y => A * R x y + B * S x y + c * T x y) M =
      A * answerOf ns F R M + B * answerOf ns F S M + c * answerOf ns F T M := by
  unfold answerOf
  rw [← sum_mul, ← sum_mul, ← sum_mul, ← sum_add, ← sum_add]
  apply sum_congr
  intro x _
  rw [← sum_mul, ← sum_mul, ← sum_mul, ← sum_add, ← sum_add]
  apply sum_congr
  intro y _
  grind

/-- The mixed term has no diagonal mass. -/
theorem cross_mass (ns : List Nat) (F : Mask) : massOf ns F (crossTerm ns F) = 0 := by
  unfold massOf
  refine (sum_congr _ _ (fun _ => (0 : Rat)) ?_).trans (sum_zero _)
  intro x hx
  have len := mem_configs _ x hx
  unfold crossTerm
  rw [reduced_entry 1 1 ns F x x len len, reduced_entry 1 0 ns F x x len len,
    reduced_entry 0 1 ns F x x len len, entry_diag 1 1]
  grind

/-- The mass does not contain the symbol `c`. -/
theorem symbolic_mass (A B c : Rat) (ns : List Nat) (F : Mask) :
    massOf ns F (reducedSq A B c ns F) = massSq A B ns F := by
  have h := massOf_lin A B c ns F (reduced 1 0 ns F) (reduced 0 1 ns F) (crossTerm ns F)
  have z := cross_mass ns F
  have e : massOf ns F (reducedSq A B c ns F) =
      massOf ns F (fun x y => A * reduced 1 0 ns F x y + B * reduced 0 1 ns F x y +
        c * crossTerm ns F x y) := rfl
  rw [e, h, z]
  unfold massSq mass massOf
  grind

/-- The sum of the two errors does not contain the symbol `c`: the branch
`(A, B, c)` against the branch `(B, A, c)`, for every weight and every value
of `c`. -/
theorem symbolic_error (A B c : Rat) (ns : List Nat) (F : Mask) (M : Weight) :
    (massOf ns F (reducedSq A B c ns F) - answerOf ns F (reducedSq A B c ns F) M) +
      answerOf ns F (reducedSq B A c ns F) M = errorSq A B ns F M := by
  have m := symbolic_mass A B c ns F
  have h1 := answerOf_lin A B c ns F (reduced 1 0 ns F) (reduced 0 1 ns F) (crossTerm ns F) M
  have h2 := answerOf_lin B A c ns F (reduced 1 0 ns F) (reduced 0 1 ns F) (crossTerm ns F) M
  have e1 : answerOf ns F (reducedSq A B c ns F) M =
      answerOf ns F (fun x y => A * reduced 1 0 ns F x y + B * reduced 0 1 ns F x y +
        c * crossTerm ns F x y) M := rfl
  have e2 : answerOf ns F (reducedSq B A c ns F) M =
      answerOf ns F (fun x y => B * reduced 1 0 ns F x y + A * reduced 0 1 ns F x y +
        c * crossTerm ns F x y) M := rfl
  rw [m, e1, e2, h1, h2]
  unfold errorSq errorOf massSq answer answerOf
  grind

theorem mass_squares (a b : Rat) (ns : List Nat) (F : Mask) :
    mass a b ns F = massSq (a * a) (b * b) ns F := by
  unfold massSq
  rw [mass_trace, mass_trace, mass_trace, trace_split]

/-- On rational amplitudes the error through the squares is the error. -/
theorem error_squares (a b : Rat) (ns : List Nat) (F : Mask) (M : Weight) :
    errorOf a b ns F M = errorSq (a * a) (b * b) ns F M := by
  have d := response_diff a b (hidden ns F) M (configs (visible ns F))
  have t := trace_split a b (hidden ns F) (configs (visible ns F))
  unfold errorSq errorOf
  simp only [mass_trace, answer_response]
  grind

/-! Quali frammenti leggono il ramo. -/

/-- Some rational effect on the fragment has error at most `ε`. -/
def ReadsSq (A B : Rat) (ns : List Nat) (ε : Rat) (F : Mask) : Prop :=
  ∃ M : Weight, Effect M (configs (visible ns F)) ∧
    errorSq A B ns F M ≤ 2 * ε * massSq A B ns F

theorem reads_squares (a b ε : Rat) (ns : List Nat) (F : Mask) :
    Reads a b ns ε F ↔ ReadsSq (a * a) (b * b) ns ε F := by
  unfold Reads ReadsSq
  simp only [error_squares, mass_squares]

theorem error_total (ns : List Nat) (F : Mask) (M : Weight) :
    errorOf 1 0 ns F M + errorOf 0 1 ns F M = mass 1 0 ns F + mass 0 1 ns F := by
  unfold errorOf
  grind

/-- At error `1/2` or more every fragment reads. -/
theorem reads_half_sq (A B ε : Rat) (ns : List Nat) (F : Mask) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (half : 1 ≤ 2 * ε) : ReadsSq A B ns ε F := by
  refine ⟨fun _ _ => 0, zero_effect _, ?_⟩
  have b10 := response_bounds 1 0 (hidden ns F) _ (configs (visible ns F)) (zero_effect _)
  have b01 := response_bounds 0 1 (hidden ns F) _ (configs (visible ns F)) (zero_effect _)
  rw [zero_response] at b10 b01
  unfold errorSq errorOf massSq
  simp only [mass_trace, answer_response, zero_response]
  have m1 := Rat.mul_nonneg hA b10.2
  have m2 := Rat.mul_nonneg hB b01.2
  have := Rat.mul_nonneg (show 0 ≤ 2 * ε - 1 by grind)
    (show 0 ≤ A * trace 1 0 (hidden ns F) (configs (visible ns F)) +
      B * trace 0 1 (hidden ns F) (configs (visible ns F)) by grind)
  grind

/-- Below `1/2`, a fragment reaches error `ε` exactly when `ε` is at or
above the threshold `B / (A + B)` and the fragment contains a whole block. -/
theorem reads_iff_sq (A B ε : Rat) (ns : List Nat) (F : Mask) (ne : ns ≠ [])
    (sizes : ∀ n ∈ ns, 0 < n) (ord : B ≤ A) (pos : 0 < A + B) (half : 2 * ε < 1) :
    ReadsSq A B ns ε F ↔
      B ≤ ε * (A + B) ∧
        ∃ j, j < ns.length ∧ ∀ i, block ns j i = true → F i = true := by
  have ph := physical_cut ns F sizes
  have hne := hidden_ne ns F ne
  have T1 := mass_pos (hidden ns F) (visible ns F)
  have sym := trace_symmetric _ _ hne ph
  rw [← mass_trace, ← mass_trace] at sym
  rw [← mass_trace] at T1
  have tot : ∀ M, errorOf 0 1 ns F M = 2 * mass 1 0 ns F - errorOf 1 0 ns F M := by
    intro M
    have := error_total ns F M
    grind
  unfold ReadsSq errorSq massSq
  simp only [tot, sym]
  rcases layout_dichotomy (hidden ns F) with ⟨j, hj⟩ | blind
  · obtain ⟨_, low, eff, att⟩ := whole_block 1 0 _ _ j ph hj (by decide +kernel)
    constructor
    · rintro ⟨M, hM, le⟩
      refine ⟨?_, j, (full_iff ns F j).mp hj⟩
      have l := low M hM
      rw [← error_layout, ← mass_trace] at l
      have m := Rat.mul_nonneg (show 0 ≤ A - B by grind)
        (show 0 ≤ errorOf 1 0 ns F M by grind)
      apply Rat.not_lt.mp
      intro lt
      have := Rat.mul_pos (show 0 < B - ε * (A + B) by grind)
        (show 0 < mass 1 0 ns F by grind)
      grind
    · rintro ⟨le, _⟩
      refine ⟨parityEffect j, eff, ?_⟩
      rw [← error_layout, ← mass_trace] at att
      have z : errorOf 1 0 ns F (parityEffect j) = 0 := by grind
      have := Rat.mul_nonneg (show 0 ≤ ε * (A + B) - B by grind)
        (show 0 ≤ mass 1 0 ns F by grind)
      rw [z]
      grind
  · constructor
    · rintro ⟨M, _, le⟩
      have bl := blind_fragment 1 0 _ hne blind M (configs (visible ns F))
      rw [← error_layout, ← mass_trace] at bl
      rw [bl] at le
      have p := Rat.mul_pos pos (show 0 < mass 1 0 ns F by grind)
      have := Rat.mul_pos p (show 0 < 1 - 2 * ε by grind)
      grind
    · rintro ⟨_, j, lt, all⟩
      have z := (full_iff ns F j).mpr ⟨lt, all⟩
      exact absurd (blind 0 (List.mem_of_getElem? z)) (by omega)

/-- Below the threshold no fragment reads, the whole environment included. -/
theorem below_threshold_sq (A B ε : Rat) (ns : List Nat) (F : Mask) (ne : ns ≠ [])
    (sizes : ∀ n ∈ ns, 0 < n) (hB : 0 ≤ B) (ord : B ≤ A) (lt : ε * (A + B) < B) :
    ¬ ReadsSq A B ns ε F := by
  have pos : 0 < A + B := by
    apply Rat.not_le.mp
    intro le
    have z : A + B = 0 := by grind
    rw [z, Rat.mul_zero] at lt
    grind
  have half : 2 * ε < 1 := by
    apply Rat.not_le.mp
    intro le
    have := Rat.mul_nonneg (show 0 ≤ 2 * ε - 1 by grind) (show 0 ≤ A + B by grind)
    grind
  intro h
  have := ((reads_iff_sq A B ε ns F ne sizes ord pos half).mp h).1
  grind

/-! Il conteggio. -/

/-- Pairwise disjoint nonempty fragments, each reaching error `ε`. -/
def FamilySq (A B : Rat) (ns : List Nat) (ε : Rat) (fs : List Mask) : Prop :=
  fs.Pairwise (fun F G => apart (on F) (on G)) ∧
    ∀ F ∈ fs, (∃ i, i < ns.sum ∧ F i = true) ∧ ReadsSq A B ns ε F

/-- `R(ε) = r`: some family has `r` members and none has more. -/
def CountSq (A B : Rat) (ns : List Nat) (ε : Rat) (r : Nat) : Prop :=
  (∃ fs, FamilySq A B ns ε fs ∧ fs.length = r) ∧
    ∀ fs, FamilySq A B ns ε fs → fs.length ≤ r

/-- On rational amplitudes the two counts are the same statement. -/
theorem count_squares (a b ε : Rat) (ns : List Nat) (r : Nat) :
    Count a b ns ε r ↔ CountSq (a * a) (b * b) ns ε r := by
  unfold Count CountSq Family FamilySq
  simp only [reads_squares]

/-- The exact redundancy count of the block-parity family when only the
squares `A = a²`, `B = b²` of the amplitudes are given, rational with
`0 ≤ B ≤ A`. Below the threshold `B / (A + B)` it is zero; from the
threshold up to `1/2` excluded it is the number of blocks; from `1/2` on it
is the number of qubits. No rational `a`, `b` or `a b` is assumed. -/
theorem redundancy_count_squares (A B ε : Rat) (ns : List Nat) (ne : ns ≠ [])
    (sizes : ∀ n ∈ ns, 0 < n) (hB : 0 ≤ B) (ord : B ≤ A) :
    (ε * (A + B) < B → CountSq A B ns ε 0) ∧
    (B ≤ ε * (A + B) → 2 * ε < 1 → 0 < A + B → CountSq A B ns ε ns.length) ∧
    (1 ≤ 2 * ε → CountSq A B ns ε ns.sum) := by
  refine ⟨?_, ?_, ?_⟩
  · intro lt
    refine ⟨⟨[], ⟨List.Pairwise.nil, by simp⟩, rfl⟩, ?_⟩
    rintro fs ⟨_, all⟩
    cases fs with
    | nil => simp
    | cons F fs =>
      exact absurd (all F (by simp)).2 (below_threshold_sq A B ε ns F ne sizes hB ord lt)
  · intro le half pos
    refine ⟨⟨(List.range ns.length).map (block ns), ⟨?_, ?_⟩, by simp⟩, ?_⟩
    · apply List.pairwise_map.mpr
      apply (List.nodup_iff_pairwise_ne.mp (List.nodup_range (n := ns.length))).imp
      intro j k ne i hj hk
      exact ne (block_apart ns j k i hj hk)
    · intro F hF
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hF
      have lt := List.mem_range.mp hj
      obtain ⟨i, hi⟩ := block_nonempty ns sizes j lt
      exact ⟨⟨i, (block_lt ns j i hi).1, hi⟩,
        (reads_iff_sq A B ε ns _ ne sizes ord pos half).mpr ⟨le, j, lt, fun _ h => h⟩⟩
    · rintro fs ⟨hd, all⟩
      have h := packing_bound (fun j => on (block ns j)) (List.range ns.length)
        (by
          intro j hj
          exact block_nonempty ns sizes j (List.mem_range.mp hj))
        (fs.map on) (List.pairwise_map.mpr hd)
        (by
          intro G hG
          obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hG
          obtain ⟨_, j, lt, sub⟩ :=
            (reads_iff_sq A B ε ns F ne sizes ord pos half).mp (all F hF).2
          exact ⟨j, List.mem_range.mpr lt, sub⟩)
      simpa using h
  · intro half
    refine ⟨⟨(List.range ns.sum).map (fun k i => decide (i = k)), ⟨?_, ?_⟩, by simp⟩, ?_⟩
    · apply List.pairwise_map.mpr
      apply (List.nodup_iff_pairwise_ne.mp (List.nodup_range (n := ns.sum))).imp
      intro j k ne i hj hk
      simp [on] at hj hk
      exact ne (hj.symm.trans hk)
    · intro F hF
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hF
      exact ⟨⟨k, List.mem_range.mp hk, by simp⟩,
        reads_half_sq A B ε ns _ (by grind) hB half⟩
    · rintro fs ⟨hd, all⟩
      have h := universal_upper ns.sum (fs.map on) (List.pairwise_map.mpr hd)
        (by
          intro G hG
          obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hG
          exact (all F hF).1)
      simpa using h

/-- Blocks `(2, 2, 1)` with `a² = 2`, `b² = 1`: no rational `a`, the product
`a b = √2` and the visibility `2√2 / 3` are irrational, the threshold is
`1/3`. `R(33/100) = 0`, `R(1/3) = 3`, `R(1/2) = 5`. -/
theorem irrational_count_point :
    (∀ a : Rat, a * a ≠ 2) ∧
    CountSq 2 1 [2, 2, 1] (33/100) 0 ∧
    CountSq 2 1 [2, 2, 1] (1/3) 3 ∧
    CountSq 2 1 [2, 2, 1] (1/2) 5 := by
  have h (ε : Rat) := redundancy_count_squares 2 1 ε [2, 2, 1] (by simp) (by decide)
    (by decide +kernel) (by decide +kernel)
  exact ⟨VisibilityCut.irrational, (h (33/100)).1 (by decide +kernel),
    (h (1/3)).2.1 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    (h (1/2)).2.2 (by decide +kernel)⟩

end Universe.RedundancySquares
