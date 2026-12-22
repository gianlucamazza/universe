/-
Stati a blocchi: la traccia parziale che rende cieco un frammento.

L'ambiente è una lista di blocchi di bit. L'ampiezza `amp` di una
configurazione dipende solo dalle parità dei blocchi: `a` se sono tutte
pari, `b` se sono tutte dispari; il ramo `v` scambia `a` e `b`. Ogni blocco
ha `k` bit nascosti: `entry` è l'elemento della matrice ridotta, cioè la
somma su tutte le parole nascoste (`sumWords`, `sumHidden`) del prodotto
delle ampiezze. `bridge` la identifica con `AccessRecords.entry`.
`reduced_blind` dice che, se manca un bit in ogni blocco, la matrice
ridotta è la stessa nei due rami; `blind_error` che ogni effetto risponde
allo stesso modo, quindi i due errori sommano alla traccia.
`full_block_reads` è il lato positivo: un blocco tutto visibile separa la
massa diagonale in `a²` (pari) e `b²` (dispari) con lo stesso fattore.
-/
import Universe.AccessRecords
import Universe.JointReaders

namespace Universe.BlockStates
open Universe.BlockRecords
open Universe.AccessRecords (Row missing cube toggle)
open Universe.JointReaders (sum sum_cons sum_congr sum_mul)

/-! Lo stato. -/

/-- XOR of the bits of a block. -/
def parity : List Bool → Bool
  | [] => false
  | x :: xs => x ^^ parity xs

theorem parity_append (x h : List Bool) : parity (x ++ h) = (parity x ^^ parity h) := by
  induction x with
  | nil => simp [parity]
  | cons b x ih => simp [parity, ih]

/-- Unnormalized amplitude of a configuration (the bits of each block) in
the branch with weights `(a, b)`. The other branch is `amp b a`. -/
def amp (a b : Rat) (config : List (List Bool)) : Rat := coeff a b (config.map parity)

/-! La traccia parziale. -/

/-- Sum of `f` over all binary words of length `n`. -/
def sumWords : Nat → (List Bool → Rat) → Rat
  | 0, f => f []
  | n+1, f => sumWords n (fun w => f (false :: w)) + sumWords n (fun w => f (true :: w))

/-- Sum over all hidden assignments: one word of length `k` per block. -/
def sumHidden : List Nat → (List (List Bool) → Rat) → Rat
  | [], f => f []
  | k :: ks, f => sumWords k (fun h => sumHidden ks (fun hs => f (h :: hs)))

/-- Complete the visible bits of each block with its hidden bits. The hidden
list fixes the number of blocks; a missing visible word counts as empty. -/
def glue : List (List Bool) → List (List Bool) → List (List Bool)
  | _, [] => []
  | xs, h :: hs => (xs.headD [] ++ h) :: glue xs.tail hs

/-- Entry `(xs, ys)` of the unnormalized reduced matrix of the visible bits,
when block `i` hides `ks[i]` bits. -/
def entry (a b : Rat) (ks : List Nat) (xs ys : List (List Bool)) : Rat :=
  sumHidden ks (fun hs => amp a b (glue xs hs) * amp a b (glue ys hs))

theorem sumWords_congr (n : Nat) (f g : List Bool → Rat)
    (h : ∀ w, w.length = n → f w = g w) : sumWords n f = sumWords n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [sumWords]
    rw [ih _ _ (fun w hw => h (false :: w) (by simp [hw])),
      ih _ _ (fun w hw => h (true :: w) (by simp [hw]))]

theorem sumWords_mul (n : Nat) (c : Rat) (f : List Bool → Rat) :
    sumWords n (fun w => c * f w) = c * sumWords n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [sumWords, ih]; grind

theorem sumHidden_congr (ks : List Nat) (f g : List (List Bool) → Rat)
    (h : ∀ hs, hs.map List.length = ks → f hs = g hs) : sumHidden ks f = sumHidden ks g := by
  induction ks generalizing f g with
  | nil => exact h [] rfl
  | cons k ks ih =>
    simp only [sumHidden]
    apply sumWords_congr
    intro w hw
    apply ih
    intro hs hl
    exact h (w :: hs) (by simp [hw, hl])

theorem sumHidden_mul (ks : List Nat) (c : Rat) (f : List (List Bool) → Rat) :
    sumHidden ks (fun hs => c * f hs) = c * sumHidden ks f := by
  induction ks generalizing f with
  | nil => rfl
  | cons k ks ih => simp only [sumHidden, ih, sumWords_mul]

/-- A sum over hidden words that only sees their parity is a `cube`. -/
theorem sumWords_parity (n : Nat) (g : Bool → Rat) :
    sumWords n (fun h => g (parity h)) = cube n g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    simp only [sumWords, cube, parity, Bool.false_bne, Bool.true_bne]
    rw [ih g, ih (fun x => g (!x))]

/-! Il ponte con `AccessRecords.entry`. -/

/-- The partial trace with the parities `s`, `t` of earlier blocks. -/
def pre (a b : Rat) (ks : List Nat) (xs ys : List (List Bool)) (s t : List Bool) : Rat :=
  sumHidden ks (fun hs => coeff a b (s ++ (glue xs hs).map parity) *
    coeff a b (t ++ (glue ys hs).map parity))

theorem entry_pre (a b : Rat) (ks : List Nat) (xs ys : List (List Bool)) :
    entry a b ks xs ys = pre a b ks xs ys [] [] := by
  simp [entry, pre, amp]

theorem pre_nil (a b : Rat) (xs ys : List (List Bool)) (s t : List Bool) :
    pre a b [] xs ys s t = coeff a b s * coeff a b t := by
  simp [pre, sumHidden, glue]

theorem pre_cons (a b : Rat) (k : Nat) (ks : List Nat) (xs ys : List (List Bool))
    (s t : List Bool) :
    pre a b (k :: ks) xs ys s t = cube k (fun p =>
      pre a b ks xs.tail ys.tail (s ++ [parity (xs.headD []) ^^ p])
        (t ++ [parity (ys.headD []) ^^ p])) := by
  rw [← sumWords_parity]
  simp [pre, sumHidden, glue, parity_append]

/-- One row per block: `k` unseen bits and the two visible parities. -/
def rows : List Nat → List (List Bool) → List (List Bool) → List Row
  | [], _, _ => []
  | k :: ks, xs, ys =>
    ⟨List.replicate k 0, parity (xs.headD []), parity (ys.headD [])⟩ :: rows ks xs.tail ys.tail

theorem coeff_reverse (a b : Rat) (s : List Bool) : coeff a b s.reverse = coeff a b s := by
  simp [coeff]

theorem bridge_pre (a b : Rat) (ks : List Nat) (xs ys : List (List Bool)) (s t : List Bool) :
    pre a b ks xs ys s t =
      AccessRecords.entry (fun _ => false) a b (rows ks xs ys) s.reverse t.reverse := by
  induction ks generalizing xs ys s t with
  | nil => rw [pre_nil, rows, AccessRecords.entry, coeff_reverse, coeff_reverse]
  | cons k ks ih =>
    rw [pre_cons, rows, AccessRecords.entry]
    have hm : missing (fun _ => false)
        ⟨List.replicate k 0, parity (xs.headD []), parity (ys.headD [])⟩ = k := by
      simp [missing]
    rw [hm]
    apply congrArg (cube k)
    funext p
    rw [ih]
    simp

/-- The sum over hidden words is the abstract entry of `AccessRecords`. -/
theorem bridge (a b : Rat) (ks : List Nat) (xs ys : List (List Bool)) :
    entry a b ks xs ys =
      AccessRecords.entry (fun _ => false) a b (rows ks xs ys) [] [] := by
  rw [entry_pre, bridge_pre]
  rfl

theorem rows_ne (ks : List Nat) (xs ys : List (List Bool)) (ne : ks ≠ []) :
    rows ks xs ys ≠ [] := by
  cases ks with
  | nil => contradiction
  | cons k ks => simp [rows]

theorem rows_holes (ks : List Nat) (xs ys : List (List Bool)) (pos : ∀ k ∈ ks, 0 < k) :
    ∀ r ∈ rows ks xs ys, 0 < missing (fun _ => false) r := by
  induction ks generalizing xs ys with
  | nil => simp [rows]
  | cons k ks ih =>
    intro r hr
    simp only [rows, List.mem_cons] at hr
    rcases hr with rfl | hr
    · simpa [missing] using pos k (by simp)
    · exact ih _ _ (fun j hj => pos j (by simp [hj])) r hr

/-! Il frammento cieco. -/

/-- If every block hides at least one bit, the reduced matrix of the visible
bits is the same in the two branches, off-diagonal entries included. -/
theorem reduced_blind (a b : Rat) (ks : List Nat) (ne : ks ≠ []) (pos : ∀ k ∈ ks, 0 < k)
    (xs ys : List (List Bool)) : entry a b ks xs ys = entry b a ks xs ys := by
  rw [bridge, bridge]
  exact AccessRecords.complement (fun _ => false) a b (rows ks xs ys)
    (rows_holes ks xs ys pos) [] [] (.inl (rows_ne ks xs ys ne)) (.inl (rows_ne ks xs ys ne))

/-- Response `Σ M x y * ρ x y` of a weight `M` on the visible configurations `cs`. -/
def response (a b : Rat) (ks : List Nat) (M : List (List Bool) → List (List Bool) → Rat)
    (cs : List (List (List Bool))) : Rat :=
  sum cs (fun x => sum cs (fun y => M x y * entry a b ks x y))

/-- The diagonal mass of the reduced matrix on `cs`. -/
def trace (a b : Rat) (ks : List Nat) (cs : List (List (List Bool))) : Rat :=
  sum cs (fun x => entry a b ks x x)

/-- A blind fragment answers every weight in the same way in the two
branches. The error on `u` is `total - response_u`, the error on `v` is
`response_v`: together they are `total`, whatever `M` is. With `total` the
trace, twice the average error is the trace: error `1/2` when normalized. -/
theorem blind_error (a b : Rat) (ks : List Nat) (ne : ks ≠ []) (pos : ∀ k ∈ ks, 0 < k)
    (M : List (List Bool) → List (List Bool) → Rat) (cs : List (List (List Bool))) :
    response a b ks M cs = response b a ks M cs ∧
    trace a b ks cs = trace b a ks cs ∧
    ∀ total : Rat, (total - response a b ks M cs) + response b a ks M cs = total := by
  have hr : response a b ks M cs = response b a ks M cs := by
    simp only [response, reduced_blind a b ks ne pos]
  have ht : trace a b ks cs = trace b a ks cs := by
    simp only [trace, reduced_blind a b ks ne pos]
  refine ⟨hr, ht, ?_⟩
  intro total
  rw [hr]
  grind

/-! Il blocco tutto visibile. -/

theorem coeff_sq_even (a b : Rat) (s : List Bool) (h : false ∈ s) :
    coeff a b s * coeff a b s = a * a * (coeff 1 0 s * coeff 1 0 s) := by
  have n : s.all id = false := by
    cases e : s.all id with
    | false => rfl
    | true => exact absurd (List.all_eq_true.mp e false h) (by simp)
  unfold coeff
  split <;> simp [n]

theorem coeff_sq_odd (a b : Rat) (s : List Bool) (h : true ∈ s) :
    coeff a b s * coeff a b s = b * b * (coeff 0 1 s * coeff 0 1 s) := by
  have n : s.all (fun x => !x) = false := by
    cases e : s.all (fun x => !x) with
    | false => rfl
    | true => exact absurd (List.all_eq_true.mp e true h) (by simp)
  unfold coeff
  simp only [n]
  by_cases m : false ∈ s <;> simp [m]

theorem glue_get (xs hs : List (List Bool)) (j : Nat) :
    (glue xs hs)[j]? = hs[j]?.map (fun h => xs[j]?.getD [] ++ h) := by
  induction hs generalizing xs j with
  | nil => simp [glue]
  | cons h hs ih =>
    cases j with
    | zero => cases xs <;> simp [glue]
    | succ j => cases xs <;> simp [glue, ih]

/-- A block without hidden bits shows its parity in every completion. -/
theorem visible_parity (ks : List Nat) (xs hs : List (List Bool)) (j : Nat) (x : List Bool)
    (hk : ks[j]? = some 0) (hx : xs[j]? = some x) (hl : hs.map List.length = ks) :
    parity x ∈ (glue xs hs).map parity := by
  subst hl
  rw [List.getElem?_map] at hk
  cases e : hs[j]? with
  | none => simp [e] at hk
  | some h =>
    simp [e] at hk
    subst hk
    have g := glue_get xs hs j
    rw [e, hx] at g
    simp at g
    exact List.mem_map.mpr ⟨x, List.mem_of_getElem? g, rfl⟩

theorem full_block_even (a b : Rat) (ks : List Nat) (xs : List (List Bool)) (j : Nat)
    (x : List Bool) (hk : ks[j]? = some 0) (hx : xs[j]? = some x) (hp : parity x = false) :
    entry a b ks xs xs = a * a * entry 1 0 ks xs xs := by
  unfold entry
  rw [← sumHidden_mul]
  apply sumHidden_congr
  intro hs hl
  exact coeff_sq_even a b _ (hp ▸ visible_parity ks xs hs j x hk hx hl)

theorem full_block_odd (a b : Rat) (ks : List Nat) (xs : List (List Bool)) (j : Nat)
    (x : List Bool) (hk : ks[j]? = some 0) (hx : xs[j]? = some x) (hp : parity x = true) :
    entry a b ks xs xs = b * b * entry 0 1 ks xs xs := by
  unfold entry
  rw [← sumHidden_mul]
  apply sumHidden_congr
  intro hs hl
  exact coeff_sq_odd a b _ (hp ▸ visible_parity ks xs hs j x hk hx hl)

/-- Flip the first bit of a word. -/
def flipHead : List Bool → List Bool
  | [] => []
  | x :: w => (!x) :: w

theorem parity_flipHead (x : List Bool) (ne : x ≠ []) : parity (flipHead x) = !parity x := by
  cases x with
  | nil => contradiction
  | cons b w => cases b <;> simp [flipHead, parity]

theorem pre_flip (a b : Rat) (ks : List Nat) (xs ys : List (List Bool)) (s t : List Bool)
    (hx : ∀ x ∈ xs, x ≠ []) (hy : ∀ y ∈ ys, y ≠ [])
    (lx : ks.length ≤ xs.length) (ly : ks.length ≤ ys.length)
    (hs : ks ≠ [] ∨ s ≠ []) (ht : ks ≠ [] ∨ t ≠ []) :
    pre a b ks (xs.map flipHead) (ys.map flipHead) (s.map Bool.not) (t.map Bool.not) =
      pre b a ks xs ys s t := by
  induction ks generalizing xs ys s t with
  | nil =>
    rw [pre_nil, pre_nil, swap a b s (hs.resolve_left (by simp)),
      swap a b t (ht.resolve_left (by simp))]
  | cons k ks ih =>
    cases xs with
    | nil => simp at lx
    | cons x xs =>
      cases ys with
      | nil => simp at ly
      | cons y ys =>
        rw [pre_cons, pre_cons]
        apply congrArg (cube k)
        funext p
        have eq (z : Bool) : ((!z) ^^ p) = !(z ^^ p) := by cases z <;> cases p <;> rfl
        simp only [List.map_cons, List.tail_cons, List.headD_cons,
          parity_flipHead x (hx x (by simp)), parity_flipHead y (hy y (by simp)), eq]
        have step := ih xs ys (s ++ [parity x ^^ p]) (t ++ [parity y ^^ p])
          (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz]))
          (by simpa using lx) (by simpa using ly) (Or.inr (by simp)) (Or.inr (by simp))
        simpa using step

/-- Flipping one visible bit in every block exchanges the two branches. -/
theorem visible_flip (a b : Rat) (ks : List Nat) (ne : ks ≠ []) (xs ys : List (List Bool))
    (hx : ∀ x ∈ xs, x ≠ []) (hy : ∀ y ∈ ys, y ≠ [])
    (lx : ks.length ≤ xs.length) (ly : ks.length ≤ ys.length) :
    entry a b ks (xs.map flipHead) (ys.map flipHead) = entry b a ks xs ys := by
  rw [entry_pre, entry_pre]
  exact pre_flip a b ks xs ys [] [] hx hy lx ly (.inl ne) (.inl ne)

/-- Block `j` has no hidden bits and its visible word `x` is even. The
diagonal mass of branch `u` at `xs` is `a²` times a factor `N`; at the
configuration with one visible bit flipped per block, where block `j` is
odd, it is `b²` times the same `N`. -/
theorem full_block_reads (a b : Rat) (ks : List Nat) (xs : List (List Bool)) (j : Nat)
    (x : List Bool) (hk : ks[j]? = some 0) (hx : xs[j]? = some x) (hp : parity x = false)
    (hne : ∀ z ∈ xs, z ≠ []) (len : ks.length ≤ xs.length) :
    entry a b ks xs xs = a * a * entry 1 0 ks xs xs ∧
    entry a b ks (xs.map flipHead) (xs.map flipHead) = b * b * entry 1 0 ks xs xs := by
  have ne : ks ≠ [] := by
    intro e
    simp [e] at hk
  refine ⟨full_block_even a b ks xs j x hk hx hp, ?_⟩
  rw [full_block_odd a b ks (xs.map flipHead) j (flipHead x) hk (by simp [hx])
    (by rw [parity_flipHead x (hne x (List.mem_of_getElem? hx)), hp]; rfl),
    visible_flip 0 1 ks ne xs xs hne hne len len]

/-- The same statement summed over any list of even configurations: reading
the parity of block `j` separates the mass into `a² F` and `b² F`. -/
theorem full_block_mass (a b : Rat) (ks : List Nat) (j : Nat) (cs : List (List (List Bool)))
    (hk : ks[j]? = some 0)
    (even : ∀ xs ∈ cs, ∃ x, xs[j]? = some x ∧ parity x = false)
    (hne : ∀ xs ∈ cs, ∀ z ∈ xs, z ≠ []) (len : ∀ xs ∈ cs, ks.length ≤ xs.length) :
    sum cs (fun xs => entry a b ks xs xs) = a * a * trace 1 0 ks cs ∧
    sum cs (fun xs => entry a b ks (xs.map flipHead) (xs.map flipHead)) =
      b * b * trace 1 0 ks cs := by
  unfold trace
  rw [← sum_mul, ← sum_mul]
  constructor
  · apply sum_congr
    intro xs h
    obtain ⟨x, hx, hp⟩ := even xs h
    exact (full_block_reads a b ks xs j x hk hx hp (hne xs h) (len xs h)).1
  · apply sum_congr
    intro xs h
    obtain ⟨x, hx, hp⟩ := even xs h
    exact (full_block_reads a b ks xs j x hk hx hp (hne xs h) (len xs h)).2


/-- Exactly one visible word per block. A physical block has at least one
bit, visible or hidden; a wholly hidden block has an empty visible word. -/
def validLayout : List Nat → List (List Bool) → Prop
  | [], [] => True
  | k :: ks, x :: xs => (0 < k ∨ x ≠ []) ∧ validLayout ks xs
  | _, _ => False

theorem layout_visible (ks : List Nat) (xs : List (List Bool)) (j : Nat)
    (x : List Bool) (h : validLayout ks xs)
    (hk : ks[j]? = some 0) (hx : xs[j]? = some x) : x ≠ [] := by
  induction ks generalizing xs j with
  | nil => simp at hk
  | cons k ks ih =>
    cases xs with
    | nil => simp [validLayout] at h
    | cons y ys =>
      obtain ⟨head, tail⟩ := h
      cases j with
      | zero =>
        simp at hk hx
        subst k
        subst y
        exact head.resolve_left (by omega)
      | succ j =>
        exact ih ys j tail (by simpa using hk) (by simpa using hx)

/-- Flip a visible bit if present, or relabel the hidden parity if the
entire block is inaccessible. Only diagonal entries are needed here. -/
theorem pre_flip_layout (a b : Rat) (ks : List Nat) (xs : List (List Bool))
    (s : List Bool) (layout : validLayout ks xs) (hs : ks ≠ [] ∨ s ≠ []) :
    pre a b ks (xs.map flipHead) (xs.map flipHead) (s.map Bool.not) (s.map Bool.not) =
      pre b a ks xs xs s s := by
  induction ks generalizing xs s with
  | nil =>
    rw [pre_nil, pre_nil, swap a b s (hs.resolve_left (by simp))]
  | cons k ks ih =>
    cases xs with
    | nil => simp [validLayout] at layout
    | cons x xs =>
      obtain ⟨head, tail⟩ := layout
      simp only [List.map_cons]
      rw [pre_cons, pre_cons]
      simp only [List.tail_cons, List.headD_cons]
      cases x with
      | nil =>
        have pos : 0 < k := head.resolve_right (by simp)
        rw [← toggle _ pos]
        apply congrArg (cube k)
        funext p
        simp only [flipHead, parity, Bool.false_bne]
        have step := ih xs (s ++ [p]) tail (Or.inr (by simp))
        simpa using step
      | cons bit word =>
        apply congrArg (cube k)
        funext p
        have eq (z : Bool) : ((!z) ^^ p) = !(z ^^ p) := by cases z <;> cases p <;> rfl
        rw [parity_flipHead _ (by simp), eq]
        have step := ih xs (s ++ [parity (bit :: word) ^^ p]) tail (Or.inr (by simp))
        simpa using step

theorem visible_flip_layout (a b : Rat) (ks : List Nat) (xs : List (List Bool))
    (ne : ks ≠ []) (layout : validLayout ks xs) :
    entry a b ks (xs.map flipHead) (xs.map flipHead) = entry b a ks xs xs := by
  rw [entry_pre, entry_pre]
  exact pre_flip_layout a b ks xs [] layout (.inl ne)

/-- Mass pairing for a complete readable block, including layouts with
other blocks entirely hidden. Empty physical blocks are excluded. -/
theorem full_block_reads_layout (a b : Rat) (ks : List Nat) (xs : List (List Bool))
    (j : Nat) (x : List Bool) (hk : ks[j]? = some 0) (hx : xs[j]? = some x)
    (hp : parity x = false) (layout : validLayout ks xs) :
    entry a b ks xs xs = a * a * entry 1 0 ks xs xs ∧
    entry a b ks (xs.map flipHead) (xs.map flipHead) = b * b * entry 1 0 ks xs xs := by
  have ne : ks ≠ [] := by
    intro e
    simp [e] at hk
  have xn := layout_visible ks xs j x layout hk hx
  refine ⟨full_block_even a b ks xs j x hk hx hp, ?_⟩
  rw [full_block_odd a b ks (xs.map flipHead) j (flipHead x) hk (by simp [hx])
    (by rw [parity_flipHead x xn, hp]; rfl),
    visible_flip_layout 0 1 ks xs ne layout]

theorem full_block_mass_layout (a b : Rat) (ks : List Nat) (j : Nat)
    (cs : List (List (List Bool))) (hk : ks[j]? = some 0)
    (even : ∀ xs ∈ cs, ∃ x, xs[j]? = some x ∧ parity x = false)
    (layouts : ∀ xs ∈ cs, validLayout ks xs) :
    sum cs (fun xs => entry a b ks xs xs) = a * a * trace 1 0 ks cs ∧
    sum cs (fun xs => entry a b ks (xs.map flipHead) (xs.map flipHead)) =
      b * b * trace 1 0 ks cs := by
  unfold trace
  rw [← sum_mul, ← sum_mul]
  constructor
  · apply sum_congr
    intro xs h
    obtain ⟨x, hx, hp⟩ := even xs h
    exact (full_block_reads_layout a b ks xs j x hk hx hp (layouts xs h)).1
  · apply sum_congr
    intro xs h
    obtain ⟨x, hx, hp⟩ := even xs h
    exact (full_block_reads_layout a b ks xs j x hk hx hp (layouts xs h)).2


/-- A wholly hidden two-bit block leaves the first block readable.
The unnormalized diagonal masses are 32/25 and 18/25; the total is 2. -/
theorem whole_hidden_example :
    validLayout [0,2] [[false],[]] ∧
    entry (4/5) (3/5) [0,2] [[false],[]] [[false],[]] = 32/25 ∧
    entry (4/5) (3/5) [0,2] [[true],[]] [[true],[]] = 18/25 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [validLayout]
  · decide +kernel
  · decide +kernel

/-- Pairing visible configurations is an involution, including the empty
visible words of wholly hidden blocks. -/
theorem flipHead_involution (xs : List (List Bool)) :
    (xs.map flipHead).map flipHead = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | nil => simp [flipHead, ih]
    | cons b w => simp [flipHead, ih]

end Universe.BlockStates
