/-
Il conteggio esatto della ridondanza, il taglio per due stati puri in
dimensione qualunque, e la parità rumorosa a marginali fissati.

Conteggio. I qubit sono gli indici `0 … Σ ns − 1`, divisi in blocchi di
lunghezze `ns`. Un frammento è una maschera sugli indici (`Mask`), cioè un
predicato di `Universe.BlockRecords` (`on`). `cut` taglia la maschera nei
blocchi; `hidden` e `visible` contano i bit nascosti e visibili di ogni
blocco e danno la disposizione di `Universe.BlockEffects`. La matrice
ridotta del frammento è scritta con ogni bit al suo posto (`weave`,
`reduced`) e coincide con `Universe.BlockStates.entry` (`reduced_entry`):
l'ampiezza dipende solo dalle parità. `reads_iff` dice quali frammenti
raggiungono l'errore `ε` contro ogni effetto, e `redundancy_count` conta le
famiglie disgiunte: `0` sotto la soglia, il numero dei blocchi dalla soglia
a `1/2` escluso, il numero dei qubit da `1/2` in poi.

Due stati puri. Per due vettori `u`, `v` di `ℚ(i)ⁿ` e un effetto `E`,
`two_state_upper` è il limite di Helstrom al quadrato e `two_state_cut`
dice che ogni guadagno razionale sotto il limite è raggiunto: l'effetto
`I/2 + μ (ν' |u⟩⟨u| − ν |v⟩⟨v|)` è razionale e non richiede una base
ortonormale del piano. `two_state_maximum` dice quando il limite è un
massimo.

Parità rumorosa. `fixed_marginal_parity` specializza
`Universe.DecoderRobustness.mixture_information` alle leggi di parità di tre
lettori con errore individuale fissato.
-/
import Universe.BlockEffects
import Universe.EffectsDimension
import Universe.DecoderRobustness

namespace Universe.RedundancyCount

section Count
open Universe.BlockRecords (apart containsBlock packing_bound universal_upper)
open Universe.BlockStates
open Universe.BlockEffects
open Universe.JointReaders (sum sum_cons sum_congr sum_mul sum_le sum_nonneg sq_nonneg le_of_sq)

/-! Frammenti come insiemi di indici. -/

/-- A fragment: a set of qubit indices. -/
abbrev Mask := Nat → Bool

/-- The fragment as an index predicate of `Universe.BlockRecords`. -/
def on (F : Mask) : BlockRecords.Fragment := fun i => F i = true

/-- Cut a mask on the indices `0 … Σ ns − 1` into one word per block. -/
def cut : List Nat → Mask → List (List Bool)
  | [], _ => []
  | n :: ns, F => (List.range n).map F :: cut ns (fun i => F (n + i))

/-- Hidden bits of each block. -/
def hidden (ns : List Nat) (F : Mask) : List Nat := (cut ns F).map (·.count false)

/-- Visible bits of each block. -/
def visible (ns : List Nat) (F : Mask) : List Nat := (cut ns F).map (·.count true)

/-- Block `j` as a fragment: the indices from `n₀ + … + n_{j−1}` on, `n_j` of them. -/
def block : List Nat → Nat → Mask
  | [], _, _ => false
  | n :: _, 0, i => decide (i < n)
  | n :: ns, j+1, i => decide (n ≤ i) && block ns j (i - n)

theorem block_lt (ns : List Nat) (j i : Nat) (h : block ns j i = true) :
    i < ns.sum ∧ j < ns.length := by
  induction ns generalizing j i with
  | nil => simp [block] at h
  | cons n ns ih =>
    cases j with
    | zero =>
      simp [block] at h
      simp
      omega
    | succ j =>
      simp [block] at h
      have := ih j (i - n) h.2
      simp
      omega

/-- Distinct blocks are disjoint. -/
theorem block_apart (ns : List Nat) (j k i : Nat) (hj : block ns j i = true)
    (hk : block ns k i = true) : j = k := by
  induction ns generalizing j k i with
  | nil => simp [block] at hj
  | cons n ns ih =>
    cases j with
    | zero =>
      cases k with
      | zero => rfl
      | succ k =>
        simp [block] at hj hk
        omega
    | succ j =>
      cases k with
      | zero =>
        simp [block] at hj hk
        omega
      | succ k =>
        simp [block] at hj hk
        rw [ih j k (i - n) hj.2 hk.2]

theorem block_nonempty (ns : List Nat) (sizes : ∀ n ∈ ns, 0 < n) (j : Nat)
    (lt : j < ns.length) : ∃ i, block ns j i = true := by
  induction ns generalizing j with
  | nil => simp at lt
  | cons n ns ih =>
    cases j with
    | zero => exact ⟨0, by simpa [block] using sizes n (by simp)⟩
    | succ j =>
      obtain ⟨i, hi⟩ := ih (fun k hk => sizes k (by simp [hk])) j (by simpa using lt)
      exact ⟨n + i, by simp [block, hi]⟩

theorem count_split (l : List Bool) : l.count true + l.count false = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp <;> omega

/-- A block has no hidden bit exactly when the fragment contains it. -/
theorem full_iff (ns : List Nat) (F : Mask) (j : Nat) :
    (hidden ns F)[j]? = some 0 ↔
      j < ns.length ∧ ∀ i, block ns j i = true → F i = true := by
  induction ns generalizing j F with
  | nil => simp [hidden, cut]
  | cons n ns ih =>
    cases j with
    | zero =>
      simp [hidden, cut, block, List.count_eq_zero]
    | succ j =>
      have h := ih (fun i => F (n + i)) j
      simp only [hidden] at h
      simp only [hidden, cut, List.map_cons, List.getElem?_cons_succ, List.length_cons]
      rw [h]
      constructor
      · rintro ⟨lt, all⟩
        refine ⟨by omega, ?_⟩
        intro i hi
        simp [block] at hi
        have := all (i - n) hi.2
        rwa [show n + (i - n) = i by omega] at this
      · rintro ⟨lt, all⟩
        refine ⟨by omega, ?_⟩
        intro i hi
        exact all (n + i) (by simp [block, hi])

/-- Blocks with at least one qubit give a physical layout. -/
theorem physical_cut (ns : List Nat) (F : Mask) (sizes : ∀ n ∈ ns, 0 < n) :
    physical (hidden ns F) (visible ns F) := by
  induction ns generalizing F with
  | nil => simp [hidden, visible, cut, physical]
  | cons n ns ih =>
    have c := count_split ((List.range n).map F)
    have p := sizes n (by simp)
    simp only [List.length_map, List.length_range] at c
    show (0 < ((List.range n).map F).count false ∨ 0 < ((List.range n).map F).count true) ∧
      physical (hidden ns fun i => F (n + i)) (visible ns fun i => F (n + i))
    refine ⟨by omega, ?_⟩
    exact ih (fun i => F (n + i)) (fun k hk => sizes k (by simp [hk]))

theorem hidden_ne (ns : List Nat) (F : Mask) (ne : ns ≠ []) : hidden ns F ≠ [] := by
  cases ns with
  | nil => contradiction
  | cons n ns => simp [hidden, cut]

/-! La matrice ridotta con ogni bit al suo posto. -/

/-- Rebuild a block word from its visible bits `x` and its hidden bits `h`:
position `i` takes the next visible bit if the mask is on, the next hidden
bit otherwise. -/
def weave : List Bool → List Bool → List Bool → List Bool
  | [], _, _ => []
  | true :: m, x, h => x.headD false :: weave m x.tail h
  | false :: m, x, h => h.headD false :: weave m x h.tail

/-- The bits of `z` at the positions where the mask has value `c`. -/
def pick (c : Bool) : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | b :: m, z :: zs => if b = c then z :: pick c m zs else pick c m zs

theorem pick_length (c : Bool) (m z : List Bool) (len : z.length = m.length) :
    (pick c m z).length = m.count c := by
  induction m generalizing z with
  | nil => rfl
  | cons b m ih =>
    cases z with
    | nil => simp at len
    | cons y z =>
      have := ih z (by simpa using len)
      by_cases e : b = c <;> simp [pick, e, this]

/-- Every word of the block is woven from its visible and its hidden part:
the sum over the pairs is the sum over the words. -/
theorem weave_pick (m z : List Bool) (len : z.length = m.length) :
    weave m (pick true m z) (pick false m z) = z := by
  induction m generalizing z with
  | nil => cases z <;> simp_all [weave]
  | cons b m ih =>
    cases z with
    | nil => simp at len
    | cons y z =>
      have := ih z (by simpa using len)
      cases b <;> simp [pick, weave, this]

theorem parity_weave (m x h : List Bool) (hx : x.length = m.count true)
    (hh : h.length = m.count false) : parity (weave m x h) = (parity x ^^ parity h) := by
  induction m generalizing x h with
  | nil =>
    simp at hx hh
    subst hx
    subst hh
    rfl
  | cons c m ih =>
    cases c with
    | true =>
      cases x with
      | nil => simp at hx
      | cons b x =>
        simp at hx hh
        simp [weave, parity, ih x h hx hh]
    | false =>
      cases h with
      | nil => simp at hh
      | cons b h =>
        simp at hx hh
        simp only [weave, parity, List.headD_cons, List.tail_cons, ih x h hx hh]
        cases b <;> cases parity x <;> cases parity h <;> rfl

/-- Weave every block. -/
def weaveAll : List (List Bool) → Config → Config → Config
  | [], _, _ => []
  | m :: ms, xs, hs => weave m (xs.headD []) (hs.headD []) :: weaveAll ms xs.tail hs.tail

theorem weaveAll_parity (ms : List (List Bool)) (xs hs : Config)
    (hx : xs.map List.length = ms.map (·.count true))
    (hh : hs.map List.length = ms.map (·.count false)) :
    (weaveAll ms xs hs).map parity = (glue xs hs).map parity := by
  induction ms generalizing xs hs with
  | nil => cases hs <;> simp_all [weaveAll, glue]
  | cons m ms ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases hs with
      | nil => simp at hh
      | cons h hs =>
        simp at hx hh
        simp [weaveAll, glue, parity_weave m x h hx.1 hh.1, parity_append, ih xs hs hx.2 hh.2]

/-- Amplitude of the block-parity state at the word whose bits inside the
fragment are `xs` and whose bits outside are `hs`, each at its own index. -/
def psi (a b : Rat) (ns : List Nat) (F : Mask) (xs hs : Config) : Rat :=
  amp a b (weaveAll (cut ns F) xs hs)

/-- The reduced matrix of the fragment: the partial trace over the bits
outside it. -/
def reduced (a b : Rat) (ns : List Nat) (F : Mask) (xs ys : Config) : Rat :=
  sumHidden (hidden ns F) (fun hs => psi a b ns F xs hs * psi a b ns F ys hs)

/-- The bridge: the reduced matrix of a set of indices is the reduced matrix
of its layout. -/
theorem reduced_entry (a b : Rat) (ns : List Nat) (F : Mask) (xs ys : Config)
    (hx : xs.map List.length = visible ns F) (hy : ys.map List.length = visible ns F) :
    reduced a b ns F xs ys = entry a b (hidden ns F) xs ys := by
  unfold reduced entry
  apply sumHidden_congr
  intro hs hl
  simp only [psi, amp]
  rw [weaveAll_parity _ xs hs hx hl, weaveAll_parity _ ys hs hy hl]

/-- Mass of the reduced state. -/
def mass (a b : Rat) (ns : List Nat) (F : Mask) : Rat :=
  sum (configs (visible ns F)) (fun x => reduced a b ns F x x)

/-- `Tr(M ρ_F)` for a weight on the visible configurations. -/
def answer (a b : Rat) (ns : List Nat) (F : Mask) (M : Weight) : Rat :=
  sum (configs (visible ns F)) (fun x =>
    sum (configs (visible ns F)) (fun y => M x y * reduced a b ns F x y))

/-- Sum of the two errors when `M` accepts the branch `(a, b)`. -/
def errorOf (a b : Rat) (ns : List Nat) (F : Mask) (M : Weight) : Rat :=
  (mass a b ns F - answer a b ns F M) + answer b a ns F M

theorem mass_trace (a b : Rat) (ns : List Nat) (F : Mask) :
    mass a b ns F = trace a b (hidden ns F) (configs (visible ns F)) := by
  unfold mass trace
  apply sum_congr
  intro x hx
  exact reduced_entry a b ns F x x (mem_configs _ x hx) (mem_configs _ x hx)

theorem answer_response (a b : Rat) (ns : List Nat) (F : Mask) (M : Weight) :
    answer a b ns F M = response a b (hidden ns F) M (configs (visible ns F)) := by
  unfold answer response
  apply sum_congr
  intro x hx
  apply sum_congr
  intro y hy
  rw [reduced_entry a b ns F x y (mem_configs _ x hx) (mem_configs _ y hy)]

theorem error_layout (a b : Rat) (ns : List Nat) (F : Mask) (M : Weight) :
    errorOf a b ns F M = errorSum a b (hidden ns F) M (configs (visible ns F)) := by
  unfold errorOf errorSum
  rw [mass_trace, answer_response, answer_response]

/-! Quali frammenti leggono il ramo. -/

/-- Some effect on the fragment has error at most `ε`: error sum at most
`2 ε` times the mass. The complement of an effect is an effect, so both
ways of naming the branches are covered. -/
def Reads (a b : Rat) (ns : List Nat) (ε : Rat) (F : Mask) : Prop :=
  ∃ M : Weight, Effect M (configs (visible ns F)) ∧
    errorOf a b ns F M ≤ 2 * ε * mass a b ns F

theorem zero_effect (cs : List Config) : Effect (fun _ _ => 0) cs := by
  intro w
  have z : quad (fun _ _ => 0) cs w = 0 := by
    unfold quad
    refine (sum_congr cs _ (fun _ => (0 : Rat)) ?_).trans (sum_zero cs)
    intro x _
    refine (sum_congr cs _ (fun _ => (0 : Rat)) ?_).trans (sum_zero cs)
    intro y _
    grind
  rw [z]
  exact ⟨Rat.le_refl, sum_nonneg _ _ fun x _ => sq_nonneg _⟩

theorem zero_response (c d : Rat) (ks : List Nat) (cs : List Config) :
    response c d ks (fun _ _ => 0) cs = 0 := by
  unfold response
  refine (sum_congr cs _ (fun _ => (0 : Rat)) ?_).trans (sum_zero cs)
  intro x _
  refine (sum_congr cs _ (fun _ => (0 : Rat)) ?_).trans (sum_zero cs)
  intro y _
  grind

/-- At error `1/2` or more every fragment reads: always answer the same
branch. No hypothesis on the amplitudes or the blocks. -/
theorem reads_half (a b ε : Rat) (ns : List Nat) (F : Mask) (half : 1 ≤ 2 * ε) :
    Reads a b ns ε F := by
  refine ⟨fun _ _ => 0, zero_effect _, ?_⟩
  rw [error_layout, mass_trace]
  unfold errorSum
  have b0 := response_bounds a b (hidden ns F) _ (configs (visible ns F)) (zero_effect _)
  rw [zero_response] at b0
  rw [zero_response, zero_response]
  have := Rat.mul_nonneg (show 0 ≤ 2 * ε - 1 by grind) b0.2
  grind

/-- Below `1/2`, a fragment reaches error `ε` exactly when `ε` is at or
above the threshold `b² / (a² + b²)` and the fragment contains a whole
block. A fragment missing a bit of every block is blind to every effect. -/
theorem reads_iff (a b ε : Rat) (ns : List Nat) (F : Mask) (ne : ns ≠ [])
    (sizes : ∀ n ∈ ns, 0 < n) (ord : b * b ≤ a * a) (pos : 0 < a * a + b * b)
    (half : 2 * ε < 1) :
    Reads a b ns ε F ↔
      b * b ≤ ε * (a * a + b * b) ∧
        ∃ j, j < ns.length ∧ ∀ i, block ns j i = true → F i = true := by
  have ph := physical_cut ns F sizes
  have hne := hidden_ne ns F ne
  unfold Reads
  simp only [error_layout, mass_trace]
  rcases layout_dichotomy (hidden ns F) with ⟨j, hj⟩ | blind
  · rw [block_threshold a b ε _ _ j ph hj ord]
    constructor
    · intro le
      exact ⟨le, j, (full_iff ns F j).mp hj⟩
    · exact fun h => h.1
  · constructor
    · rintro ⟨M, _, le⟩
      rw [blind_fragment a b _ hne blind M] at le
      obtain ⟨tot, _⟩ := optimal_reading a b _ _ hne ph ord
      rw [tot] at le
      have T := mass_pos (hidden ns F) (visible ns F)
      have := Rat.mul_pos (Rat.mul_pos pos (show 0 < trace 1 0 (hidden ns F)
        (configs (visible ns F)) by grind)) (show 0 < 1 - 2 * ε by grind)
      grind
    · rintro ⟨_, j, lt, all⟩
      have z := (full_iff ns F j).mpr ⟨lt, all⟩
      exact absurd (blind 0 (List.mem_of_getElem? z)) (by omega)

/-- Below the threshold no fragment reads, the whole environment included. -/
theorem below_threshold (a b ε : Rat) (ns : List Nat) (F : Mask) (ne : ns ≠ [])
    (sizes : ∀ n ∈ ns, 0 < n) (ord : b * b ≤ a * a) (lt : ε * (a * a + b * b) < b * b) :
    ¬ Reads a b ns ε F := by
  have na := sq_nonneg a
  have nb := sq_nonneg b
  have pos : 0 < a * a + b * b := by
    apply Rat.not_le.mp
    intro le
    have z : a * a + b * b = 0 := by grind
    rw [z, Rat.mul_zero] at lt
    grind
  have half : 2 * ε < 1 := by
    apply Rat.not_le.mp
    intro le
    have := Rat.mul_nonneg (show 0 ≤ 2 * ε - 1 by grind) (show 0 ≤ a * a + b * b by grind)
    grind
  intro h
  have := ((reads_iff a b ε ns F ne sizes ord pos half).mp h).1
  grind

/-! Il conteggio. -/

/-- Pairwise disjoint nonempty fragments of the `Σ ns` qubits, each reaching
error `ε`. -/
def Family (a b : Rat) (ns : List Nat) (ε : Rat) (fs : List Mask) : Prop :=
  fs.Pairwise (fun F G => apart (on F) (on G)) ∧
    ∀ F ∈ fs, (∃ i, i < ns.sum ∧ F i = true) ∧ Reads a b ns ε F

/-- `R(ε) = r`: some family has `r` members and none has more. -/
def Count (a b : Rat) (ns : List Nat) (ε : Rat) (r : Nat) : Prop :=
  (∃ fs, Family a b ns ε fs ∧ fs.length = r) ∧
    ∀ fs, Family a b ns ε fs → fs.length ≤ r

theorem count_unique (a b : Rat) (ns : List Nat) (ε : Rat) (r s : Nat)
    (hr : Count a b ns ε r) (hs : Count a b ns ε s) : r = s := by
  obtain ⟨⟨fr, far, lr⟩, ur⟩ := hr
  obtain ⟨⟨fs, fas, ls⟩, us⟩ := hs
  have := ur fs fas
  have := us fr far
  omega

/-- The exact redundancy count of the block-parity family with rational
amplitudes `b² ≤ a²` and blocks of lengths `ns`. Below the threshold
`b² / (a² + b²)` it is zero; from the threshold up to `1/2` excluded it is
the number of blocks; from `1/2` on it is the number of qubits. -/
theorem redundancy_count (a b ε : Rat) (ns : List Nat) (ne : ns ≠ [])
    (sizes : ∀ n ∈ ns, 0 < n) (ord : b * b ≤ a * a) :
    (ε * (a * a + b * b) < b * b → Count a b ns ε 0) ∧
    (b * b ≤ ε * (a * a + b * b) → 2 * ε < 1 → 0 < a * a + b * b →
      Count a b ns ε ns.length) ∧
    (1 ≤ 2 * ε → Count a b ns ε ns.sum) := by
  refine ⟨?_, ?_, ?_⟩
  · intro lt
    refine ⟨⟨[], ⟨List.Pairwise.nil, by simp⟩, rfl⟩, ?_⟩
    rintro fs ⟨_, all⟩
    cases fs with
    | nil => simp
    | cons F fs =>
      exact absurd (all F (by simp)).2 (below_threshold a b ε ns F ne sizes ord lt)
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
        (reads_iff a b ε ns _ ne sizes ord pos half).mpr ⟨le, j, lt, fun _ h => h⟩⟩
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
            (reads_iff a b ε ns F ne sizes ord pos half).mp (all F hF).2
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
      exact ⟨⟨k, List.mem_range.mp hk, by simp⟩, reads_half a b ε ns _ half⟩
    · rintro fs ⟨hd, all⟩
      have h := universal_upper ns.sum (fs.map on) (List.pairwise_map.mpr hd)
        (by
          intro G hG
          obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hG
          exact (all F hF).1)
      simpa using h

/-- Blocks `(2, 2, 1)` with `(a, b) = (4/5, 3/5)`: the threshold is `9/25`.
`R(8/25) = 0`, `R(9/25) = 3`, `R(1/2) = 5`. -/
theorem count_point :
    Count (4/5) (3/5) [2, 2, 1] (8/25) 0 ∧
    Count (4/5) (3/5) [2, 2, 1] (9/25) 3 ∧
    Count (4/5) (3/5) [2, 2, 1] (1/2) 5 := by
  have h (ε : Rat) := redundancy_count (4/5) (3/5) ε [2, 2, 1] (by simp) (by decide)
    (by decide +kernel)
  exact ⟨(h (8/25)).1 (by decide +kernel),
    (h (9/25)).2.1 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    (h (1/2)).2.2 (by decide +kernel)⟩

end Count

section TwoStates
open Universe.Ring Universe.RationalRecovery Universe.Recoverability Universe.EffectsDimension
open Universe.VisibilityBounds (Matrix act)
open Universe.LocalRecovery (normSq normSq_nonneg)
open Universe.JointReaders (cauchy sq_nonneg le_of_sq)
open Universe.BlockEffects (form2 two_state_bound)

variable {n : Nat}

/-! Due stati puri in dimensione qualunque. -/

/-- `s u + t v`. -/
def comb2 (s t : Gauss) (u v : Col n) : Col n := fun i => s * u i + t * v i

theorem inner_comb_right (x u v : Col n) (s t : Gauss) :
    inner x (comb2 s t u v) = s * inner x u + t * inner x v := by
  unfold comb2
  rw [inner_add, inner_smul, inner_smul]

theorem inner_comb_left (x u v : Col n) (s t : Gauss) :
    inner (comb2 s t u v) x = s.conj * inner u x + t.conj * inner v x := by
  rw [symm, inner_comb_right, symm x u, symm x v]
  ext <;> simp [Gauss.conj] <;> grind

/-- The squared norm on the plane of `u` and `v` is the form of their Gram
matrix. -/
theorem norm_comb (u v : Col n) (s t : Gauss) :
    norm (comb2 s t u v) = form2 (norm u) (norm v) (inner u v) s t := by
  unfold norm
  rw [inner_comb_left, inner_comb_right, inner_comb_right, symm v u]
  simp [form2, Gauss.normSq, Gauss.conj]
  grind

theorem act_comb (E : Matrix n) (u v : Col n) (s t : Gauss) :
    act E (comb2 s t u v) = comb2 s t (act E u) (act E v) := by
  funext i
  simp only [act_eq, comb2]
  rw [← total_mul, ← total_mul, ← total_add]
  apply total_congr
  intro j _
  ext <;> simp <;> grind

/-- The off-diagonal entry of the compression of `E` to `u`, `v`: for a
Hermitian `E` it is `⟨u, E v⟩`. -/
def cross (E : Matrix n) (u v : Col n) : Gauss :=
  ⟨((inner u (act E v)).re + (inner v (act E u)).re) / 2,
   ((inner u (act E v)).im - (inner v (act E u)).im) / 2⟩

/-- Sesquilinearity: on the plane of `u` and `v` the form of `E` is the form
of its compression. -/
theorem quad_comb (E : Matrix n) (u v : Col n) (s t : Gauss) :
    quad E (comb2 s t u v) = form2 (quad E u) (quad E v) (cross E u v) s t := by
  unfold quad
  rw [act_comb, inner_comb_left, inner_comb_right, inner_comb_right]
  simp [form2, cross, Gauss.normSq, Gauss.conj]
  grind

/-- `ν ν' − |⟨u, v⟩|²`, that is `ν ν' (1 − V²)`. -/
def gap (u v : Col n) : Rat := norm u * norm v - normSq (inner u v)

/-- `ν ν'` times the difference of the two normalized responses. -/
def gain2 (E : Matrix n) (u v : Col n) : Rat := quad E u * norm v - quad E v * norm u

/-- Every effect in every dimension: the squared Helstrom bound, for
unit vectors `(p − q)² ≤ 1 − V²`. -/
theorem two_state_upper (E : Matrix n) (hE : Valid E) (u v : Col n) :
    gain2 E u v * gain2 E u v ≤ norm u * norm v * gap u v := by
  unfold gain2 gap
  apply two_state_bound (norm u) (norm v) (quad E u) (quad E v) (cross E u v) (inner u v)
  intro s t
  rw [← quad_comb, ← norm_comb]
  exact hE.2 _

theorem inner_self_im (w : Col n) : (inner w w).im = 0 := by
  have h := congrArg Gauss.im (symm w w)
  simp [Gauss.conj] at h
  grind

theorem normSq_symm (u v : Col n) : normSq (inner v u) = normSq (inner u v) := by
  rw [symm v u]
  simp [normSq, Gauss.conj]
  grind

theorem cauchy_norm (x y : Col n) : normSq (inner x y) ≤ norm x * norm y := cauchy x y

/-- A ray cannot tell `u` from `v` better than the gap allows. -/
theorem ray_gap (u v z : Col n) :
    (norm v * normSq (inner u z) - norm u * normSq (inner v z)) *
      (norm v * normSq (inner u z) - norm u * normSq (inner v z)) ≤
    norm z * norm z * (norm u * norm v * gap u v) := by
  have N0 := norm_nonneg z
  have P0 := normSq_nonneg (inner u z)
  have Q0 := normSq_nonneg (inner v z)
  have cu := cauchy_norm u z
  have cv := cauchy_norm v z
  rcases Classical.em (0 < norm z) with pos | zero
  · have b := two_state_bound (norm z * norm u) (norm z * norm v) (normSq (inner u z))
      (normSq (inner v z)) (inner u z * (inner v z).conj)
      ⟨norm z * (inner u v).re, norm z * (inner u v).im⟩ (by
        intro s t
        have c := cauchy_norm (comb2 s t u v) z
        rw [inner_comb_left, norm_comb] at c
        have e1 : form2 (normSq (inner u z)) (normSq (inner v z))
            (inner u z * (inner v z).conj) s t =
            normSq (s.conj * inner u z + t.conj * inner v z) := by
          simp [form2, normSq, Gauss.normSq, Gauss.conj]
          grind
        have e2 : form2 (norm z * norm u) (norm z * norm v)
            ⟨norm z * (inner u v).re, norm z * (inner u v).im⟩ s t =
            form2 (norm u) (norm v) (inner u v) s t * norm z := by
          simp [form2, Gauss.normSq, Gauss.conj]
          grind
        rw [e1, e2]
        exact ⟨normSq_nonneg _, c⟩)
    have e3 : Gauss.normSq ⟨norm z * (inner u v).re, norm z * (inner u v).im⟩ =
        norm z * norm z * normSq (inner u v) := by
      simp [normSq]
      grind
    rw [e3] at b
    unfold gap
    apply Rat.not_lt.mp
    intro lt
    have := Rat.mul_pos (Rat.mul_pos pos pos) (show 0 <
      (norm v * normSq (inner u z) - norm u * normSq (inner v z)) *
        (norm v * normSq (inner u z) - norm u * normSq (inner v z)) -
      norm z * norm z * (norm u * norm v * (norm u * norm v - normSq (inner u v))) by grind)
    grind
  · have z0 : norm z = 0 := by grind
    rw [z0, Rat.mul_zero] at cu cv
    have p : normSq (inner u z) = 0 := by grind
    have q : normSq (inner v z) = 0 := by grind
    rw [p, q, z0]
    grind


/-- The effect `I/2 + μ (ν' |u⟩⟨u| − ν |v⟩⟨v|)`. It is rational for every
rational `μ`: no orthonormal basis of the plane is needed. -/
def helstrom (μ : Rat) (u v : Col n) : Matrix n :=
  add (smul (1 / 2) one)
    (add (smul (μ * norm v) (proj u)) (smul (-(μ * norm u)) (proj v)))

theorem quad_helstrom (μ : Rat) (u v z : Col n) :
    quad (helstrom μ u v) z = 1 / 2 * norm z +
      μ * (norm v * normSq (inner u z) - norm u * normSq (inner v z)) := by
  have o : quad (one : Matrix n) z = norm z := by
    unfold quad
    rw [act_one]
    rfl
  unfold helstrom
  rw [quad_add, quad_add, quad_smul, quad_smul, quad_smul, quad_proj, quad_proj, o]
  grind

/-- It is an effect as soon as `4 μ² ν ν' (ν ν' − |g|²) ≤ 1`. -/
theorem helstrom_valid (μ : Rat) (u v : Col n)
    (h : 4 * (μ * μ) * (norm u * norm v * gap u v) ≤ 1) : Valid (helstrom μ u v) := by
  refine ⟨herm_add (herm_smul _ herm_one)
    (herm_add (herm_smul _ (herm_proj u)) (herm_smul _ (herm_proj v))), fun z => ?_⟩
  rw [quad_helstrom]
  have r := ray_gap u v z
  have N0 := norm_nonneg z
  have m1 := Rat.mul_nonneg (sq_nonneg μ) (show 0 ≤ norm z * norm z * (norm u * norm v * gap u v) -
    (norm v * normSq (inner u z) - norm u * normSq (inner v z)) *
      (norm v * normSq (inner u z) - norm u * normSq (inner v z)) by grind)
  have m2 := Rat.mul_nonneg (sq_nonneg (norm z))
    (show 0 ≤ 1 - 4 * (μ * μ) * (norm u * norm v * gap u v) by grind)
  have a1 := le_of_sq
    (a := 2 * (μ * (norm v * normSq (inner u z) - norm u * normSq (inner v z))))
    (b := norm z) N0 (by grind)
  have a2 := le_of_sq
    (a := -(2 * (μ * (norm v * normSq (inner u z) - norm u * normSq (inner v z)))))
    (b := norm z) N0 (by grind)
  constructor <;> grind

/-- Its gain is `2 μ ν ν' (ν ν' − |g|²)`. -/
theorem helstrom_gain (μ : Rat) (u v : Col n) :
    gain2 (helstrom μ u v) u v = 2 * μ * (norm u * norm v * gap u v) := by
  have su : normSq (inner u u) = norm u * norm u := by
    have := inner_self_im u
    simp [normSq, norm, this]
    grind
  have sv : normSq (inner v v) = norm v * norm v := by
    have := inner_self_im v
    simp [normSq, norm, this]
    grind
  unfold gain2 gap
  rw [quad_helstrom, quad_helstrom, su, sv, normSq_symm u v]
  grind

/-- The cut for two pure states in any dimension. A rational `t ≥ 0` is a
reachable difference of the normalized responses exactly when
`t² ≤ 1 − V²`, written without division. -/
theorem two_state_cut (u v : Col n) (t : Rat) (ht : 0 ≤ t) (hu : 0 < norm u)
    (hv : 0 < norm v) :
    (∃ E : Matrix n, Valid E ∧ t * (norm u * norm v) ≤ gain2 E u v) ↔
      t * t * (norm u * norm v) ≤ gap u v := by
  have nn := Rat.mul_pos hu hv
  constructor
  · rintro ⟨E, hE, le⟩
    have up := two_state_upper E hE u v
    have m := Rat.mul_nonneg (show 0 ≤ gain2 E u v - t * (norm u * norm v) by grind)
      (show 0 ≤ gain2 E u v + t * (norm u * norm v) by
        have := Rat.mul_nonneg ht (Rat.le_of_lt nn)
        grind)
    apply Rat.not_lt.mp
    intro lt
    have := Rat.mul_pos nn (show 0 < t * t * (norm u * norm v) - gap u v by grind)
    grind
  · intro le
    rcases Classical.em (0 < gap u v) with pos | nonpos
    · obtain ⟨μ, hμ⟩ : ∃ μ : Rat, μ * (2 * gap u v) = t :=
        ⟨t / (2 * gap u v), Rat.div_mul_cancel (by grind)⟩
      have tt : t * t = 4 * (μ * μ) * (gap u v * gap u v) := by
        rw [← hμ]
        grind
      rw [tt] at le
      refine ⟨helstrom μ u v, helstrom_valid μ u v ?_, ?_⟩
      · apply Rat.not_lt.mp
        intro lt
        have := Rat.mul_pos pos
          (show 0 < 4 * (μ * μ) * (norm u * norm v * gap u v) - 1 by grind)
        grind
      · rw [helstrom_gain, ← hμ]
        grind
    · have t0 : t = 0 := by
        apply Rat.le_antisymm _ ht
        apply Rat.not_lt.mp
        intro n0
        have := Rat.mul_pos (Rat.mul_pos n0 n0) nn
        grind
      refine ⟨EffectsDimension.zero, zero_valid, ?_⟩
      unfold gain2
      rw [quad_zero, quad_zero, t0]
      grind

/-- The same cut in the error: `ε ≤ 1/2` is reached by some effect exactly
when `V² ≤ 4 ε (1 − ε)`. -/
theorem two_state_threshold (u v : Col n) (ε : Rat) (half : 2 * ε ≤ 1) (hu : 0 < norm u)
    (hv : 0 < norm v) :
    (∃ E : Matrix n, Valid E ∧ (1 - 2 * ε) * (norm u * norm v) ≤ gain2 E u v) ↔
      normSq (inner u v) ≤ 4 * ε * (1 - ε) * (norm u * norm v) := by
  rw [two_state_cut u v (1 - 2 * ε) (by grind) hu hv]
  unfold gap
  constructor <;> intro h <;> grind

/-- The cut has a greatest element exactly when `ν ν' (ν ν' − |g|²)` is a
rational square. Otherwise every effect can be improved. -/
theorem two_state_maximum (u v : Col n) (hu : 0 < norm u) (hv : 0 < norm v) :
    (∃ E : Matrix n, Valid E ∧ gain2 E u v * gain2 E u v = norm u * norm v * gap u v) ↔
      ∃ s : Rat, s * s = norm u * norm v * gap u v := by
  have nn := Rat.mul_pos hu hv
  constructor
  · rintro ⟨E, _, e⟩
    exact ⟨gain2 E u v, e⟩
  · rintro ⟨s, hs⟩
    have abs : ∃ r : Rat, 0 ≤ r ∧ r * r = s * s := by
      rcases (Rat.le_total : 0 ≤ s ∨ s ≤ 0) with h | h
      · exact ⟨s, h, rfl⟩
      · exact ⟨-s, by grind, by grind⟩
    obtain ⟨r, r0, rr⟩ := abs
    obtain ⟨t, ht⟩ : ∃ t : Rat, t * (norm u * norm v) = r :=
      ⟨r / (norm u * norm v), Rat.div_mul_cancel (by grind)⟩
    have t0 : 0 ≤ t := by
      apply Rat.not_lt.mp
      intro neg
      have := Rat.mul_pos (show 0 < -t by grind) nn
      grind
    obtain ⟨E, hE, le⟩ := (two_state_cut u v t t0 hu hv).mpr (by
      apply Rat.not_lt.mp
      intro lt
      have := Rat.mul_pos nn (show 0 < t * t * (norm u * norm v) - gap u v by grind)
      have : r * r = t * t * (norm u * norm v) * (norm u * norm v) := by
        rw [← ht]
        grind
      grind)
    have up := two_state_upper E hE u v
    rw [ht] at le
    have g := le_of_sq (a := gain2 E u v) (b := r) r0 (by grind)
    exact ⟨E, hE, by
      have : gain2 E u v = r := by grind
      grind⟩

/-- Two qubits, `|00⟩` against `|00⟩ + |11⟩` (not normalized): `V² = 1/2`.
Error `3/20` is reached, error `7/50` is not, and no effect on the two
qubits reaches the irrational threshold. -/
theorem bell_point :
    let u : Col 4 := basis 0
    let v : Col 4 := fun i => basis 0 i + basis 3 i
    (∃ E : Matrix 4, Valid E ∧ (1 - 2 * (3/20)) * (norm u * norm v) ≤ gain2 E u v) ∧
    (¬ ∃ E : Matrix 4, Valid E ∧ (1 - 2 * (7/50)) * (norm u * norm v) ≤ gain2 E u v) ∧
    ¬ ∃ E : Matrix 4, Valid E ∧ gain2 E u v * gain2 E u v = norm u * norm v * gap u v := by
  intro u v
  have nu : norm u = 1 := by decide +kernel
  have nv : norm v = 2 := by decide +kernel
  have g : normSq (inner u v) = 1 := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · rw [two_state_threshold u v _ (by decide +kernel) (by rw [nu]; decide +kernel)
      (by rw [nv]; decide +kernel), nu, nv, g]
    decide +kernel
  · rw [two_state_threshold u v _ (by decide +kernel) (by rw [nu]; decide +kernel)
      (by rw [nv]; decide +kernel), nu, nv, g]
    decide +kernel
  · rw [two_state_maximum u v (by rw [nu]; decide +kernel) (by rw [nv]; decide +kernel)]
    rintro ⟨s, hs⟩
    unfold gap at hs
    rw [nu, nv, g] at hs
    exact VisibilityCut.irrational s (by rw [hs]; decide +kernel)

end TwoStates

section NoisyParity
open Universe.JointReaders (sum sum_cons sum_congr sum_mul sum_nonneg sq_nonneg)
open Universe.ObserverInformation (bias energy information bias_weight)
open Universe.DecoderRobustness

/-! La parità rumorosa a marginali fissati. -/

abbrev Triple := Bool × Bool × Bool

def triples : List Triple :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

/-- The joint parity of the three readers. -/
def par (x : Triple) : Bool := x.1 ^^ (x.2.1 ^^ x.2.2)

/-- The bit of reader `i`; readers beyond the third copy the third. -/
def bit (i : Nat) (x : Triple) : Bool :=
  match i with
  | 0 => x.1
  | 1 => x.2.1
  | _ => x.2.2

/-- The law of the branch with label `l` at individual error `a`: mass
`1 − 3a/2` on the word `l l l` and `a/2` on each other word of parity `l`.
The two laws have disjoint supports. -/
def base (a : Rat) (l : Bool) (x : Triple) : Rat :=
  if par x = l then (if x = (l, l, l) then 1 - 3 * a / 2 else a / 2) else 0

theorem base_nonneg (a : Rat) (a0 : 0 ≤ a) (a1 : 3 * a ≤ 2) (l : Bool) (x : Triple) :
    0 ≤ base a l x := by
  unfold base
  split
  · split <;> grind
  · exact Rat.le_refl

theorem base_sum (a : Rat) (l : Bool) : sum triples (base a l) = 1 := by
  cases l <;> simp [sum, triples, base, par] <;> grind

theorem base_disjoint (a : Rat) (x : Triple) : base a false x * base a true x = 0 := by
  unfold base
  cases par x <;> simp

/-- Each reader alone errs with probability `a` on the base laws. -/
theorem base_single (a : Rat) (i : Nat) :
    wrongMass triples (base a false) (base a true) (bit i) = 2 * a := by
  match i with
  | 0 => simp [wrongMass, sum, triples, base, par, bit]; grind
  | 1 => simp [wrongMass, sum, triples, base, par, bit]; grind
  | n + 2 => simp [wrongMass, sum, triples, base, par, bit]; grind

/-- The joint parity never errs on the base laws. -/
theorem base_parity (a : Rat) : wrongMass triples (base a false) (base a true) par = 0 := by
  simp [wrongMass, sum, triples, base, par]
  grind

theorem energy_disjoint (p q : Rat) (hp : 0 ≤ p) (hq : 0 ≤ q) (d : p * q = 0) :
    energy p q = p + q := by
  have w := bias_weight p q hp hq
  unfold energy
  rcases Rat.mul_eq_zero.mp d with z | z
  · subst z
    have : (0 + q) * (bias 0 q * bias 0 q) = ((0 + q) * bias 0 q) * bias 0 q := by grind
    rw [this, w]
    grind
  · subst z
    have : (p + 0) * (bias p 0 * bias p 0) = ((p + 0) * bias p 0) * bias p 0 := by grind
    rw [this, w]
    grind

/-- Normalized laws with disjoint supports carry the whole bit. -/
theorem disjoint_information {X : Type} (xs : List X) (P Q : X → Rat)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x) (nP : sum xs P = 1) (nQ : sum xs Q = 1)
    (d : ∀ x ∈ xs, P x * Q x = 0) : information xs P Q = 1 := by
  unfold information
  rw [sum_congr _ _ (fun x => P x + Q x)
    (fun x hx => energy_disjoint (P x) (Q x) (hp x) (hq x) (d x hx)),
    Universe.FiniteIdentifiability.sum_add, nP, nQ]
  decide +kernel

/-- The noisy parity family. Mix the two parity laws of individual error `a`
with weight `δ`. Both laws stay normalized and nonnegative; each reader alone
errs with probability `δ + (1 − 2δ) a`; the joint parity errs with
probability `δ`, and for `δ ≤ 1/2` no decoder does better; the information is
exactly `(1 − 2δ)²`. Wrong masses are twice the errors. -/
theorem noisy_parity (a δ : Rat) (a0 : 0 ≤ a) (a1 : 3 * a ≤ 2) (d0 : 0 ≤ δ) (d1 : δ ≤ 1) :
    let P := fun x => mix δ (base a false x) (base a true x)
    let Q := fun x => mix δ (base a true x) (base a false x)
    sum triples P = 1 ∧ sum triples Q = 1 ∧ (∀ x, 0 ≤ P x ∧ 0 ≤ Q x) ∧
    (∀ i, wrongMass triples P Q (bit i) = 2 * (δ + (1 - 2 * δ) * a)) ∧
    wrongMass triples P Q par = 2 * δ ∧
    (2 * δ ≤ 1 → ∀ d : Triple → Bool, 2 * δ ≤ wrongMass triples P Q d) ∧
    information triples P Q = (1 - 2 * δ) * (1 - 2 * δ) := by
  intro P Q
  have n0 := base_sum a false
  have n1 := base_sum a true
  have p0 := base_nonneg a a0 a1 false
  have p1 := base_nonneg a a0 a1 true
  refine ⟨mix_normalized _ _ _ δ n0 n1, mix_normalized _ _ _ δ n1 n0, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨mix_nonneg δ _ _ d0 d1 (p0 x) (p1 x), mix_nonneg δ _ _ d0 d1 (p1 x) (p0 x)⟩
  · intro i
    rw [mixture_wrong _ _ _ _ δ n0 n1, base_single]
    grind
  · rw [mixture_wrong _ _ _ _ δ n0 n1, base_parity]
    grind
  · intro half d
    rw [mixture_wrong _ _ _ d δ n0 n1]
    have w : 0 ≤ wrongMass triples (base a false) (base a true) d := by
      unfold wrongMass
      apply sum_nonneg
      intro x _
      split
      · exact p0 x
      · exact p1 x
    have := Rat.mul_nonneg (show 0 ≤ 1 - 2 * δ by grind) w
    grind
  · rw [mixture_information _ _ _ δ d0 d1 p0 p1,
      disjoint_information _ _ _ p0 p1 n0 n1 (fun x _ => base_disjoint a x)]
    grind

/-- Fixed marginals. For `0 ≤ δ ≤ e ≤ 1/2` there is a base error `a` such
that every reader alone errs with probability exactly `e`, whatever `δ`,
while the joint parity errs with probability `δ`, which is optimal, and the
information is `(1 − 2δ)²`. At the endpoints: `δ = 0` gives a perfect joint
decoder and one whole bit; `δ = e = 1/2` gives no information. -/
theorem fixed_marginal_parity (e δ : Rat) (d0 : 0 ≤ δ) (de : δ ≤ e) (half : 2 * e ≤ 1) :
    ∃ a : Rat, 0 ≤ a ∧ 2 * a ≤ 1 ∧ (1 - 2 * δ) * a = e - δ ∧
      let P := fun x => mix δ (base a false x) (base a true x)
      let Q := fun x => mix δ (base a true x) (base a false x)
      sum triples P = 1 ∧ sum triples Q = 1 ∧ (∀ x, 0 ≤ P x ∧ 0 ≤ Q x) ∧
      (∀ i, wrongMass triples P Q (bit i) = 2 * e) ∧
      wrongMass triples P Q par = 2 * δ ∧
      (∀ d : Triple → Bool, 2 * δ ≤ wrongMass triples P Q d) ∧
      information triples P Q = (1 - 2 * δ) * (1 - 2 * δ) := by
  have ex : ∃ a : Rat, 0 ≤ a ∧ 2 * a ≤ 1 ∧ (1 - 2 * δ) * a = e - δ := by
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
  obtain ⟨a, a0, a1, ha⟩ := ex
  obtain ⟨nP, nQ, nn, single, joint, best, info⟩ :=
    noisy_parity a δ a0 (by grind) d0 (by grind)
  refine ⟨a, a0, a1, ha, nP, nQ, nn, ?_, joint, best (by grind), info⟩
  intro i
  rw [single i]
  grind

end NoisyParity

end Universe.RedundancyCount
