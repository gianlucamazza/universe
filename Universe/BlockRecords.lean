/-
Spettro della ridondanza: gli ingredienti combinatori e algebrici.

I registri sono divisi in blocchi e l'etichetta del ramo è la parità comune
di ogni blocco. `packing_bound` limita il numero di frammenti disgiunti che
contengono un blocco intero; `spectrum` costruisce, per ogni `1 ≤ r ≤ m`,
una partizione di `m` registri in `r` blocchi con esattamente `r` frammenti
disgiunti autorizzati. `hidden_pair` e `blind` sono l'identità che rende
uguali le tracce parziali dei due rami quando manca un bit per blocco.
`optimal` è il limite `2b²` sul doppio dell'errore di un effetto.
Il legame fra queste identità e lo stato di m qubit è nella nota
`researches/spettro-ridondanza.md`, non in questo file.
-/
import Universe.Ring

namespace Universe.BlockRecords

/-- A fragment is a predicate on physical register indices. -/
abbrev Fragment := Nat → Prop

def apart (F G : Fragment) : Prop := ∀ i, F i → G i → False

def containsBlock (B : Nat → Fragment) (ids : List Nat) (F : Fragment) : Prop :=
  ∃ j ∈ ids, ∀ i, B j i → F i

/-- Removing a used block leaves all remaining fragments authorized. -/
theorem packing_bound (B : Nat → Fragment) (ids : List Nat)
    (nonempty : ∀ j ∈ ids, ∃ i, B j i) (fs : List Fragment)
    (disj : fs.Pairwise apart) (auth : ∀ F ∈ fs, containsBlock B ids F) :
    fs.length ≤ ids.length := by
  induction fs generalizing ids with
  | nil => simp
  | cons F fs ih =>
    obtain ⟨j,hj,hF⟩ := auth F (by simp)
    obtain ⟨i,hi⟩ := nonempty j hj
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp disj
    have h := ih (ids.erase j) (fun k hk => nonempty k (List.mem_of_mem_erase hk)) ht
      (by
        intro G hG
        obtain ⟨k,hk,hsub⟩ := auth G (by simp [hG])
        have ne : k ≠ j := by
          intro e
          subst k
          exact hd G hG i (hF i hi) (hsub i hi)
        exact ⟨k, (List.mem_erase_of_ne ne).mpr hk, hsub⟩)
    rw [List.length_erase_of_mem hj] at h
    have pos : 0 < ids.length := List.length_pos_of_mem hj
    simp only [List.length_cons]
    omega

/-- One large block and r-1 singleton blocks, on exactly m registers. -/
def blocks (m r j : Nat) : Fragment := fun i => i < m ∧ min i (r-1) = j

theorem spectrum (m r : Nat) (pos : 0 < r) (le : r ≤ m) :
    let B := blocks m r
    let ids := List.range r
    (∀ i, i < m ↔ ∃ j ∈ ids, B j i) ∧
    (∃ fs : List Fragment, fs.length = r ∧ fs.Pairwise apart ∧
      ∀ F ∈ fs, containsBlock B ids F) ∧
    (∀ fs : List Fragment, fs.Pairwise apart →
      (∀ F ∈ fs, containsBlock B ids F) → fs.length ≤ r) := by
  intro B ids
  refine ⟨?_, ?_, ?_⟩
  · intro i
    constructor
    · intro hi
      exact ⟨min i (r-1), List.mem_range.mpr (by omega), hi, rfl⟩
    · rintro ⟨j,_,hj⟩
      exact hj.1
  · refine ⟨ids.map B, by simp [ids], List.pairwise_map.mpr ?_, ?_⟩
    · apply (List.nodup_iff_pairwise_ne.mp (List.nodup_range (n:=r))).imp
      intro j k ne i hj hk
      exact ne (hj.2.symm.trans hk.2)
    · intro F hF
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hF
      exact ⟨j,hj,fun _ h => h⟩
  · intro fs hd ha
    have h := packing_bound B ids (by
      intro j hj
      have lt := List.mem_range.mp hj
      exact ⟨j, by omega, by omega⟩) fs hd ha
    simpa [ids] using h

/-- The parity vector of a word is either uniform or outside the support.
A flip in each block complements all parities. -/
def coeff (a b : Rat) (s : List Bool) : Rat :=
  if s.all (fun x => !x) then a else if s.all id then b else 0

theorem swap (a b : Rat) (s : List Bool) (hs : s ≠ []) :
    coeff a b (s.map Bool.not) = coeff b a s := by
  cases s with
  | nil => contradiction
  | cons x xs =>
    cases x <;> simp [coeff,List.all_map,Function.comp_def]

/-- Pair the omitted configurations related by one flip per block.
The two visible strings may differ (off-diagonal entries). -/
theorem hidden_pair (a b : Rat) (s t : List Bool) (hs : s ≠ []) (ht : t ≠ []) :
    coeff a b s * coeff a b t + coeff a b (s.map Bool.not) * coeff a b (t.map Bool.not) =
    coeff b a s * coeff b a t + coeff b a (s.map Bool.not) * coeff b a (t.map Bool.not) := by
  rw [swap a b s hs, swap a b t ht, swap b a s hs, swap b a t ht, Rat.add_comm]

/-- For an effect predicting u, x and y are its diagonal entries in
the E,O basis. The real cross contribution c is identical in both branches.
Only the diagonal constraints of a physical effect are needed here. -/
def twiceError (a b x y c : Rat) : Rat :=
  1 - (a*a*x + b*b*y + c) + (b*b*x + a*a*y + c)

theorem optimal (a b : Rat) (norm : a*a + b*b = 1) (ord : b*b ≤ a*a) :
    twiceError a b 1 0 0 = 2*b*b ∧
    ∀ x y c : Rat, x ≤ 1 → 0 ≤ y → 2*b*b ≤ twiceError a b x y c := by
  unfold twiceError
  constructor
  · grind
  · intro x y c hx hy
    have h := Rat.mul_nonneg (show 0 ≤ a*a-b*b by grind)
      (show 0 ≤ 1-x+y by grind)
    grind

theorem universal_upper (m : Nat) (fs : List Fragment) (hd : fs.Pairwise apart)
    (hne : ∀ F ∈ fs, ∃ i, i < m ∧ F i) : fs.length ≤ m := by
  have h := packing_bound (fun j i => i = j) (List.range m)
    (fun j _ => ⟨j,rfl⟩) fs hd (by
      intro F hF
      obtain ⟨i,hi,h⟩ := hne F hF
      exact ⟨i,List.mem_range.mpr hi,fun j e => e.symm ▸ h⟩)
  simpa using h

/-- A partial trace represented by pairs of omitted assignments, with
one nonempty parity vector for each of the two visible basis indices. -/
abbrev Parities := {s : List Bool // s ≠ []}

def pairedTrace (a b : Rat) : List (Parities × Parities) → Rat
  | [] => 0
  | (s,t) :: rest =>
    (coeff a b s.val * coeff a b t.val +
     coeff a b (s.val.map Bool.not) * coeff a b (t.val.map Bool.not)) +
    pairedTrace a b rest

theorem blind (a b : Rat) (pairs : List (Parities × Parities)) :
    pairedTrace a b pairs = pairedTrace b a pairs := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨s,t⟩ := p
    rw [pairedTrace, pairedTrace, hidden_pair a b s.val t.val s.property t.property, ih]

end Universe.BlockRecords
