/-
Famiglie di accesso: quali gruppi di osservatori leggono il ramo.

Ogni gruppo minimo è una riga con un bit fisico per membro. `hole` dice che
a un gruppo non autorizzato manca almeno un bit in ogni riga. `entry` è la
traccia parziale non normalizzata sui bit mancanti e `hidden_entry` mostra
che coincide nei due rami. `matching` identifica la ridondanza con il
massimo numero di gruppi minimi disgiunti. `equality_case` e
`diagonal_transfer` sono i passi algebrici dell'argomento due su tre.
-/
import Universe.BlockRecords

namespace Universe.AccessRecords
open Universe.BlockRecords

/-- An edge lists the owners of its physical bits, one bit per incidence.
The Booleans are the visible parities of the two matrix indices. -/
structure Row where
  owners : List Nat
  left : Bool
  right : Bool

def missing (see : Nat → Bool) (r : Row) : Nat :=
  (r.owners.filter (fun i => !see i)).length

def access (see : Nat → Bool) (rs : List Row) : Prop :=
  ∃ r ∈ rs, ∀ i ∈ r.owners, see i = true

theorem hole (see : Nat → Bool) (rs : List Row) (h : ¬ access see rs) :
    ∀ r ∈ rs, 0 < missing see r := by
  intro r hr
  apply Classical.byContradiction
  intro hn
  apply h
  refine ⟨r, hr, ?_⟩
  intro i hi
  cases e : see i with
  | true => rfl
  | false =>
    have hm : i ∈ r.owners.filter (fun k => !see k) :=
      List.mem_filter.mpr ⟨hi, by simp [e]⟩
    exact False.elim (hn (List.length_pos_of_mem hm))

/-- Sum over all binary strings of length n, passing their XOR to f. -/
def cube : Nat → (Bool → Rat) → Rat
  | 0, f => f false
  | n+1, f => cube n f + cube n (fun x => f (!x))

theorem toggle (n : Nat) (hn : 0 < n) (f : Bool → Rat) :
    cube n (fun x => f (!x)) = cube n f := by
  cases n with
  | zero => omega
  | succ n => simp only [cube, Bool.not_not]; exact Rat.add_comm _ _

/-- Unnormalized partial trace. Each row contributes its own hidden bits.
The same hidden assignment appears on both sides of the matrix element. -/
def entry (see : Nat → Bool) (a b : Rat) :
    List Row → List Bool → List Bool → Rat
  | [], s, t => coeff a b s * coeff a b t
  | r :: rs, s, t => cube (missing see r) (fun x =>
      entry see a b rs ((r.left ^^ x)::s) ((r.right ^^ x)::t))

theorem complement (see : Nat → Bool) (a b : Rat) (rs : List Row)
    (holes : ∀ r ∈ rs, 0 < missing see r) (s t : List Bool)
    (hs : rs ≠ [] ∨ s ≠ []) (ht : rs ≠ [] ∨ t ≠ []) :
    entry see a b rs (s.map Bool.not) (t.map Bool.not) = entry see b a rs s t := by
  induction rs generalizing s t with
  | nil =>
    rw [entry, entry, swap a b s (hs.resolve_left (by simp)),
      swap a b t (ht.resolve_left (by simp))]
  | cons r rs ih =>
    rw [entry, entry, ← toggle _ (holes r (by simp))]
    apply congrArg (cube (missing see r))
    funext x
    have eq (z : Bool) : (z ^^ (!x)) = !(z ^^ x) := by cases z <;> cases x <;> rfl
    simp only [eq]
    exact ih (fun row hm => holes row (by simp [hm])) ((r.left ^^ x) :: s)
      ((r.right ^^ x) :: t) (Or.inr (by simp)) (Or.inr (by simp))

theorem hidden_entry (see : Nat → Bool) (rs : List Row) (ne : rs ≠ [])
    (h : ¬ access see rs) (a b : Rat) :
    entry see a b rs [] [] = entry see b a rs [] [] :=
  complement see a b rs (hole see rs h) [] [] (.inl ne) (.inl ne)

/-- Every block has the common label on the support. -/
theorem read_label (a b : Rat) (s : List Bool) (x y : Bool)
    (hx : x ∈ s) (hy : y ∈ s) (nz : coeff a b s ≠ 0) : x = y := by
  unfold coeff at nz
  split at nz
  · rename_i h
    have e := List.all_eq_true.mp h x hx
    have f := List.all_eq_true.mp h y hy
    simp at e f
    exact e.trans f.symm
  · split at nz
    · rename_i h
      exact (List.all_eq_true.mp h x hx).trans (List.all_eq_true.mp h y hy).symm
    · exact False.elim (nz rfl)

abbrev Group := Nat → Bool

def disjoint (F G : Group) : Prop := ∀ i, F i = true → G i = true → False

def members (r : Row) : Group := fun i => r.owners.contains i

/-- A disjoint family of authorized groups can be shrunk to witnesses
of the same cardinality, even if the original list of edges overlaps. -/
theorem shrink (rs : List Row) (fs : List Group) (hd : fs.Pairwise disjoint)
    (ha : ∀ F ∈ fs, access F rs) :
    ∃ es : List Row, es.length = fs.length ∧ (∀ r ∈ es, r ∈ rs) ∧
      (∀ i, (∃ r ∈ es, members r i = true) → ∃ F ∈ fs, F i = true) ∧
      (es.map members).Pairwise disjoint := by
  induction fs with
  | nil => exact ⟨[], by simp⟩
  | cons F fs ih =>
    obtain ⟨hF, hfs⟩ := List.pairwise_cons.mp hd
    obtain ⟨r,hr,sub⟩ := ha F (by simp)
    obtain ⟨es,hlen,hmem,cover,pw⟩ := ih hfs (fun G hG => ha G (by simp [hG]))
    refine ⟨r::es, by simp [hlen], ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with e|h
      · exact e.symm ▸ hr
      · exact hmem t h
    · rintro i ⟨t,ht,hi⟩
      rcases List.mem_cons.mp ht with e|h
      · subst t
        exact ⟨F,by simp,sub i (by simpa [members] using hi)⟩
      · obtain ⟨G,hG,hgi⟩ := cover i ⟨t,h,hi⟩
        exact ⟨G,by simp [hG],hgi⟩
    · rw [List.map_cons,List.pairwise_cons]
      refine ⟨?_,pw⟩
      intro G hG i hi hgi
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hG
      obtain ⟨H,hH,hhi⟩ := cover i ⟨t,ht,hgi⟩
      exact hF H hH i (sub i (by simpa [members] using hi)) hhi

theorem matching (rs : List Row) (n : Nat) :
    (∃ fs : List Group, fs.length = n ∧ fs.Pairwise disjoint ∧ ∀ F ∈ fs, access F rs) ↔
    (∃ es : List Row, es.length = n ∧ (∀ r ∈ es, r ∈ rs) ∧
      (es.map members).Pairwise disjoint) := by
  constructor
  · rintro ⟨fs,hl,hd,ha⟩
    obtain ⟨es,he,hm,_,hp⟩ := shrink rs fs hd ha
    exact ⟨es,he.trans hl,hm,hp⟩
  · rintro ⟨es,hl,hm,hp⟩
    refine ⟨es.map members,by simp [hl],hp,?_⟩
    intro F hF
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hF
    exact ⟨r,hm r hr,fun i hi => by simp [members,hi]⟩

/-- Equality in the error bound forces a perfect test of the two codewords. -/
theorem equality_case (a b x y c : Rat) (norm : a*a + b*b = 1)
    (ord : b*b < a*a) (hx : x ≤ 1) (hy : 0 ≤ y)
    (he : twiceError a b x y c = 2*b*b) : x = 1 ∧ y = 0 := by
  unfold twiceError at he
  have eq : (a*a-b*b)*(1-x+y) = 0 := by grind
  have nz : a*a-b*b ≠ 0 := by grind
  have h := (Rat.mul_eq_zero.mp eq).resolve_left nz
  grind

/-- Apply separately to real and imaginary parts of a marginal entry. -/
theorem diagonal_transfer (a b p q c : Rat) (ord : b*b < a*a)
    (h : a*a*p+b*b*q+c = b*b*p+a*a*q+c) : p = q := by
  have eq : (a*a-b*b)*(p-q) = 0 := by grind
  have nz : a*a-b*b ≠ 0 := by grind
  have hz := (Rat.mul_eq_zero.mp eq).resolve_left nz
  grind

end Universe.AccessRecords
