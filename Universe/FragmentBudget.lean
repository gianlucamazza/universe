/-
Un lettore decide il bit da un frammento di registri. Contiamo frammenti
disgiunti leggibili con errore limitato, senza postularne l'indipendenza.
-/
import Universe.Interference

namespace Universe.FragmentBudget

open Universe.Ring Universe.Identifiability Universe.Interference

structure Fragment where
  sites : List Nat
  decode : List Bool → Bool

def apart (a b : List Nat) : Prop := ∀ i ∈ a, i ∉ b

/-- Ogni sito toccato può intersecare al più un frammento della famiglia. -/
theorem untouched (fs : List Fragment) (sites : List Nat)
    (disjoint : fs.Pairwise fun f g => apart f.sites g.sites)
    (budget : sites.length < fs.length) :
    ∃ f ∈ fs, apart f.sites sites := by
  induction fs generalizing sites with
  | nil => simp at budget
  | cons f fs ih =>
    rw [List.pairwise_cons] at disjoint
    by_cases h : apart f.sites sites
    · exact ⟨f, List.mem_cons_self .., h⟩
    · unfold apart at h
      have hitSite : ∃ i ∈ f.sites, i ∈ sites := Classical.byContradiction fun no =>
        h fun i hi hs => no ⟨i, hi, hs⟩
      obtain ⟨i, hi, hit⟩ := hitSite
      have shorter : (sites.erase i).length < fs.length := by
        rw [List.length_erase_of_mem hit]
        have := List.length_pos_of_mem hit
        simp only [List.length_cons] at budget
        omega
      obtain ⟨g, hg, free⟩ := ih (sites.erase i) disjoint.2 shorter
      refine ⟨g, List.mem_cons_of_mem _ hg, ?_⟩
      intro j hj hj'
      have ne : j ≠ i := by
        rintro rfl
        exact disjoint.1 g hg j hi hj
      exact free j hj ((List.mem_erase_of_ne ne).mpr hj')

structure Row where
  bits : Nat → Bool
  u : Gauss
  v : Gauss

def view (rows : List Row) (f : Fragment) : List Cell :=
  rows.map fun r => ⟨r.u, r.v, f.decode (f.sites.map r.bits)⟩

def blind : Fragment := ⟨[], fun _ => false⟩

private theorem invariant (rows : List Row) (f : Fragment) (k : Cell → Rat)
    (indep : ∀ a b i j, k ⟨a,b,i⟩ = k ⟨a,b,j⟩) :
    total k (view rows f) = total k (view rows blind) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [view, List.map_cons, total] at *
    rw [ih, indep r.u r.v _ (blind.decode (blind.sites.map r.bits))]

/-- L'ipotesi di località è esplicita: l'intervento non peggiora il peso
d'errore dei lettori disgiunti dai siti toccati. Vale anche per errore invariato. -/
theorem budget_bound (before after : List Row) (fs : List Fragment) (sites : List Nat)
    (ε : Rat) (small : 2*ε ≤ 1) (h : Normalized (view after blind))
    (disjoint : fs.Pairwise fun f g => apart f.sites g.sites)
    (budget : sites.length < fs.length)
    (accurate : ∀ f ∈ fs, total wrong (view before f) ≤ 2*ε)
    (stable : ∀ f ∈ fs, apart f.sites sites →
      total wrong (view after f) ≤ total wrong (view before f)) (z w : Gauss) :
    let cs := view after blind
    weight (overlap cs) ≤ 4*ε*(1-ε) ∧
    weight (readout cs z - readout cs w) ≤ 4*ε*(1-ε) * weight (z-w) := by
  obtain ⟨f, mem, free⟩ := untouched fs sites disjoint budget
  have hn : Normalized (view after f) :=
    ⟨(invariant after f _ (fun _ _ _ _ => rfl)).trans h.1,
     (invariant after f _ (fun _ _ _ _ => rfl)).trans h.2⟩
  have bound := threshold _ hn ε small (Rat.le_trans (stable f mem free) (accurate f mem))
  have eq : overlap (view after f) = overlap (view after blind) :=
    Gauss.ext (invariant after f _ (fun _ _ _ _ => rfl))
      (invariant after f _ (fun _ _ _ _ => rfl))
  rw [eq] at bound
  refine ⟨bound, ?_⟩
  rw [phase_distance]
  exact Rat.mul_le_mul_of_nonneg_right bound (weight_nonneg _)

/-- Due sole stringhe occupate, tutte le letture locali sono copie dello stesso
esito rumoroso. Aggiungere siti non moltiplica la soppressione. -/
def correlated : List Row :=
  [⟨fun _ => false, ⟨4/5,0⟩, ⟨3/5,0⟩⟩, ⟨fun _ => true, ⟨3/5,0⟩, ⟨4/5,0⟩⟩]

def reader (i : Nat) : Fragment := ⟨[i], fun xs => xs.headD false⟩

theorem saturation (i : Nat) :
    Normalized (view correlated blind) ∧
    total wrong (view correlated (reader i)) = 2 * (9/25) ∧
    weight (overlap (view correlated blind)) = 4 * (9/25) * (1 - 9/25) ∧
    weight (overlap (view correlated blind)) > (4 * (9/25) * (1 - 9/25))^2 := by
  change Normalized (view correlated blind) ∧
    total wrong (view correlated (reader 0)) = 2 * (9/25) ∧ _
  unfold Normalized
  decide +kernel

end Universe.FragmentBudget
