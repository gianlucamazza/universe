/-
Dove finisce il legame fra recupero, oggettività locale e identificabilità.

Il recupero (R) è una visibilità `V² = |g|²` raggiunta da una porta sui siti
accessibili. L'oggettività locale (O) è il numero di frammenti disgiunti dei
registri che leggono il ramo entro un errore. L'identificabilità (I) è
l'errore con cui un numero finito di copie distingue due fasi. Le
disuguaglianze che legano le tre nozioni sono negli altri moduli; qui stanno
i controesempi alle implicazioni inverse, ognuno un punto razionale esatto.

`copies_parity_redundancy`: stesso guadagno e stessa informazione congiunta,
ridondanza tre contro uno. `perfect_record_inaccessible`: un registro
perfetto che nessun frammento proprio legge. `zero_gain_blind` e
`vanishing_gain`: senza guadagno nessuna fase, e un guadagno non nullo non
basta a un numero fissato di copie. `same_coherence_blind` e
`unknown_gain_blind`: guadagno ignoto. `uneven_errors`: lo stesso errore del
decodificatore, due tetti diversi sulla visibilità. Le copie correlate sono
già in `Universe.CollectiveMeasurements.entangled_copies` e
`classical_copies`.
-/
import Universe.RedundancyCount
import Universe.RecordSeparation
import Universe.UnknownGain
import Universe.CollectiveCopies

namespace Universe.JointScope

open Universe.Ring Universe.JointReaders Universe.ObserverInformation
open Universe.Recoverability (total)
open Universe.LocalRecovery (normSq normSq_nonneg normSq_eq_zero)
open Universe.FiniteIdentifiability (Quadrature)
open Universe.AdaptivePhase (risk adaptive_samples)
open Universe.DecoderRobustness (wrongMass)
open Universe.RedundancyCount (Count Reads Mask block redundancy_count reads_iff)

/-! ## Copie e parità a guadagno uguale -/

/-- Refutes "equal gain and equal joint information give equal redundancy"
(R and the joint record do not fix O). Three registers with amplitudes
`(4/5, 3/5)`: as copies (three blocks of one bit) three disjoint fragments
read the branch at error `9/25`; as one parity block exactly one does. The
overlap of the two branches is `24/25` and the information of the label read
on all registers is `49/625` in both encodings. -/
theorem copies_parity_redundancy :
    Count (4/5) (3/5) [1, 1, 1] (9/25) 3 ∧
    Count (4/5) (3/5) [3] (9/25) 1 ∧
    RecordSeparation.inner (4/5) (3/5) (3/5) (4/5) 2 = 24/25 ∧
    information [false, true] (RecordSeparation.labelMass (4/5) (3/5) 2)
        (RecordSeparation.labelMass (3/5) (4/5) 2) = 49/625 ∧
    information [false, true] (RecordSeparation.repeatedMass (4/5) (3/5))
        (RecordSeparation.repeatedMass (3/5) (4/5)) = 49/625 := by
  have h (ns : List Nat) (ne : ns ≠ []) (sizes : ∀ n ∈ ns, 0 < n) :=
    (redundancy_count (4/5) (3/5) (9/25) ns ne sizes (by decide +kernel)).2.1
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p := RecordSeparation.noisy 2
  refine ⟨h [1, 1, 1] (by simp) (by decide), h [3] (by simp) (by decide), p.2, p.1, ?_⟩
  rw [← RecordSeparation.same_label_information (4/5) (3/5) 2]
  exact p.1

/-! ## Un registro perfetto e inaccessibile -/

/-- Refutes "no recovery because of a perfect record gives local
objectivity" (not R does not give O). One parity block of `n + 2` bits with
amplitudes `(1, 0)`: the two branches are orthogonal, so the untouched block
leaves no signal; the whole block reads the branch with any error
`0 ≤ ε < 1/2`, zero included; a fragment that reads within such an error
holds every bit. The redundancy is one and no proper fragment reads. -/
theorem perfect_record_inaccessible (n : Nat) (ε : Rat) (e0 : 0 ≤ ε) (half : 2 * ε < 1) :
    RecordSeparation.inner 1 0 0 1 (n + 1) = 0 ∧
    Count 1 0 [n + 2] ε 1 ∧
    ∀ F : Mask, Reads 1 0 [n + 2] ε F → ∀ i, i < n + 2 → F i = true := by
  have ne : [n + 2] ≠ [] := by simp
  have sizes : ∀ k ∈ [n + 2], 0 < k := by simp
  have ord : (0 : Rat) * 0 ≤ 1 * 1 := by decide +kernel
  have pos : (0 : Rat) < 1 * 1 + 0 * 0 := by decide +kernel
  have thr : (0 : Rat) * 0 ≤ ε * (1 * 1 + 0 * 0) := by grind
  refine ⟨?_, ?_, ?_⟩
  · rw [RecordSeparation.isometry]
    decide +kernel
  · exact (redundancy_count 1 0 ε [n + 2] ne sizes ord).2.1 thr half pos
  · intro F hF i hi
    obtain ⟨_, j, hj, all⟩ := (reads_iff 1 0 ε [n + 2] F ne sizes ord pos half).1 hF
    have j0 : j = 0 := by simpa using hj
    subst j0
    exact all i (by simp [block, hi])

/-! ## Guadagno nullo, piccolo, ignoto -/

private theorem sq_zero {x : Rat} (h : 4 * (x * x) ≤ 0) : x = 0 := by
  have s := sq_nonneg x
  have z : x * x = 0 := by grind
  rcases Rat.mul_eq_zero.mp z with e | e <;> exact e

/-- Refutes "a perfect record gives identifiability" (O does not give I) and
states the zero case of every sample bound. With gain zero every adaptive
quadrature strategy on any number of copies has error exactly `1/2`
(`W = 1`), and so has every joint effect on the copies. -/
theorem zero_gain_blind (z w : Gauss) (hz : normSq z = 1) (hw : normSq w = 1) (n : Nat) :
    (∀ (choose : List Bool → Quadrature) (guess : List Bool → Bool),
      risk choose 0 z w guess n [] 1 1 = 1) ∧
    ∀ E : CollectiveCopies.Op, CollectiveCopies.errorSum (0 * z) (0 * w) n E = 1 := by
  refine ⟨?_, ?_⟩
  · intro choose guess
    have s := adaptive_samples choose 0 z w 0 (by decide +kernel) (by decide +kernel)
      hz hw guess n
    have e : 1 - risk choose 0 z w guess n [] 1 1 = 0 := sq_zero (by
      change 4 * ((1 - risk choose 0 z w guess n [] 1 1) *
        (1 - risk choose 0 z w guess n [] 1 1)) ≤ _ at s
      grind)
    grind
  · intro E
    rw [Gauss.zero_mul, Gauss.zero_mul]
    unfold CollectiveCopies.errorSum
    grind

/-- Refutes "a nonzero signal identifies the phase with a fixed number of
copies" (R above zero does not give I at fixed `n`). Antipodal phases, real
gain `r`: every adaptive quadrature strategy on `n` copies has
`(1 − W)² ≤ n r²`. A gain with `n r² < (1 − 2ε)²` rules out error `ε`. -/
theorem vanishing_gain (choose : List Bool → Quadrature) (guess : List Bool → Bool)
    (n : Nat) (r : Rat) (hr : r * r ≤ 1) :
    let W := risk choose ⟨r, 0⟩ 1 (-1) guess n [] 1 1
    (1 - W) * (1 - W) ≤ n * (r * r) := by
  intro W
  have g2 : normSq (⟨r, 0⟩ : Gauss) = r * r := by simp [normSq, Rat.add_zero]
  have s := adaptive_samples choose ⟨r, 0⟩ 1 (-1) (r * r) (by rw [g2]; exact Rat.le_refl)
    (by rw [g2]; exact hr) (by decide +kernel) (by decide +kernel) guess n
  have d : normSq ((1 : Gauss) - (-1)) = 4 := by decide +kernel
  rw [d] at s
  change 4 * ((1 - W) * (1 - W)) ≤ _ at s
  grind

/-- The point of `vanishing_gain`: gain `1/10`, visibility `1/100`, and 99
copies. No strategy decides between the phases `1` and `−1` without error. -/
theorem vanishing_gain_point (choose : List Bool → Quadrature)
    (guess : List Bool → Bool) :
    let W := risk choose ⟨1/10, 0⟩ 1 (-1) guess 99 [] 1 1
    (1 - W) * (1 - W) ≤ 99/100 := by
  have h := vanishing_gain choose guess 99 (1/10) (by decide +kernel)
  have e : ((99 : Nat) : Rat) * ((1/10 : Rat) * (1/10)) = 99/100 := by decide +kernel
  rw [e] at h
  exact h

/-- Refutes "recovered visibility gives identifiability when the gain is
not known" (R does not give I under an unknown gain). Two pairs of gain and
phase with the same product `g z = g' w` give the same law to every adaptive
quadrature strategy: its error is `1/2` for every number of copies. -/
theorem same_coherence_blind (g g' z w : Gauss) (h : g * z = g' * w)
    (h1 : normSq (g * z) ≤ 1) (choose : List Bool → Quadrature)
    (guess : List Bool → Bool) (n : Nat) :
    UnknownGain.test choose (g * z) (g' * w) guess n [] 1 1 = 1 := by
  have s := UnknownGain.equal_modulus_samples choose (g * z) (g' * w) (by rw [h]) h1 guess n
  rw [← h] at s ⊢
  have d : normSq (g * z - g * z) = 0 := by
    have e : g * z - g * z = 0 := by ext <;> simp <;> grind
    rw [e]
    decide +kernel
  rw [d] at s
  have e : 1 - UnknownGain.test choose (g * z) (g * z) guess n [] 1 1 = 0 := sq_zero (by
    change 4 * ((1 - UnknownGain.test choose (g * z) (g * z) guess n [] 1 1) *
      (1 - UnknownGain.test choose (g * z) (g * z) guess n [] 1 1)) ≤ _ at s
    grind)
  grind

/-- The point of `same_coherence_blind`: gains `3/5` and `−3/5`, both of
visibility `9/25`, with the antipodal phases `1` and `−1`. -/
theorem unknown_gain_blind (choose : List Bool → Quadrature) (guess : List Bool → Bool)
    (n : Nat) :
    let g : Gauss := ⟨3/5, 0⟩
    let g' : Gauss := ⟨-3/5, 0⟩
    normSq g = 9/25 ∧ normSq g' = 9/25 ∧ (1 : Gauss) ≠ -1 ∧
      UnknownGain.test choose (g * 1) (g' * (-1)) guess n [] 1 1 = 1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact same_coherence_blind _ _ _ _ (by decide +kernel) (by decide +kernel) choose guess n

/-! ## Errori diseguali -/

/-- Refutes "the decoder error fixes the visibility ceiling" (equality in
`V² ≤ 4e(1 − e)` is not a consequence of O). Two binary records whose best
decoder has the same error `1/50`. With even errors the ceiling `49/625` is
reached by a compatible gain. With uneven errors, `0` in one branch and
`1/25` in the other, every compatible gain has `V² ≤ 1/25`, reached, and the
chain `V² ≤ 1 − I ≤ 4e(1 − e)` is strict twice: `1/25 < 1/13 < 49/625`. -/
theorem uneven_errors :
    let xs := [false, true]
    let P := fun b => if b then (1/50 : Rat) else 49/50
    let Q := fun b => if b then (49/50 : Rat) else 1/50
    let P' := fun b => if b then (0 : Rat) else 1
    let Q' := fun b => if b then (24/25 : Rat) else 1/25
    (wrongMass xs P Q id = 1/25 ∧ ∀ d, 1/25 ≤ wrongMass xs P Q d) ∧
    (wrongMass xs P' Q' id = 1/25 ∧ ∀ d, 1/25 ≤ wrongMass xs P' Q' d) ∧
    (information xs P Q = 576/625 ∧
      (∀ b ∈ xs, normSq (⟨7/50, 0⟩ : Gauss) ≤ P b * Q b) ∧
      normSq (total xs fun _ => (⟨7/50, 0⟩ : Gauss)) = 49/625) ∧
    (information xs P' Q' = 12/13 ∧
      (∀ G : Bool → Gauss, (∀ b ∈ xs, normSq (G b) ≤ P' b * Q' b) →
        normSq (total xs G) ≤ 1/25) ∧
      (∀ b ∈ xs, normSq (if b then (0 : Gauss) else ⟨1/5, 0⟩) ≤ P' b * Q' b) ∧
      normSq (total xs fun b => if b then (0 : Gauss) else ⟨1/5, 0⟩) = 1/25) ∧
    (1/25 : Rat) < 1 - 12/13 ∧ (1 - 12/13 : Rat) < 49/625 := by
  dsimp only
  refine ⟨⟨by decide +kernel, ?_⟩, ⟨by decide +kernel, ?_⟩,
    ⟨by decide +kernel, ?_, by decide +kernel⟩,
    ⟨by decide +kernel, ?_, ?_, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · intro d
    cases h0 : d false <;> cases h1 : d true <;>
      simp [wrongMass, sum, h0, h1] <;> decide +kernel
  · intro d
    cases h0 : d false <;> cases h1 : d true <;>
      simp [wrongMass, sum, h0, h1] <;> decide +kernel
  · intro b _
    cases b <;> decide +kernel
  · intro G hg
    have a := hg false (by simp)
    have b := hg true (by simp)
    simp only [Bool.false_eq_true, ↓reduceIte] at a b
    have z : G true = 0 := normSq_eq_zero (by
      have := normSq_nonneg (G true)
      grind)
    have t : total [false, true] G = G false := by
      change G false + (G true + 0) = G false
      rw [z]; ext <;> simp <;> grind
    rw [t]
    grind
  · intro b _
    cases b <;> decide +kernel

end Universe.JointScope
