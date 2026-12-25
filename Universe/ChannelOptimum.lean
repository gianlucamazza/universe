/-
Il massimo del recupero dopo un canale qualunque su un registro.

Il registro ha stati `u`, `v` nei due rami. Dopo il canale il blocco fuori
diagonale è una matrice `C` due per due, e il guadagno della porta `U` è
`tr(C U†)`. Sulla carta il massimo su tutte le porte unitarie è la norma
di traccia di `C`, e il suo quadrato è `F + 2√D`, con `F` la somma dei
moduli quadri e `D` il modulo quadro del determinante. Non è razionale.

Qui il valore è un taglio, senza radici, e viene da
`Universe.RationalCut.cut` e `Universe.RationalCut.maximum_iff`: il ponte
è `pair_gate`, con `gate_unitary` e `op_isometry` fra le porte isometriche
di `Universe.KrausChannels` e le unitarie di `Universe.VisibilityBounds`.

Estremo superiore. `gate_cut`: un razionale `q` sta sotto `F + 2√D`, cioè
`q < F` o `(q − F)² < 4D`, se e solo se una porta isometrica razionale lo
supera. Vale per ogni blocco, quindi per ogni lista di Kraus su un
registro e ogni coppia di stati (`channel_cut`). Con un canale completo a
pesi non negativi e registri normalizzati il taglio sta sotto 1
(`channel_cut_below_one`).

Massimo. `gate_maximum_iff`: una porta razionale è la migliore se e solo
se `D = δ²` con `δ` razionale e `F + 2δ` è somma di due quadrati
razionali. `gate_maximum` dà il valore, `no_gate_maximum` il caso
contrario: ogni porta è battuta da un'altra.

Esempi. Per i quattro canali della casa il criterio vale e ridà i valori
di `Universe.KrausChannels.copy_best_gain` (`house_invariants`,
`house_maximum`). Per `kicked`, miscela di identità, fase `i` e X, è
`F = 3/8`, `D = 1/32`: l'estremo superiore `3/8 + √2/4` è irrazionale e
nessuna porta razionale lo raggiunge (`kicked_cut`, `kicked_no_maximum`).
Per `halved`, miscela di fase `i` e Hadamard, è `F = 1/2`, `D = 1/64`:
l'estremo superiore `3/4` è razionale e non è raggiunto, perché `3/4` non
è somma di due quadrati razionali (`halved_supremum`, `halved_strict`).
-/
import Universe.KrausChannels
import Universe.RationalCut

namespace Universe.ChannelOptimum

open Universe.Ring Universe.JointReaders
open Universe.Recoverability (total)
open Universe.LocalRecovery (normSq normSq_nonneg)
open Universe.RationalRecovery (Unitary)
open Universe.VisibilityBounds (Matrix pair)
open Universe.VisibilityOptimum (Columns columns_of_unitary unitary_of_columns visibilitySq
  frobenius detNorm)
open Universe.NoiseChannels (Op real cross ket pauliX bitFlip phaseFlip depolarize)
open Universe.NoiseRecords (damp)
open Universe.KrausChannels (Isometry bits Kraus Complete Weights)

/-- Identità dell'anello di Gauss, ridotta alle due componenti razionali. -/
local macro "gring" : tactic => `(tactic| (ext <;> simp [Gauss.conj] <;> grind))

/-! Il ponte fra le due scritture. -/

def bit (i : Fin 2) : Bool := i.val == 1

def idx (b : Bool) : Fin 2 := if b then 1 else 0

/-- Il blocco come matrice su `Fin 2`. -/
def block (C : Op) : Matrix 2 := fun i j => C (bit i) (bit j)

/-- La porta, coniugata elemento per elemento. -/
def gate (U : Op) : Matrix 2 := fun i j => (U (bit i) (bit j)).conj

/-- Il verso opposto di `gate`. -/
def op (W : Matrix 2) : Op := fun r c => (W (idx r) (idx c)).conj

/-- `F`: la somma dei moduli quadri del blocco. -/
def frob (C : Op) : Rat :=
  normSq (C false false) + normSq (C false true) + normSq (C true false) + normSq (C true true)

/-- `D`: il modulo quadro del determinante del blocco. -/
def detSq (C : Op) : Rat := normSq (C false false * C true true - C false true * C true false)

/-- `V²` della porta `U` sul blocco `C`. -/
def value (U C : Op) : Rat := normSq (NoiseChannels.gain U C)

theorem frob_block (C : Op) : frobenius (block C) = frob C := rfl

theorem det_block (C : Op) : detNorm (block C) = detSq C := rfl

/-- Il guadagno `tr(C U†)` è l'accoppiamento di `Universe.VisibilityBounds`. -/
theorem pair_gate (U C : Op) : pair (gate U) (block C) = NoiseChannels.gain U C := by
  change (U false false).conj * C false false + ((U false true).conj * C false true + 0) +
    ((U true false).conj * C true false + ((U true true).conj * C true true + 0) + 0) =
    C false false * (U false false).conj + C false true * (U false true).conj +
      (C true false * (U true false).conj + C true true * (U true true).conj)
  generalize U false false = a, U false true = b, U true false = c, U true true = d
  generalize C false false = e, C false true = f, C true false = g, C true true = h
  gring

theorem value_gate (U C : Op) : visibilitySq (gate U) (block C) = value U C := by
  unfold visibilitySq value
  rw [pair_gate]

theorem gate_op (W : Matrix 2) : gate (op W) = W := by
  funext i j
  have hi : i = 0 ∨ i = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp [gate, op, bit, idx, Gauss.conj]

private theorem iso_entries (U : Op) (hU : Isometry bits U) (x y : Gauss) :
    normSq (U false false * x + U false true * y) + normSq (U true false * x + U true true * y) =
      normSq x + normSq y := by
  have h := hU fun b => if b then y else x
  simp only [KrausChannels.norm, KrausChannels.act, bits, sum, total, List.foldr] at h
  simp only [Bool.false_eq_true, ite_false, ite_true] at h
  have e (z w : Gauss) : z + (w + 0) = z + w := by gring
  rw [e, e] at h
  grind

private theorem columns_alg (a b c d : Gauss)
    (h : ∀ x y : Gauss, normSq (a * x + b * y) + normSq (c * x + d * y) = normSq x + normSq y) :
    normSq a + normSq c = 1 ∧ normSq b + normSq d = 1 ∧ a.conj * b + c.conj * d = 0 := by
  have h1 := h 1 0
  have h2 := h 0 1
  have h3 := h 1 1
  have h4 := h 1 Gauss.i
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d1, d2⟩ := d
  simp [normSq, Gauss.i] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_⟩
  · simp [normSq]; grind
  · simp [normSq]; grind
  · ext <;> simp [Gauss.conj] <;> grind

private theorem iso_alg (a b c d : Gauss) (h1 : normSq a + normSq c = 1)
    (h2 : normSq b + normSq d = 1) (h3 : a.conj * b + c.conj * d = 0) (x y : Gauss) :
    normSq (a * x + b * y) + normSq (c * x + d * y) = normSq x + normSq y := by
  have e : normSq (a * x + b * y) + normSq (c * x + d * y) =
      (normSq a + normSq c) * normSq x + (normSq b + normSq d) * normSq y +
        2 * ((a.conj * b + c.conj * d) * (x.conj * y)).re := by
    simp only [normSq, Gauss.conj, Gauss.re_add, Gauss.im_add, Gauss.re_mul, Gauss.im_mul]
    grind
  rw [e, h1, h2, h3, Gauss.zero_mul]
  simp
  grind

private theorem normSq_conj (z : Gauss) : normSq z.conj = normSq z := by
  simp [normSq, Gauss.conj]
  grind

/-- Una porta isometrica è unitaria nel senso di `Universe.RationalRecovery`. -/
theorem gate_unitary (U : Op) (hU : Isometry bits U) : Unitary (VisibilityBounds.act (gate U)) := by
  obtain ⟨h1, h2, h3⟩ := columns_alg _ _ _ _ (iso_entries U hU)
  refine unitary_of_columns _ ⟨?_, ?_, ?_⟩
  · simp only [gate, bit, normSq_conj]
    exact h1
  · simp only [gate, bit, normSq_conj]
    exact h2
  · have e := congrArg Gauss.conj h3
    simp only [gate, bit]
    rw [← show (0 : Gauss).conj = 0 by decide +kernel, ← e]
    gring

/-- Viceversa: una matrice unitaria è una porta isometrica. -/
theorem op_isometry (W : Matrix 2) (hW : Unitary (VisibilityBounds.act W)) :
    Isometry bits (op W) := by
  have hc := columns_of_unitary W hW
  intro v
  simp only [KrausChannels.norm, KrausChannels.act, bits, sum, total, List.foldr]
  have e (z w : Gauss) : z + (w + 0) = z + w := by gring
  rw [e, e]
  have k := iso_alg (op W false false) (op W false true) (op W true false) (op W true true)
    (by simp only [op, idx, normSq_conj]; exact hc.first)
    (by simp only [op, idx, normSq_conj]; exact hc.second)
    (by
      simp only [op, idx]
      have c := hc.cross
      simp only [Bool.false_eq_true, ite_false, ite_true]
      generalize W 0 0 = a, W 0 1 = b, W 1 0 = c', W 1 1 = d at c ⊢
      have r := congrArg Gauss.re c
      have i := congrArg Gauss.im c
      ext <;> simp [Gauss.conj] at r i ⊢ <;> grind)
    (v false) (v true)
  grind

/-! Estremo superiore e massimo, per ogni blocco. -/

/-- Taglio inferiore stretto di `F + 2√D`, senza radici. -/
def Below (C : Op) (q : Rat) : Prop :=
  q < frob C ∨ (q - frob C) * (q - frob C) < 4 * detSq C

/-- Nessuna porta isometrica supera `F + 2√D`. -/
theorem gate_upper (C U : Op) (hU : Isometry bits U) :
    value U C ≤ frob C ∨ (value U C - frob C) * (value U C - frob C) ≤ 4 * detSq C := by
  have h := VisibilityOptimum.upper (gate U) (block C) (gate_unitary U hU)
  rwa [value_gate] at h

/-- L'estremo superiore del recupero su tutte le porte isometriche
razionali è il taglio `F + 2√D`: un razionale sta sotto il taglio se e
solo se una porta lo supera. -/
theorem gate_cut (C : Op) (q : Rat) :
    Below C q ↔ ∃ U : Op, Isometry bits U ∧ q < value U C := by
  have h := RationalCut.cut (block C) q
  constructor
  · intro b
    obtain ⟨W, hW, hq⟩ := h.mp b
    refine ⟨op W, op_isometry W hW, ?_⟩
    rw [← value_gate, gate_op]
    exact hq
  · rintro ⟨U, hU, hq⟩
    exact h.mpr ⟨gate U, gate_unitary U hU, by rw [value_gate]; exact hq⟩

/-- Il massimo esiste, cioè una porta razionale è la migliore, se e solo
se `D` è un quadrato razionale `δ²` e `F + 2δ` è somma di due quadrati
razionali. -/
theorem gate_maximum_iff (C : Op) :
    (∃ U : Op, Isometry bits U ∧ ∀ U' : Op, Isometry bits U' → value U' C ≤ value U C) ↔
    ∃ δ : Rat, 0 ≤ δ ∧ δ * δ = detSq C ∧ ∃ c : Gauss, normSq c = frob C + 2 * δ := by
  have h := RationalCut.maximum_iff (block C)
  constructor
  · rintro ⟨U, hU, hmax⟩
    refine h.mp ⟨gate U, gate_unitary U hU, fun W hW => ?_⟩
    have m := hmax (op W) (op_isometry W hW)
    rw [← value_gate, ← value_gate, gate_op] at m
    exact m
  · intro k
    obtain ⟨W, hW, hmax⟩ := h.mpr k
    refine ⟨op W, op_isometry W hW, fun U' hU' => ?_⟩
    have m := hmax (gate U') (gate_unitary U' hU')
    rw [← value_gate, ← value_gate, gate_op]
    exact m

/-- Sotto la condizione aritmetica il massimo vale `F + 2δ`. -/
theorem gate_maximum (C : Op) (δ : Rat) (c : Gauss) (hp : 0 ≤ δ) (hδ : δ * δ = detSq C)
    (hc : normSq c = frob C + 2 * δ) :
    (∃ U : Op, Isometry bits U ∧ value U C = frob C + 2 * δ) ∧
    ∀ U : Op, Isometry bits U → value U C ≤ frob C + 2 * δ := by
  obtain ⟨⟨W, hW, hv⟩, hmax⟩ := VisibilityOptimum.maximum (block C) δ c hp hδ hc
  refine ⟨⟨op W, op_isometry W hW, ?_⟩, fun U hU => ?_⟩
  · rw [← value_gate, gate_op]
    exact hv
  · have m := hmax (gate U) (gate_unitary U hU)
    rwa [value_gate] at m

/-- Senza la condizione aritmetica ogni porta è battuta da un'altra:
l'estremo superiore non è un massimo. -/
theorem no_gate_maximum (C : Op)
    (h : ¬∃ δ : Rat, 0 ≤ δ ∧ δ * δ = detSq C ∧ ∃ c : Gauss, normSq c = frob C + 2 * δ)
    (U : Op) (hU : Isometry bits U) : ∃ U' : Op, Isometry bits U' ∧ value U C < value U' C := by
  apply Classical.byContradiction
  intro hn
  apply h
  apply (gate_maximum_iff C).mp
  refine ⟨U, hU, fun U' hU' => ?_⟩
  by_cases le : value U' C ≤ value U C
  · exact le
  · exact False.elim (hn ⟨U', hU', by grind⟩)

/-! Ogni canale su un registro. -/

/-- Per ogni lista di Kraus su un registro e ogni coppia di stati `u`, `v`
del registro nei due rami, il recupero ha per estremo superiore il taglio
`F + 2√D` del blocco `E(|u⟩⟨v|)`. Non servono ipotesi sulla lista. -/
theorem channel_cut (ks : Kraus Bool) (u v : Bool → Gauss) (q : Rat) :
    Below (KrausChannels.apply bits ks (KrausChannels.outer u v)) q ↔
      ∃ U : Op, Isometry bits U ∧
        q < normSq (KrausChannels.gain bits U
          (KrausChannels.apply bits ks (KrausChannels.outer u v))) := by
  rw [gate_cut]
  simp only [value, KrausChannels.bits_gain]

/-- Con un canale completo a pesi non negativi e registri normalizzati il
taglio sta sotto 1: è `Universe.KrausChannels.gain_ceiling`. -/
theorem channel_cut_below_one (ks : Kraus Bool) (hc : Complete bits ks) (hw : Weights ks)
    (u v : Bool → Gauss) (hu : KrausChannels.norm bits u = 1)
    (hv : KrausChannels.norm bits v = 1) (q : Rat)
    (h : Below (KrausChannels.apply bits ks (KrausChannels.outer u v)) q) : q < 1 := by
  obtain ⟨U, hU, hq⟩ := (channel_cut ks u v q).mp h
  have c := KrausChannels.gain_ceiling bits KrausChannels.bits_nodup ks hc hw U hU u v
  rw [hu, hv] at c
  grind

/-! I quattro canali della casa. -/

/-- `F` e `D` del blocco della copia dopo i quattro canali. -/
theorem house_invariants (p : Rat) :
    frob (bitFlip p cross) = (1 - p) * (1 - p) + p * p ∧
    detSq (bitFlip p cross) = (p * (1 - p)) * (p * (1 - p)) ∧
    frob (phaseFlip p cross) = (1 - 2 * p) * (1 - 2 * p) ∧ detSq (phaseFlip p cross) = 0 ∧
    frob (depolarize p cross) = (1 - p) * (1 - p) ∧ detSq (depolarize p cross) = 0 ∧
    frob (damp p cross) = p * p ∧ detSq (damp p cross) = 0 := by
  have e := NoiseRecords.damp_entry p cross
  simp only [frob, detSq, NoiseChannels.bit_flip_entry, NoiseChannels.phase_flip_entry,
    NoiseChannels.depolarize_entry, e.1, e.2.1, e.2.2.1, e.2.2.2]
  simp [cross, NoiseChannels.outer, ket, real, NoiseChannels.tr, normSq, Gauss.conj]
  grind

/-- Il criterio ridà i massimi di `Universe.KrausChannels.copy_best_gain`:
`1` dopo il bit flip con `0 ≤ p ≤ 1`, `(1 − 2p)²`, `(1 − q)²`, `s²` dopo
gli altri tre, ognuno raggiunto da una porta razionale. -/
theorem house_maximum (p : Rat) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ((∃ U : Op, Isometry bits U ∧ value U (bitFlip p cross) = 1) ∧
      ∀ U : Op, Isometry bits U → value U (bitFlip p cross) ≤ 1) ∧
    ((∃ U : Op, Isometry bits U ∧ value U (phaseFlip p cross) = (1 - 2 * p) * (1 - 2 * p)) ∧
      ∀ U : Op, Isometry bits U → value U (phaseFlip p cross) ≤ (1 - 2 * p) * (1 - 2 * p)) ∧
    ((∃ U : Op, Isometry bits U ∧ value U (depolarize p cross) = (1 - p) * (1 - p)) ∧
      ∀ U : Op, Isometry bits U → value U (depolarize p cross) ≤ (1 - p) * (1 - p)) ∧
    ((∃ U : Op, Isometry bits U ∧ value U (damp p cross) = p * p) ∧
      ∀ U : Op, Isometry bits U → value U (damp p cross) ≤ p * p) := by
  obtain ⟨f1, d1, f2, d2, f3, d3, f4, d4⟩ := house_invariants p
  have sq (x : Rat) : normSq (real x) = x * x := by simp [normSq, real]; grind
  have z : (0 : Rat) * 0 = 0 := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · have m := gate_maximum (bitFlip p cross) (p * (1 - p)) (real 1)
      (Rat.mul_nonneg h0 (by grind)) d1.symm (by rw [sq, f1]; grind)
    rw [f1] at m
    have e : (1 - p) * (1 - p) + p * p + 2 * (p * (1 - p)) = 1 := by grind
    rwa [e] at m
  · have m := gate_maximum (phaseFlip p cross) 0 (real (1 - 2 * p)) Rat.le_refl
      (by rw [d2, z]) (by rw [sq, f2]; grind)
    rw [f2] at m
    have e : (1 - 2 * p) * (1 - 2 * p) + 2 * 0 = (1 - 2 * p) * (1 - 2 * p) := by grind
    rwa [e] at m
  · have m := gate_maximum (depolarize p cross) 0 (real (1 - p)) Rat.le_refl
      (by rw [d3, z]) (by rw [sq, f3]; grind)
    rw [f3] at m
    have e : (1 - p) * (1 - p) + 2 * 0 = (1 - p) * (1 - p) := by grind
    rwa [e] at m
  · have m := gate_maximum (damp p cross) 0 (real p) Rat.le_refl
      (by rw [d4, z]) (by rw [sq, f4]; grind)
    rw [f4] at m
    have e : p * p + 2 * 0 = p * p := by grind
    rwa [e] at m

/-! Un canale con estremo superiore irrazionale. -/

/-- La porta di fase `diag(1, i)`. -/
def phaseGate : Op := fun r c => if r = c then (if r then Gauss.i else 1) else 0

/-- `ρ ↦ ¼ ρ + ¼ SρS† + ½ XρX`, con `S = diag(1, i)`. -/
def kicked : Kraus Bool := [(1/4, KrausChannels.one), (1/4, phaseGate), (1/2, pauliX)]

/-- È un canale: completo, a pesi non negativi, unitale. -/
theorem kicked_channel :
    Complete bits kicked ∧ Weights kicked ∧ KrausChannels.Unital bits kicked := by
  refine ⟨fun r _ c _ => ?_, ?_, fun r _ c _ => ?_⟩
  · cases r <;> cases c <;> decide +kernel
  · intro k hk
    simp only [kicked, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> decide +kernel
  · cases r <;> cases c <;> decide +kernel

/-- Il blocco della copia dopo `kicked`. -/
def kickedBlock : Op := KrausChannels.apply bits kicked cross

/-- `F = 3/8`, `D = 1/32`. -/
theorem kicked_invariants : frob kickedBlock = 3/8 ∧ detSq kickedBlock = 1/32 := by
  decide +kernel

/-- L'estremo superiore del recupero dopo `kicked` è `3/8 + √2/4`: un
razionale `q` è superato da una porta isometrica razionale se e solo se
`q < 3/8` o `(q − 3/8)² < 1/8`. -/
theorem kicked_cut (q : Rat) :
    (q < 3/8 ∨ (q - 3/8) * (q - 3/8) < 1/8) ↔
      ∃ U : Op, Isometry bits U ∧ q < value U kickedBlock := by
  rw [← gate_cut]
  unfold Below
  rw [kicked_invariants.1, kicked_invariants.2]
  have e : (4 : Rat) * (1/32) = 1/8 := by decide +kernel
  rw [e]

/-- Nessuna porta razionale è la migliore dopo `kicked`: `D = 1/32` non è
un quadrato razionale. -/
theorem kicked_no_maximum (U : Op) (hU : Isometry bits U) :
    ∃ U' : Op, Isometry bits U' ∧ value U kickedBlock < value U' kickedBlock := by
  refine no_gate_maximum kickedBlock ?_ U hU
  rintro ⟨δ, _, hδ, _⟩
  rw [kicked_invariants.2] at hδ
  exact VisibilityCut.irrational (8 * δ) (by grind)

/-- Ogni porta sta strettamente sotto 1, e la porta X, ottima per i
quattro canali della casa, vale `5/8`. -/
theorem kicked_gates (U : Op) (hU : Isometry bits U) :
    value U kickedBlock < 1 ∧ value pauliX kickedBlock = 5/8 := by
  refine ⟨?_, by decide +kernel⟩
  rcases gate_upper kickedBlock U hU with h | h
  · rw [kicked_invariants.1] at h
    grind
  · rw [kicked_invariants.1, kicked_invariants.2] at h
    apply Classical.byContradiction
    intro hn
    have := Rat.mul_pos (show 0 < value U kickedBlock - 3/8 - 3/8 by grind)
      (show 0 < value U kickedBlock - 3/8 + 3/8 by grind)
    grind

/-! Un canale con estremo superiore razionale e non raggiunto. -/

/-- `[[1, 1], [1, −1]]`: con peso `1/2` è la porta di Hadamard. -/
def hadamard : Op := fun r c => if r && c then -1 else 1

/-- `ρ ↦ ½ SρS† + ½ HρH`, con `S = diag(1, i)` e `H` di Hadamard. Il
peso `1/4` porta il fattore `1/√2` di `H`. -/
def halved : Kraus Bool := [(1/2, phaseGate), (1/4, hadamard)]

theorem halved_channel :
    Complete bits halved ∧ Weights halved ∧ KrausChannels.Unital bits halved := by
  refine ⟨fun r _ c _ => ?_, ?_, fun r _ c _ => ?_⟩
  · cases r <;> cases c <;> decide +kernel
  · intro k hk
    simp only [halved, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> decide +kernel
  · cases r <;> cases c <;> decide +kernel

/-- Il blocco della copia dopo `halved`. -/
def halvedBlock : Op := KrausChannels.apply bits halved cross

/-- `F = 1/2`, `D = (1/8)²`: qui `F + 2δ = 3/4` è razionale. -/
theorem halved_invariants : frob halvedBlock = 1/2 ∧ detSq halvedBlock = (1/8) * (1/8) := by
  decide +kernel

/-- L'estremo superiore dopo `halved` è `3/4`, razionale: ogni razionale
sotto `3/4` è superato da una porta isometrica razionale. -/
theorem halved_supremum (q : Rat) :
    q < 3/4 ↔ ∃ U : Op, Isometry bits U ∧ q < value U halvedBlock := by
  rw [← gate_cut]
  unfold Below
  rw [halved_invariants.1, halved_invariants.2]
  constructor
  · intro h
    by_cases l : q < 1/2
    · exact Or.inl l
    · right
      have := Rat.mul_pos (show 0 < 3/4 - q by grind) (show 0 < q - 1/4 by grind)
      grind
  · rintro (h | h)
    · grind
    · apply Classical.byContradiction
      intro hn
      have := Rat.mul_nonneg (show 0 ≤ q - 3/4 by grind) (show 0 ≤ q - 1/4 by grind)
      grind

/-- Ma non è un massimo: `3/4` non è somma di due quadrati razionali, e
nessuna porta razionale lo raggiunge. L'ostruzione è solo aritmetica. -/
theorem halved_strict (U : Op) (hU : Isometry bits U) : value U halvedBlock < 3/4 := by
  have ne : value U halvedBlock ≠ 3/4 := AccessCeiling.no_three_quarters _ _
  have le : ¬3/4 < value U halvedBlock := fun h => by
    have := (halved_supremum (3/4)).mpr ⟨U, hU, h⟩
    grind
  grind

end Universe.ChannelOptimum
