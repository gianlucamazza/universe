/-
Misure collettive: che cosa aggiunge un effetto qualunque rispetto alle
quadrature adattive di `Universe.AdaptivePhase`.

Una copia è `ρ_a = [[1, conj a], [a, 1]] / 2`, con coerenza `a = g z`. Un
test a due esiti è un effetto `0 ≤ E ≤ I` e accetta con probabilità
`Tr(ρ E)`. `W` è la somma dei due errori, il doppio dell'errore a prior
uguali.

* Una copia, effetto qualunque: `4 (1 − W)² ≤ |a − b|²` (`single_copy`).
  È il limite di una quadratura: i POVM a due esiti non aggiungono nulla.
* Due copie di uguale modulo, effetto collettivo qualunque:
  `16 (1 − W)² ≤ |a − b|² (4 + |a + b|²)` (`collective_two`). In forma di
  fase è `(1 − W)² ≤ κ (1 + V² − κ)`, più stretto di `1 − (1 − κ)²`
  (`collective_phase`, `collective_sharp`, `collective_samples`).
* Il limite è raggiunto da un proiettore razionale e, sullo stesso punto,
  da due quadrature adattive (`collective_attained`, `adaptive_attains`).
* Senza moduli uguali la costante 2 è falsa (`unequal_modulus`). Con copie
  correlate il limite cade (`entangled_copies`, `classical_copies`).

Un effetto su due copie è una matrice 4×4 su `ℚ(i)` con la forma quadratica
fra 0 e la norma su ogni vettore razionale. Si usa solo su combinazioni di
due vettori ortogonali: la differenza degli stati ha rango due e
`8 Δ = |v⟩⟨u| + |u⟩⟨v|`. Non servono autovalori né radici.
-/
import Universe.AdaptivePhase
import Universe.EffectsGeneral

namespace Universe.CollectiveMeasurements

open Universe.Ring Universe.FiniteIdentifiability
open Universe.JointReaders (sq_nonneg le_of_sq)
open Universe.LocalRecovery (normSq normSq_nonneg normSq_mul)
open Universe.EffectsGeneral (Herm Valid response)

/-! ## Una copia, effetto qualunque -/

/-- `Tr(ρ_a E)` per lo stato `ρ_a = [[1, conj a], [a, 1]] / 2`. -/
def accept (a : Gauss) (E : Herm) : Rat := response a.re a.im 0 E

/-- Somma dei due errori quando `E` accetta `a`: il doppio dell'errore a prior uguali. -/
def errorSum (a b : Gauss) (E : Herm) : Rat := (1 - accept a E) + accept b E

private theorem quarter (p q n : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (h0 : n ≤ p * q) (h1 : n ≤ (1 - p) * (1 - q)) : 4 * n ≤ 1 := by
  have s := sq_nonneg (p - q)
  rcases (Rat.le_total : p + q ≤ 1 ∨ 1 ≤ p + q) with h | h
  · have := Rat.mul_nonneg (show 0 ≤ 1 - (p + q) by grind) (show 0 ≤ 1 + (p + q) by grind)
    grind
  · have := Rat.mul_nonneg (show 0 ≤ (p + q) - 1 by grind) (show 0 ≤ 3 - (p + q) by grind)
    grind

/-- Una copia, effetto qualunque: è il limite della distanza di traccia,
`1 − W ≤ |a − b| / 2`, al quadrato. Non serve `|a| = |b|`. -/
theorem single_copy (a b : Gauss) (E : Herm) (hE : Valid E) :
    let W := errorSum a b E
    4 * ((1 - W) * (1 - W)) ≤ normSq (a - b) := by
  intro W
  obtain ⟨p0, p1, q0, q1, d0, d1⟩ := hE
  have hq := quarter E.p E.q (E.re * E.re + E.im * E.im) p0 p1 q0 q1 d0 d1
  have e : 1 - W = (a.re - b.re) * E.re - (a.im - b.im) * E.im := by
    simp only [W, errorSum, accept, response]
    grind
  have cs := sq_nonneg ((a.re - b.re) * E.im + (a.im - b.im) * E.re)
  have n0 := normSq_nonneg (a - b)
  have m := Rat.mul_nonneg n0 (show 0 ≤ 1 - 4 * (E.re * E.re + E.im * E.im) by grind)
  rw [e]
  simp only [normSq, Gauss.re_sub, Gauss.im_sub] at m ⊢
  grind

/-- L'esito `+1` della quadratura di direzione `c`: `(I + Re c · X + Im c · Y)/2`. -/
def quadEffect (c : Gauss) : Herm := ⟨1 / 2, 1 / 2, c.re / 2, -(c.im / 2)⟩

theorem quadEffect_valid (c : Quadrature) : Valid (quadEffect c.1) := by
  have h := c.2
  simp only [normSq] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [quadEffect] <;> grind

/-- Una quadratura è un effetto: stessa probabilità di `coin (mean c g z)`. -/
theorem quadEffect_accept (c g z : Gauss) :
    accept (g * z) (quadEffect c) = coin (mean c g z) true := by
  simp [accept, response, quadEffect, coin, mean, Gauss.conj]
  grind

/-- Forma di fase del limite a una copia: è `adaptive_samples` con `n = 1`,
ma per ogni effetto. -/
theorem single_copy_phase (g z w : Gauss) (E : Herm) (hE : Valid E) :
    let W := errorSum (g * z) (g * w) E
    4 * ((1 - W) * (1 - W)) ≤ normSq g * normSq (z - w) := by
  intro W
  have h := single_copy (g * z) (g * w) E hE
  have d : g * z - g * w = g * (z - w) := by ext <;> simp <;> grind
  rw [d, normSq_mul] at h
  exact h

/-! ## Effetti su due copie -/

def sum4 (f : Fin 4 → Gauss) : Gauss := f 0 + f 1 + f 2 + f 3

abbrev Vec := Fin 4 → Gauss
abbrev Mat := Fin 4 → Fin 4 → Gauss

/-- `⟨u, v⟩`, antilineare a sinistra. -/
def dot (u v : Vec) : Gauss := sum4 fun i => (u i).conj * v i
/-- `E v`. -/
def apply (E : Mat) (v : Vec) : Vec := fun i => sum4 fun j => E i j * v j
/-- `⟨u, E v⟩`. -/
def form (E : Mat) (u v : Vec) : Gauss := dot u (apply E v)
/-- `s u + t v`. -/
def comb (s t : Gauss) (u v : Vec) : Vec := fun i => s * u i + t * v i
/-- `⟨v, v⟩`, razionale. -/
def norm2 (v : Vec) : Rat := (dot v v).re

theorem dot_comb_left (s t : Gauss) (u v x : Vec) :
    dot (comb s t u v) x = s.conj * dot u x + t.conj * dot v x := by
  ext <;> simp [dot, comb, sum4, Gauss.conj] <;> grind

theorem dot_comb_right (s t : Gauss) (u x y : Vec) :
    dot u (comb s t x y) = s * dot u x + t * dot u y := by
  ext <;> simp [dot, comb, sum4, Gauss.conj] <;> grind

theorem apply_comb (E : Mat) (s t : Gauss) (u v : Vec) :
    apply E (comb s t u v) = comb s t (apply E u) (apply E v) := by
  funext i
  ext <;> simp [apply, comb, sum4] <;> grind

theorem form_comb (E : Mat) (s t : Gauss) (u v : Vec) :
    (form E (comb s t u v) (comb s t u v)).re =
      normSq s * (form E u u).re + normSq t * (form E v v).re +
        (s.conj * t * (form E u v + (form E v u).conj)).re := by
  simp only [form, apply_comb, dot_comb_left, dot_comb_right]
  simp [normSq, Gauss.conj]
  grind

theorem norm2_comb (s t : Gauss) (u v : Vec) (h : dot u v = 0) :
    norm2 (comb s t u v) = normSq s * norm2 u + normSq t * norm2 v := by
  have c : dot v u = 0 := by
    have hr := congrArg Gauss.re h
    have hi := congrArg Gauss.im h
    ext <;> simp [dot, sum4, Gauss.conj] at hr hi ⊢ <;> grind
  simp only [norm2, dot_comb_left, dot_comb_right, h, c]
  simp [normSq, Gauss.conj]
  grind

/-- `0 ≤ E ≤ I` come forma quadratica sui vettori razionali di Gauss. -/
structure Effect (E : Mat) : Prop where
  nonneg : ∀ v, 0 ≤ (form E v v).re
  le_one : ∀ v, (form E v v).re ≤ norm2 v

private theorem psd2 (P Q : Rat) (f : Gauss)
    (h : ∀ s t : Gauss, 0 ≤ normSq s * P + normSq t * Q + (s.conj * t * f).re) :
    0 ≤ P ∧ 0 ≤ Q ∧ normSq f ≤ 4 * (P * Q) := by
  have hP : 0 ≤ P := by
    have := h 1 0
    simp [normSq, Gauss.conj] at this
    grind
  have hQ : 0 ≤ Q := by
    have := h 0 1
    simp [normSq, Gauss.conj] at this
    grind
  refine ⟨hP, hQ, ?_⟩
  have a1 := h f ⟨-(2 * P), 0⟩
  have a2 := h ⟨2 * Q, 0⟩ (-f.conj)
  have a3 := h f ⟨-1, 0⟩
  simp [normSq, Gauss.conj] at a1 a2 a3 ⊢
  apply Rat.not_lt.mp
  intro lt
  rcases (Rat.le_iff_lt_or_eq.mp hP) with p | p
  · have := Rat.mul_pos p (show 0 < f.re * f.re + f.im * f.im - 4 * (P * Q) by grind)
    grind
  · rcases (Rat.le_iff_lt_or_eq.mp hQ) with q | q
    · have := Rat.mul_pos q (show 0 < f.re * f.re + f.im * f.im - 4 * (P * Q) by grind)
      grind
    · subst p
      subst q
      clear a1 a2 h
      have e : (f.re * -1 - 0) * f.re - (0 + -f.im * -1) * f.im =
          -(f.re * f.re + f.im * f.im) := by grind
      rw [e] at a3
      grind

private theorem mul_le {x y z w : Rat} (x0 : 0 ≤ x) (z0 : 0 ≤ z) (xy : x ≤ y) (zw : z ≤ w) :
    x * z ≤ y * w := by
  have := Rat.mul_nonneg (show 0 ≤ y - x by grind) (show 0 ≤ w by grind)
  have := Rat.mul_nonneg x0 (show 0 ≤ w - z by grind)
  grind

/-- Compressione di un effetto su due vettori ortogonali: il termine misto
non supera la metà del prodotto delle norme. È il limite di Helstrom su un
sottospazio di dimensione due, in forma quadrata. -/
theorem compress (E : Mat) (hE : Effect E) (u v : Vec) (h : dot u v = 0) :
    normSq (form E u v + (form E v u).conj) ≤ norm2 u * norm2 v := by
  generalize hf : form E u v + (form E v u).conj = f
  have lo := psd2 (form E u u).re (form E v v).re f (by
    intro s t
    have := hE.nonneg (comb s t u v)
    rw [form_comb, hf] at this
    exact this)
  have up := psd2 (norm2 u - (form E u u).re) (norm2 v - (form E v v).re) (-f) (by
    intro s t
    have := hE.le_one (comb s t u v)
    rw [form_comb, hf, norm2_comb s t u v h] at this
    simp only [Gauss.re_mul, Gauss.re_neg, Gauss.im_neg] at this ⊢
    grind)
  obtain ⟨P0, Q0, l⟩ := lo
  obtain ⟨P1, Q1, r⟩ := up
  have nf : normSq (-f) = normSq f := by simp [normSq]; grind
  rw [nf] at r
  generalize (form E u u).re = P at *
  generalize (form E v v).re = Q at *
  generalize norm2 u = M at *
  generalize norm2 v = N at *
  generalize hA : normSq f = A at *
  have A0 : 0 ≤ A := hA ▸ normSq_nonneg f
  have M0 : 0 ≤ M := by grind
  have N0 : 0 ≤ N := by grind
  have big := mul_le A0 A0 l r
  have s1 := sq_nonneg (M - 2 * P)
  have s2 := sq_nonneg (N - 2 * Q)
  have b1 := mul_le (Rat.mul_nonneg P0 P1) (Rat.mul_nonneg Q0 Q1)
    (show P * (M - P) ≤ M * M / 4 by grind) (show Q * (N - Q) ≤ N * N / 4 by grind)
  apply le_of_sq (Rat.mul_nonneg M0 N0)
  grind

/-! ## Due copie -/

def half (z : Gauss) : Gauss := ⟨z.re / 2, z.im / 2⟩

/-- `ρ_a = [[1, conj a], [a, 1]] / 2`. -/
def qubit (a : Gauss) : Fin 2 → Fin 2 → Gauss := fun i j =>
  if i = j then ⟨1 / 2, 0⟩ else if i = 0 then half a.conj else half a

def hi (i : Fin 4) : Fin 2 := ⟨i.val / 2, by omega⟩
def lo (i : Fin 4) : Fin 2 := ⟨i.val % 2, by omega⟩

/-- Prodotto tensore: l'indice è `2 · primo + secondo`. -/
def kron (A B : Fin 2 → Fin 2 → Gauss) : Mat := fun i j =>
  A (hi i) (hi j) * B (lo i) (lo j)

/-- Due copie indipendenti. -/
def pair (a : Gauss) : Mat := kron (qubit a) (qubit a)

/-- `Re Tr(ρ E)`. -/
def tr (ρ E : Mat) : Rat := (sum4 fun i => sum4 fun j => ρ i j * E j i).re

/-- Somma dei due errori quando `E` accetta `ρ`. -/
def errorSum2 (ρ σ E : Mat) : Rat := (1 - tr ρ E) + tr σ E

/-- `u = (conj δ, 0, 0, δ)` con `δ = a − b`. -/
def dvec (a b : Gauss) : Vec := fun i =>
  if i = 0 then (a - b).conj else if i = 3 then a - b else 0

/-- `v = (conj σ, 2, 2, σ)` con `σ = a + b`. -/
def svec (a b : Gauss) : Vec := fun i =>
  if i = 0 then (a + b).conj else if i = 3 then a + b else 2

@[simp] private theorem hi0 : hi 0 = 0 := rfl
@[simp] private theorem hi1 : hi 1 = 0 := rfl
@[simp] private theorem hi2 : hi 2 = 1 := rfl
@[simp] private theorem hi3 : hi 3 = 1 := rfl
@[simp] private theorem lo0 : lo 0 = 0 := rfl
@[simp] private theorem lo1 : lo 1 = 1 := rfl
@[simp] private theorem lo2 : lo 2 = 0 := rfl
@[simp] private theorem lo3 : lo 3 = 1 := rfl

/-- `8 Tr(Δ E) = 2 Re ⟨u, E v⟩` per `E` hermitiano; qui senza ipotesi su `E`. -/
private theorem gap (a b : Gauss) (h : normSq a = normSq b) (E : Mat) :
    8 * (tr (pair a) E - tr (pair b) E) =
      (form E (dvec a b) (svec a b) + (form E (svec a b) (dvec a b)).conj).re := by
  simp [tr, pair, kron, qubit, half, form, dot, apply, sum4, dvec, svec, Gauss.conj,
    normSq] at h ⊢
  grind

private theorem ortho (a b : Gauss) (h : normSq a = normSq b) :
    dot (dvec a b) (svec a b) = 0 := by
  ext <;> simp [dot, sum4, dvec, svec, Gauss.conj, normSq] at h ⊢ <;> grind

private theorem norm_d (a b : Gauss) : norm2 (dvec a b) = 2 * normSq (a - b) := by
  simp [norm2, dot, sum4, dvec, Gauss.conj, normSq]
  grind

private theorem norm_s (a b : Gauss) : norm2 (svec a b) = 2 * normSq (a + b) + 8 := by
  simp [norm2, dot, sum4, svec, Gauss.conj, normSq]
  grind

/-- Due copie di uguale visibilità, effetto collettivo qualunque. -/
theorem collective_two (a b : Gauss) (h : normSq a = normSq b) (E : Mat) (hE : Effect E) :
    let W := errorSum2 (pair a) (pair b) E
    16 * ((1 - W) * (1 - W)) ≤ normSq (a - b) * (4 + normSq (a + b)) := by
  intro W
  have c := compress E hE (dvec a b) (svec a b) (ortho a b h)
  have g := gap a b h E
  rw [norm_d, norm_s] at c
  have e : 1 - W = tr (pair a) E - tr (pair b) E := by simp only [W, errorSum2]; grind
  rw [e]
  generalize form E (dvec a b) (svec a b) + (form E (svec a b) (dvec a b)).conj = f at c g
  have i := sq_nonneg f.im
  have t : tr (pair a) E - tr (pair b) E = f.re / 8 := by grind
  rw [t]
  simp only [normSq] at c ⊢
  grind

private theorem phase_data (g z w : Gauss) (hz : normSq z = 1) (hw : normSq w = 1) :
    normSq (g * z) = normSq (g * w) ∧
      normSq (g * z - g * w) = normSq g * normSq (z - w) ∧
      normSq (g * z + g * w) = 4 * normSq g - normSq g * normSq (z - w) := by
  have d : g * z - g * w = g * (z - w) := by ext <;> simp <;> grind
  have p := Universe.LocalRecovery.parallelogram (g * z) (g * w)
  rw [d] at p ⊢
  simp only [normSq_mul, hz, hw] at p ⊢
  refine ⟨trivial, trivial, ?_⟩
  grind

/-- Forma di fase: con `κ = V² |z − w|² / 4` ogni effetto su due copie
soddisfa `(1 − W)² ≤ κ (1 + V² − κ)`. -/
theorem collective_phase (g z w : Gauss) (hz : normSq z = 1) (hw : normSq w = 1)
    (E : Mat) (hE : Effect E) :
    let k := normSq g * normSq (z - w) / 4
    let W := errorSum2 (pair (g * z)) (pair (g * w)) E
    (1 - W) * (1 - W) ≤ k * (1 + normSq g - k) := by
  intro k W
  obtain ⟨e, d, s⟩ := phase_data g z w hz hw
  have h := collective_two (g * z) (g * w) e E hE
  rw [d, s] at h
  change 16 * ((1 - W) * (1 - W)) ≤ _ at h
  simp only [k]
  grind

/-- Il limite moltiplicativo delle quadrature adattive, `n = 2`, vale per
ogni effetto collettivo. -/
theorem collective_sharp (g z w : Gauss) (hg : normSq g ≤ 1) (hz : normSq z = 1)
    (hw : normSq w = 1) (E : Mat) (hE : Effect E) :
    let k := normSq g * normSq (z - w) / 4
    let W := errorSum2 (pair (g * z)) (pair (g * w)) E
    (1 - W) * (1 - W) ≤ 1 - AdaptivePhase.survival k 2 := by
  intro k W
  have h := collective_phase g z w hz hw E hE
  change (1 - W) * (1 - W) ≤ k * (1 + normSq g - k) at h
  have k0 : 0 ≤ k := by
    have := Rat.mul_nonneg (normSq_nonneg g) (normSq_nonneg (z - w))
    simp only [k]
    grind
  have m := Rat.mul_nonneg k0 (show 0 ≤ 1 - normSq g by grind)
  simp only [AdaptivePhase.survival]
  grind

/-- Il limite lineare con `n = 2` e un maggiorante `T` di `V²`. -/
theorem collective_samples (g z w : Gauss) (T : Rat) (hT : normSq g ≤ T)
    (hg : normSq g ≤ 1) (hz : normSq z = 1) (hw : normSq w = 1) (E : Mat) (hE : Effect E) :
    let W := errorSum2 (pair (g * z)) (pair (g * w)) E
    4 * ((1 - W) * (1 - W)) ≤ 2 * (T * normSq (z - w)) := by
  intro W
  have h := collective_sharp g z w hg hz hw E hE
  change (1 - W) * (1 - W) ≤ _ at h
  have b := Rat.mul_le_mul_of_nonneg_right hT (normSq_nonneg (z - w))
  have s := sq_nonneg (normSq g * normSq (z - w) / 4)
  simp only [AdaptivePhase.survival] at h
  grind

/-- Stati antipodali: la seconda copia non migliora il limite di una copia. -/
theorem antipodal (a : Gauss) (E : Mat) (hE : Effect E) :
    let W := errorSum2 (pair a) (pair (-a)) E
    (1 - W) * (1 - W) ≤ normSq a := by
  intro W
  have e : normSq a = normSq (-a) := by simp [normSq]; grind
  have h := collective_two a (-a) e E hE
  have d : normSq (a - -a) = 4 * normSq a := by simp [normSq]; grind
  have s : normSq (a + -a) = 0 := by simp [normSq]; grind
  rw [d, s] at h
  change 16 * ((1 - W) * (1 - W)) ≤ _ at h
  grind

/-! ## Testimoni razionali -/

/-- `|x⟩⟨x| / n`. -/
def proj (x : Vec) (n : Rat) : Mat := fun i j =>
  ⟨(x i * (x j).conj).re / n, (x i * (x j).conj).im / n⟩

private theorem proj_form (x v : Vec) (n : Rat) :
    (form (proj x n) v v).re = normSq (dot x v) / n := by
  simp [form, proj, dot, apply, sum4, Gauss.conj, normSq]
  grind

private theorem cauchy (x v : Vec) : normSq (dot x v) ≤ norm2 x * norm2 v := by
  have h01 := normSq_nonneg (x 0 * v 1 - x 1 * v 0)
  have h02 := normSq_nonneg (x 0 * v 2 - x 2 * v 0)
  have h03 := normSq_nonneg (x 0 * v 3 - x 3 * v 0)
  have h12 := normSq_nonneg (x 1 * v 2 - x 2 * v 1)
  have h13 := normSq_nonneg (x 1 * v 3 - x 3 * v 1)
  have h23 := normSq_nonneg (x 2 * v 3 - x 3 * v 2)
  simp [norm2, dot, sum4, Gauss.conj, normSq] at *
  grind

/-- Un proiettore di rango uno è un effetto. -/
theorem proj_effect (x : Vec) (n : Rat) (hn : norm2 x = n) (pos : 0 < n) :
    Effect (proj x n) := by
  have ne : n ≠ 0 := by grind
  have inv : 0 ≤ n⁻¹ := by
    apply Rat.not_lt.mp
    intro lt
    have := Rat.mul_pos pos (show 0 < -n⁻¹ by grind)
    grind
  constructor
  · intro v
    rw [proj_form, Rat.div_def]
    exact Rat.mul_nonneg (normSq_nonneg _) inv
  · intro v
    rw [proj_form, Rat.div_def]
    have c := cauchy x v
    rw [hn] at c
    have m := Rat.mul_nonneg (show 0 ≤ n * norm2 v - normSq (dot x v) by grind) inv
    have e : (n * norm2 v - normSq (dot x v)) * n⁻¹ = norm2 v - normSq (dot x v) * n⁻¹ := by
      grind
    rw [e] at m
    grind

/-- Vettore di quattro componenti. -/
def vec (x0 x1 x2 x3 : Gauss) : Vec := fun i =>
  if i = 0 then x0 else if i = 1 then x1 else if i = 2 then x2 else x3

/-- `|++⟩⟨++|`: entrambe le copie danno `+1` lungo X. È un effetto prodotto. -/
def bothPlus : Mat := proj (vec 1 1 1 1) 4

theorem bothPlus_effect : Effect bothPlus :=
  proj_effect _ _ (by decide +kernel) (by decide +kernel)

/-- Una copia: la quadratura Y raggiunge il limite per `a = (3 + i)/4`,
`b = (3 − i)/4`. -/
theorem single_attained :
    let a : Gauss := ⟨3/4, 1/4⟩
    let b : Gauss := ⟨3/4, -1/4⟩
    let W := errorSum a b EffectsGeneral.yPlus
    W = 3/4 ∧ 4 * ((1 - W) * (1 - W)) = normSq (a - b) := by
  decide +kernel

/-- L'effetto collettivo ottimale per `a = (3 + i)/4`, `b = (3 − i)/4`. -/
def best : Mat := proj (vec ⟨3, -5⟩ 4 4 ⟨3, 5⟩) 100

theorem best_effect : Effect best :=
  proj_effect _ _ (by decide +kernel) (by decide +kernel)

/-- Il limite collettivo è raggiunto: `1 − W = 5/16`, contro `1/4` con una copia. -/
theorem collective_attained :
    let a : Gauss := ⟨3/4, 1/4⟩
    let b : Gauss := ⟨3/4, -1/4⟩
    let W := errorSum2 (pair a) (pair b) best
    W = 11/16 ∧ 16 * ((1 - W) * (1 - W)) = normSq (a - b) * (4 + normSq (a + b)) := by
  decide +kernel

/-- Due quadrature adattive raggiungono lo stesso valore: prima Y, poi
`(±3 + 4i)/5` secondo l'esito. Qui `g = (3 + i)/4`, `z = 1`, `w = (4 − 3i)/5`,
cioè `g z = (3 + i)/4` e `g w = (3 − i)/4`. Il limite `adaptive_sharp` dà
solo `(1 − W)² ≤ 31/256`; il valore vero è `25/256`. -/
theorem adaptive_attains :
    let first : Quadrature := ⟨Gauss.i, by decide +kernel⟩
    let up : Quadrature := ⟨⟨3/5, 4/5⟩, by decide +kernel⟩
    let down : Quadrature := ⟨⟨-3/5, 4/5⟩, by decide +kernel⟩
    let gain : Gauss := ⟨3/4, 1/4⟩
    let w : Gauss := ⟨4/5, -3/5⟩
    let choose : List Bool → Quadrature := fun h =>
      if h == [] then first else if h == [true] then up else down
    let W := AdaptivePhase.risk choose gain 1 w
      (fun h => h == [false, false] || h == [true, false]) 2 [] 1 1
    gain * 1 = ⟨3/4, 1/4⟩ ∧ gain * w = ⟨3/4, -1/4⟩ ∧ W = 11/16 ∧
      (1 - W) * (1 - W) = 25/256 ∧
      1 - AdaptivePhase.survival (normSq gain * normSq (1 - w) / 4) 2 = 31/256 := by
  decide +kernel

/-- `g = 3/5`, `z = 1`, `w = −1`: su due copie `1 − W ≤ 3/5`, raggiunto
dall'effetto prodotto `|++⟩⟨++|`. È il valore di una copia sola. -/
theorem antipodal_point :
    let a : Gauss := ⟨3/5, 0⟩
    let W := errorSum2 (pair a) (pair (-a)) bothPlus
    W = 2/5 ∧ (1 - W) * (1 - W) = normSq a := by
  decide +kernel

/-- `g = 3/5`, `z = 1`, `w = (3 + 4i)/5`: il limite collettivo vale
`1449/15625`, che non è un quadrato razionale. Una strategia adattiva
razionale dà `1 − W = 2472/8125`, appena sotto. -/
theorem bracket_point :
    let first : Quadrature := ⟨⟨5/13, -12/13⟩, by decide +kernel⟩
    let up : Quadrature := ⟨⟨4/5, -3/5⟩, by decide +kernel⟩
    let down : Quadrature := ⟨⟨0, -1⟩, by decide +kernel⟩
    let gain : Gauss := ⟨3/5, 0⟩
    let w : Gauss := ⟨3/5, 4/5⟩
    let choose : List Bool → Quadrature := fun h =>
      if h == [] then first else if h == [true] then up else down
    let W := AdaptivePhase.risk choose gain 1 w
      (fun h => h == [false, false] || h == [true, false]) 2 [] 1 1
    let k := normSq gain * normSq (1 - w) / 4
    W = 5653/8125 ∧ k * (1 + normSq gain - k) = 1449/15625 ∧
      (1 - W) * (1 - W) < 1449/15625 ∧ 1446/15625 < (1 - W) * (1 - W) := by
  decide +kernel

/-- Senza moduli uguali il limite lineare con costante 2 è falso anche per
un effetto prodotto: `a = 1`, `b = 0` e `|++⟩⟨++|`. -/
theorem unequal_modulus :
    let W := errorSum2 (pair 1) (pair 0) bothPlus
    W = 1/4 ∧ 2 * normSq ((1 : Gauss) - 0) < 4 * ((1 - W) * (1 - W)) := by
  decide +kernel

/-! ## Copie correlate -/

/-- Traccia parziale sulla seconda copia. -/
def first (M : Mat) : Fin 2 → Fin 2 → Gauss := fun i j =>
  if i = 0 then (if j = 0 then M 0 0 + M 1 1 else M 0 2 + M 1 3)
  else (if j = 0 then M 2 0 + M 3 1 else M 2 2 + M 3 3)

/-- Traccia parziale sulla prima copia. -/
def second (M : Mat) : Fin 2 → Fin 2 → Gauss := fun i j =>
  if i = 0 then (if j = 0 then M 0 0 + M 2 2 else M 0 1 + M 2 3)
  else (if j = 0 then M 1 0 + M 3 2 else M 1 1 + M 3 3)

/-- Coppia entangled con marginali di coerenza `3/5`. -/
def twinPlus : Mat := proj (vec 3 1 1 3) 20
/-- Coppia entangled con marginali di coerenza `−3/5`. -/
def twinMinus : Mat := proj (vec 1 (-3) (-3) 1) 20

theorem twinPlus_effect : Effect twinPlus :=
  proj_effect _ _ (by decide +kernel) (by decide +kernel)

/-- Copie correlate: ogni marginale è la copia singola di coerenza `±3/5`,
ma i due stati congiunti sono ortogonali e l'errore è zero. Il limite per
copie indipendenti, `(1 − W)² ≤ 9/25`, non vale. -/
theorem entangled_copies :
    let a : Gauss := ⟨3/5, 0⟩
    first twinPlus = qubit a ∧ second twinPlus = qubit a ∧
      first twinMinus = qubit (-a) ∧ second twinMinus = qubit (-a) ∧
      tr twinPlus (fun i j => if i = j then 1 else 0) = 1 ∧
      tr twinMinus (fun i j => if i = j then 1 else 0) = 1 ∧
      errorSum2 twinPlus twinMinus twinPlus = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; revert i j; decide +kernel
  · funext i j; revert i j; decide +kernel
  · funext i j; revert i j; decide +kernel
  · funext i j; revert i j; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def scale (r : Rat) (z : Gauss) : Gauss := ⟨r * z.re, r * z.im⟩

/-- Miscela classica nella base X: `3/5 |++⟩ + 1/5 |+−⟩ + 1/5 |−+⟩`. -/
def sharedPlus : Mat := fun i j =>
  scale (3/5) (proj (vec 1 1 1 1) 4 i j) + scale (1/5) (proj (vec 1 (-1) 1 (-1)) 4 i j) +
    scale (1/5) (proj (vec 1 1 (-1) (-1)) 4 i j)

/-- Miscela classica nella base X: `1/5 |++⟩ + 4/5 |−−⟩`. -/
def sharedMinus : Mat := fun i j =>
  scale (1/5) (proj (vec 1 1 1 1) 4 i j) + scale (4/5) (proj (vec 1 (-1) (-1) 1) 4 i j)

/-- `|−−⟩⟨−−|`: entrambe le copie danno `−1` lungo X. -/
def bothMinus : Mat := proj (vec 1 (-1) (-1) 1) 4

theorem bothMinus_effect : Effect bothMinus :=
  proj_effect _ _ (by decide +kernel) (by decide +kernel)

/-- Basta una correlazione classica, letta con X su ogni copia: i marginali
sono le copie di coerenza `±3/5`, ma `(1 − W)² = 16/25` supera sia `9/25`
sia il limite adattivo `369/625`. -/
theorem classical_copies :
    let a : Gauss := ⟨3/5, 0⟩
    let W := errorSum2 sharedMinus sharedPlus bothMinus
    first sharedPlus = qubit a ∧ second sharedPlus = qubit a ∧
      first sharedMinus = qubit (-a) ∧ second sharedMinus = qubit (-a) ∧
      W = 1/5 ∧ normSq a < (1 - W) * (1 - W) ∧
      1 - AdaptivePhase.survival (normSq a * normSq ((1 : Gauss) - (-1)) / 4) 2 <
        (1 - W) * (1 - W) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; revert i j; decide +kernel
  · funext i j; revert i j; decide +kernel
  · funext i j; revert i j; decide +kernel
  · funext i j; revert i j; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Universe.CollectiveMeasurements
