/-
Completezza dei certificati del limite superiore, con due parole accessibili.

`Universe.VisibilityBounds.upper` dà un limite `A B` per ogni fattorizzazione
della matrice incrociata. Qui si dimostra che, per una matrice 2×2 su ℚ(i),
le fattorizzazioni razionali scendono vicino a `F + 2√D` quanto si vuole: per
ogni razionale `s > 0` con `D ≤ s²` c'è una fattorizzazione esplicita di costo
al più `F + 2s` (`certificate`). Con `Universe.RationalCut.cut` i costi dei
certificati e i guadagni delle porte hanno lo stesso taglio (`cut`, `no_gap`).
Nessuna radice reale.
-/
import Universe.RationalCut

namespace Universe.CertificateCut

open Universe.Ring Universe.LocalRecovery Universe.RationalRecovery Universe.VisibilityBounds
open Universe.VisibilityOptimum Universe.RationalCut
open Universe.JointReaders (sq_nonneg)

/-- Taglio superiore stretto di `F + 2√D`, scritto senza radici. -/
def Above (G : Matrix 2) (q : Rat) : Prop :=
  frobenius G < q ∧ 4 * detNorm G < (q - frobenius G) * (q - frobenius G)

/-- `Δ = D + sF + s²`, il determinante di `G G† + s`. -/
def scale (G : Matrix 2) (s : Rat) : Rat := detNorm G + s * frobenius G + s * s

/-- `N = s G + det G · conj(cof G)`, cioè `Δ (G G† + s)⁻¹ G`. -/
def numer (G : Matrix 2) (s : Rat) : Matrix 2 := fun i j =>
  (⟨s, 0⟩ : Gauss) * G i j + det G * (cofactor G i j).conj

theorem scale_pos (G : Matrix 2) (s : Rat) (hs : 0 < s) : 0 < scale G s := by
  have a : 0 ≤ detNorm G := normSq_nonneg _
  have b := Rat.mul_nonneg (Rat.le_of_lt hs) (frobenius_nonneg G)
  have c := Rat.mul_pos hs hs
  unfold scale
  grind

/-- La colonna `l` di `G`, coniugata. -/
def column (G : Matrix 2) (l : Fin 2) : Col 2 := fun i => (G i l).conj

/-- Il vettore di base `l`. -/
def basis (l : Fin 2) : Col 2 := fun i => if i = l then 1 else 0

/-- `y = x N` per un vettore `x`. -/
def image (G : Matrix 2) (s : Rat) (x : Col 2) : Col 2 := fun j =>
  x 0 * numer G s 0 j + x 1 * numer G s 1 j

/-- I quattro termini: le due colonne di `G` con peso `1/Δ` e i due vettori di
base con peso `s/Δ`. -/
def terms (G : Matrix 2) (s : Rat) (hs : 0 < s) : List (Term 2) :=
  [⟨column G 0, image G s (column G 0), (scale G s)⁻¹, Rat.inv_pos.mpr (scale_pos G s hs)⟩,
   ⟨column G 1, image G s (column G 1), (scale G s)⁻¹, Rat.inv_pos.mpr (scale_pos G s hs)⟩,
   ⟨basis 0, image G s (basis 0), s * (scale G s)⁻¹,
     Rat.mul_pos hs (Rat.inv_pos.mpr (scale_pos G s hs))⟩,
   ⟨basis 1, image G s (basis 1), s * (scale G s)⁻¹,
     Rat.mul_pos hs (Rat.inv_pos.mpr (scale_pos G s hs))⟩]

private theorem ip (x y : Col 2) :
    inner x y = (x 0).conj * y 0 + ((x 1).conj * y 1 + 0) := rfl

/-- `(G G† + s) N = Δ G`, elemento per elemento. -/
private theorem product (G : Matrix 2) (s : Rat) (i j : Fin 2) :
    G i 0 * image G s (column G 0) j + G i 1 * image G s (column G 1) j +
      (⟨s, 0⟩ : Gauss) * numer G s i j = (⟨scale G s, 0⟩ : Gauss) * G i j := by
  have hi : i = 0 ∨ i = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  have c00 : cofactor G 0 0 = G 1 1 := rfl
  have c01 : cofactor G 0 1 = -G 1 0 := rfl
  have c10 : cofactor G 1 0 = -G 0 1 := rfl
  have c11 : cofactor G 1 1 = G 0 0 := rfl
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
  · simp only [image, column, numer, c00, c01, c10, c11, scale, detNorm, frobenius, det]
    generalize G 0 0 = a, G 0 1 = b, G 1 0 = c, G 1 1 = d
    ext <;> simp [normSq, Gauss.conj] <;> grind

private theorem image_basis (G : Matrix 2) (s : Rat) (i j : Fin 2) :
    (basis 0 i).conj * image G s (basis 0) j + (basis 1 i).conj * image G s (basis 1) j =
      numer G s i j := by
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;>
  · simp only [image, basis]
    generalize numer G s 0 j = a, numer G s 1 j = b
    ext <;> simp [Gauss.conj] <;> grind

/-- La fattorizzazione ricostruisce `G` esattamente. -/
theorem terms_cross (G : Matrix 2) (s : Rat) (hs : 0 < s) : cross (terms G s hs) = G := by
  funext i j
  have p := product G s i j
  have b := image_basis G s i j
  have k := Rat.inv_mul_cancel _ (Rat.ne_of_gt (scale_pos G s hs))
  change (⟨(scale G s)⁻¹, 0⟩ : Gauss) * ((column G 0 i).conj * image G s (column G 0) j) +
    ((⟨(scale G s)⁻¹, 0⟩ : Gauss) * ((column G 1 i).conj * image G s (column G 1) j) +
    ((⟨s * (scale G s)⁻¹, 0⟩ : Gauss) * ((basis 0 i).conj * image G s (basis 0) j) +
    ((⟨s * (scale G s)⁻¹, 0⟩ : Gauss) * ((basis 1 i).conj * image G s (basis 1) j) + 0))) = G i j
  rw [← b] at p
  simp only [column] at p ⊢
  generalize image G s (column G 0) j = y0, image G s (column G 1) j = y1,
    (basis 0 i).conj * image G s (basis 0) j = z0,
    (basis 1 i).conj * image G s (basis 1) j = z1, scale G s = Δ at p k ⊢
  have pr := congrArg Gauss.re p
  have pi := congrArg Gauss.im p
  simp at pr pi
  ext <;> simp [Gauss.conj] <;> grind

/-- Il costo sul lato `x` è `(F + 2s)/Δ`. -/
theorem cost_x (G : Matrix 2) (s : Rat) (hs : 0 < s) :
    cost Term.x (terms G s hs) = (scale G s)⁻¹ * (frobenius G + 2 * s) := by
  simp only [terms, cost, ip, column, basis, frobenius]
  generalize G 0 0 = a, G 0 1 = b, G 1 0 = c, G 1 1 = d, (scale G s)⁻¹ = k
  simp [normSq, Gauss.conj]
  grind

/-- `tr(N† (G G† + s) N) = Δ (2D + sF)`. -/
private theorem raw (G : Matrix 2) (s : Rat) :
    (inner (image G s (column G 0)) (image G s (column G 0))).re +
      (inner (image G s (column G 1)) (image G s (column G 1))).re +
      s * ((inner (image G s (basis 0)) (image G s (basis 0))).re +
        (inner (image G s (basis 1)) (image G s (basis 1))).re) =
      scale G s * (2 * detNorm G + s * frobenius G) := by
  have c00 : cofactor G 0 0 = G 1 1 := rfl
  have c01 : cofactor G 0 1 = -G 1 0 := rfl
  have c10 : cofactor G 1 0 = -G 0 1 := rfl
  have c11 : cofactor G 1 1 = G 0 0 := rfl
  simp only [ip, image, column, basis, numer, c00, c01, c10, c11, scale, detNorm, frobenius, det]
  generalize G 0 0 = a, G 0 1 = b, G 1 0 = c, G 1 1 = d
  simp [normSq, Gauss.conj]
  grind

/-- Il costo sul lato `y` è `2D + sF`. -/
theorem cost_y (G : Matrix 2) (s : Rat) (hs : 0 < s) :
    cost Term.y (terms G s hs) = 2 * detNorm G + s * frobenius G := by
  have k := Rat.inv_mul_cancel _ (Rat.ne_of_gt (scale_pos G s hs))
  have r := raw G s
  simp only [terms, cost]
  generalize (inner (image G s (column G 0)) (image G s (column G 0))).re = y0,
    (inner (image G s (column G 1)) (image G s (column G 1))).re = y1,
    (inner (image G s (basis 0)) (image G s (basis 0))).re = z0,
    (inner (image G s (basis 1)) (image G s (basis 1))).re = z1,
    scale G s = Δ at k r ⊢
  grind

/-- **Certificato.** Per `s > 0` razionale con `D ≤ s²` c'è una
fattorizzazione razionale di `G` di costo al più `F + 2s`. -/
theorem certificate (G : Matrix 2) (s : Rat) (hs : 0 < s) (h : detNorm G ≤ s * s) :
    ∃ ts : List (Term 2), cross ts = G ∧
      cost Term.x ts * cost Term.y ts ≤ frobenius G + 2 * s := by
  refine ⟨terms G s hs, terms_cross G s hs, ?_⟩
  rw [cost_x, cost_y]
  have pos := scale_pos G s hs
  have k := Rat.inv_mul_cancel _ (Rat.ne_of_gt pos)
  have f := frobenius_nonneg G
  have le : (scale G s)⁻¹ * (2 * detNorm G + s * frobenius G) ≤ (scale G s)⁻¹ * scale G s :=
    Rat.mul_le_mul_of_nonneg_left (by unfold scale; grind)
      (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  rw [k] at le
  have := Rat.mul_le_mul_of_nonneg_left le (show 0 ≤ frobenius G + 2 * s by grind)
  grind

/-- Ogni certificato costa almeno quanto il guadagno di ogni porta: il costo
non sta sotto il taglio. -/
theorem sound (G : Matrix 2) (ts : List (Term 2)) (e : cross ts = G) :
    ¬ Below G (cost Term.x ts * cost Term.y ts) := by
  intro h
  obtain ⟨W, hW, lt⟩ := beat G _ h
  have := bound W hW ts
  rw [← factor_signal, e] at this
  unfold visibilitySq at lt
  grind

/-- **Completezza.** Un razionale `q` sta strettamente sopra `F + 2√D` se e
solo se una fattorizzazione razionale di `G` ha costo minore di `q`. -/
theorem cut (G : Matrix 2) (q : Rat) :
    Above G q ↔ ∃ ts : List (Term 2), cross ts = G ∧ cost Term.x ts * cost Term.y ts < q := by
  constructor
  · rintro ⟨hF, hD⟩
    let k := (q - frobenius G) / 2
    have hk : 0 < k := by dsimp [k]; grind
    obtain ⟨r, hr, lo, hi⟩ := square_between (detNorm G) (k * k) (normSq_nonneg _)
      (by dsimp [k]; grind)
    have lt : r < k := by
      apply Classical.byContradiction
      intro hn
      have := Rat.mul_nonneg (show 0 ≤ r - k by grind) (show 0 ≤ r + k by grind)
      grind
    obtain ⟨ts, e, c⟩ := certificate G r hr (Rat.le_of_lt lo)
    exact ⟨ts, e, by dsimp [k] at lt; grind⟩
  · rintro ⟨ts, e, lt⟩
    have nb := sound G ts e
    generalize cost Term.x ts * cost Term.y ts = c at lt nb
    unfold Below at nb
    have hF : frobenius G ≤ c := by grind
    have hD : 4 * detNorm G ≤ (c - frobenius G) * (c - frobenius G) := by grind
    refine ⟨by grind, ?_⟩
    have := Rat.mul_pos (show 0 < q - c by grind) (show 0 < q + c - 2 * frobenius G by grind)
    grind

/-- Tra guadagni e certificati non c'è nessun intervallo razionale: per
`q₁ < q₂` una porta supera `q₁` oppure un certificato costa meno di `q₂`. -/
theorem no_gap (G : Matrix 2) (q₁ q₂ : Rat) (lt : q₁ < q₂) :
    (∃ W, Unitary (act W) ∧ q₁ < visibilitySq W G) ∨
      ∃ ts : List (Term 2), cross ts = G ∧ cost Term.x ts * cost Term.y ts < q₂ := by
  by_cases h : Below G q₁
  · exact Or.inl (beat G q₁ h)
  · right
    apply (cut G q₂).mp
    unfold Below at h
    have hF : frobenius G ≤ q₁ := by grind
    have hD : 4 * detNorm G ≤ (q₁ - frobenius G) * (q₁ - frobenius G) := by grind
    refine ⟨by grind, ?_⟩
    have := Rat.mul_pos (show 0 < q₂ - q₁ by grind)
      (show 0 < q₂ + q₁ - 2 * frobenius G by grind)
    grind

/-- I due tagli non si sovrappongono: nessun certificato costa meno del
guadagno di una porta. -/
theorem disjoint (G : Matrix 2) (q : Rat) : ¬ (Below G q ∧ Above G q) := by
  rintro ⟨b, hF, hD⟩
  unfold Below at b
  grind

/-- La completezza sui rami: due parole accessibili, dimensione nascosta
qualunque. Sopra il taglio c'è un certificato che limita ogni porta. -/
theorem branches_cut {m : Nat} (u v : Fin m → Col 2) (q : Rat)
    (h : Above (cross (branches u v)) q) :
    ∃ ts : List (Term 2), cross ts = cross (branches u v) ∧
      cost Term.x ts * cost Term.y ts < q ∧
      ∀ W, Unitary (act W) →
        normSq (signal u (act W ∘ v)) ≤ cost Term.x ts * cost Term.y ts := by
  obtain ⟨ts, e, lt⟩ := (cut _ q).mp h
  exact ⟨ts, e, lt, fun W hW => upper u v ts e W hW⟩

/-- Un estremo irrazionale chiuso fra due razionali: per la matrice di
`Universe.VisibilityOptimum.cutMatrix`, di estremo `1/2 + 2√2/9`, una porta
supera `81/100` e un certificato ferma ogni porta a `102/125`. -/
theorem irrational_bracket :
    (∃ W, Unitary (act W) ∧ 81 / 100 < visibilitySq W cutMatrix) ∧
      ∃ ts : List (Term 2), cross ts = cutMatrix ∧
        cost Term.x ts * cost Term.y ts ≤ 102 / 125 ∧
        ∀ W, Unitary (act W) → visibilitySq W cutMatrix ≤ cost Term.x ts * cost Term.y ts := by
  constructor
  · refine beat cutMatrix _ (Or.inr ?_)
    rw [cut_invariants.1, cut_invariants.2]
    decide +kernel
  · obtain ⟨ts, e, c⟩ := certificate cutMatrix (79 / 500) (by decide +kernel)
      (by rw [cut_invariants.2]; decide +kernel)
    rw [cut_invariants.1] at c
    refine ⟨ts, e, Rat.le_trans c (by decide +kernel), fun W hW => ?_⟩
    have := bound W hW ts
    rw [← factor_signal, e] at this
    exact this

end Universe.CertificateCut
