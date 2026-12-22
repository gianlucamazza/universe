/-
Dal guadagno alla coerenza osservabile del sistema.

Lo stato congiunto è `α|0⟩u + β|1⟩v`, con una colonna accessibile per ogni
parola nascosta. Una porta controllata agisce sulle colonne del ramo 1.
Tracciando tutti i registri si ottiene la matrice `2×2` del sistema: la sua
antidiagonale è `β conj(α) ⟨u|U v⟩`. Il guadagno di `RationalRecovery` è
quindi una quantità misurabile, senza ulteriori ipotesi.
-/
import Universe.Recoverability

namespace Universe.Coherence

open Universe.Ring Universe.RationalRecovery Universe.VisibilityBounds Universe.Recoverability
open Universe.LocalRecovery (normSq normSq_mul)

variable {n m : Nat}

def amp (α β : Gauss) (s : Bool) : Gauss := if s then β else α

/-- Ampiezza del sistema `s`, della parola nascosta `b` e di quella accessibile. -/
def joint (α β : Gauss) (u v : Fin m → Col n) (s : Bool) (b : Fin m) : Col n :=
  fun a => (if s then v b a else u b a) * amp α β s

/-- La porta tocca le colonne accessibili solo se il sistema è in `1`. -/
def recover (U : Col n → Col n) (ψ : Bool → Fin m → Col n) (s : Bool) (b : Fin m) : Col n :=
  if s then U (ψ s b) else ψ s b

/-- Matrice ridotta del sistema: traccia sui registri nascosti e accessibili. -/
def system (ψ : Bool → Fin m → Col n) (s t : Bool) : Gauss :=
  total (List.finRange m) fun b => total (List.finRange n) fun a => ψ s b a * (ψ t b a).conj

private theorem scaled {U : Col n → Col n} (h : Unitary U) (y : Col n) (a : Gauss) :
    U (fun i => y i * a) = fun i => U y i * a := by
  have e (z : Col n) : (fun i => z i * a) = diff z z (1 - a) := by
    funext i; ext <;> simp [diff] <;> grind
  rw [e, linear h, ← e]

theorem recover_joint {U : Col n → Col n} (h : Unitary U) (α β : Gauss) (u v : Fin m → Col n) :
    recover U (joint α β u v) = joint α β u (U ∘ v) := by
  funext s b
  cases s
  · rfl
  · exact scaled h (v b) β

private theorem system_joint (α β : Gauss) (u v : Fin m → Col n) (s t : Bool) :
    system (joint α β u v) s t =
      amp α β s * (amp α β t).conj * signal (if t then v else u) (if s then v else u) := by
  unfold system
  rw [signal_eq, ← total_mul]
  apply total_congr
  intro b _
  rw [inner_eq, ← total_mul]
  apply total_congr
  intro a _
  cases s <;> cases t <;> simp only [joint] <;> ext <;> simp [Gauss.conj] <;> grind

private theorem signal_unitary {U : Col n → Col n} (h : Unitary U) (v : Fin m → Col n) :
    signal (U ∘ v) (U ∘ v) = signal v v := by
  rw [signal_eq, signal_eq]
  exact total_congr _ _ _ fun b _ => h.1 _ _

/-- Le entrate del sistema dopo la porta. La diagonale non si muove. -/
theorem bridge {U : Col n → Col n} (h : Unitary U) (α β : Gauss) (u v : Fin m → Col n) :
    let ρ := system (recover U (joint α β u v))
    ρ true false = β * α.conj * signal u (U ∘ v) ∧
    ρ false true = (ρ true false).conj ∧
    ρ false false = α * α.conj * signal u u ∧
    ρ true true = β * β.conj * signal v v := by
  simp only [recover_joint h, system_joint]
  refine ⟨rfl, ?_, rfl, ?_⟩
  · have e : signal (U ∘ v) u = (signal u (U ∘ v)).conj := by
      rw [signal_eq, signal_eq]
      induction List.finRange m with
      | nil => exact (show (0 : Gauss) = Gauss.conj 0 by decide +kernel)
      | cons b s ih =>
        change inner _ _ + total s _ = (inner _ _ + total s _).conj
        rw [ih, symm]
        ext <;> simp [Gauss.conj] <;> grind
    simp only [amp, ite_true, ite_false, Bool.false_eq_true]
    rw [e]
    ext <;> simp [Gauss.conj] <;> grind
  · simp only [amp, ite_true]
    rw [signal_unitary h]

/-- Modulo quadro della coerenza: i pesi dei rami per la visibilità quadratica. -/
theorem coherence_sq {U : Col n → Col n} (h : Unitary U) (α β : Gauss) (u v : Fin m → Col n) :
    normSq (system (recover U (joint α β u v)) true false) =
      normSq α * normSq β * normSq (signal u (U ∘ v)) := by
  rw [(bridge h α β u v).1, normSq_mul, normSq_mul]
  have : normSq α.conj = normSq α := by simp [normSq, Gauss.conj]; grind
  rw [this]
  grind

/-- Purezza del sistema dopo la porta, per rami normalizzati. -/
theorem purity {U : Col n → Col n} (h : Unitary U) (α β : Gauss) (u v : Fin m → Col n)
    (hu : signal u u = 1) (hv : signal v v = 1) :
    let ρ := system (recover U (joint α β u v))
    ρ false false * ρ false false + ρ false true * ρ true false +
      (ρ true false * ρ false true + ρ true true * ρ true true) =
    ⟨normSq α * normSq α + normSq β * normSq β +
      2 * (normSq α * normSq β * normSq (signal u (U ∘ v))), 0⟩ := by
  intro ρ
  obtain ⟨_, h2, h3, h4⟩ := bridge h α β u v
  have hc := coherence_sq h α β u v
  change ρ false true = (ρ true false).conj at h2
  change ρ false false = _ at h3
  change ρ true true = _ at h4
  change normSq (ρ true false) = _ at hc
  rw [h2, h3, h4, hu, hv, ← hc]
  ext <;> simp [Gauss.conj, normSq] <;> grind

private theorem amp_ne {α β : Gauss} (ha : α ≠ 0) (hb : β ≠ 0) : β * α.conj ≠ 0 := by
  intro h
  have k := congrArg normSq h
  rw [normSq_mul, show normSq α.conj = normSq α by simp [normSq, Gauss.conj]; grind,
    show normSq 0 = 0 by decide +kernel] at k
  rcases Rat.mul_eq_zero.mp k with e | e
  · exact hb (Gauss.normSq_eq_zero e)
  · exact ha (Gauss.normSq_eq_zero e)

/-- Una porta fa riapparire coerenza se e solo se il resto non è un registro perfetto. -/
theorem coherence_iff {α β : Gauss} (ha : α ≠ 0) (hb : β ≠ 0) (u v : Fin m → Col n) :
    (∃ U, Unitary U ∧ system (recover U (joint α β u v)) true false ≠ 0) ↔ ¬ Blind u v := by
  rw [← signal_iff]
  constructor
  · rintro ⟨U, hU, ne⟩
    refine ⟨U, hU, fun z => ne ?_⟩
    rw [(bridge hU α β u v).1, z, Gauss.mul_zero]
  · rintro ⟨U, hU, ne⟩
    refine ⟨U, hU, fun z => ne ?_⟩
    rw [(bridge hU α β u v).1] at z
    exact LocalRecovery.injective_of_ne (amp_ne ha hb) (z.trans (Gauss.mul_zero _).symm)

/-- Il sistema torna esattamente allo stato puro iniziale se e solo se gli
stati ridotti dei due rami sul resto coincidono. -/
theorem restore_iff {α β : Gauss} (ha : α ≠ 0) (hb : β ≠ 0) (u v : Fin m → Col n)
    (hu : signal u u = 1) (hv : signal v v = 1) :
    (∃ U, Unitary U ∧ ∀ s t, system (recover U (joint α β u v)) s t =
      amp α β s * (amp α β t).conj) ↔ reduced v = reduced u := by
  rw [← gain_one_iff v u hv hu]
  constructor
  · rintro ⟨U, hU, h⟩
    refine ⟨U, hU, LocalRecovery.injective_of_ne (amp_ne ha hb) ?_⟩
    exact ((bridge hU α β u v).1.symm.trans (h true false)).trans (Gauss.mul_one _).symm
  · rintro ⟨U, hU, h⟩
    refine ⟨U, hU, ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := bridge hU α β u v
    rw [h, Gauss.mul_one] at h1
    rw [h1] at h2
    rw [hu, Gauss.mul_one] at h3
    rw [hv, Gauss.mul_one] at h4
    intro s t
    cases s <;> cases t
    · exact h3
    · rw [h2]; simp only [amp]; ext <;> simp [Gauss.conj] <;> grind
    · exact h1
    · exact h4

private theorem conj_total {α : Type} (s : List α) (f : α → Gauss) :
    (total s f).conj = total s fun i => (f i).conj := by
  induction s with
  | nil => exact (show Gauss.conj 0 = (0 : Gauss) by decide +kernel)
  | cons i s ih =>
    change (f i + total s f).conj = (f i).conj + total s _
    rw [← ih]
    ext <;> simp [Gauss.conj] <;> grind

private theorem total_prod {α β : Type} (s : List α) (t : List β) (f : α → Gauss) (g : β → Gauss) :
    total s f * total t g = total s fun i => total t fun j => f i * g j := by
  rw [Gauss.mul_comm, ← total_mul]
  apply total_congr
  intro i _
  rw [total_mul, Gauss.mul_comm]

private theorem swap4 {α β : Type} (s : List α) (t : List β) (f : α → α → β → β → Gauss) :
    (total s fun i => total s fun j => total t fun b => total t fun c => f i j b c) =
      total t fun b => total t fun c => total s fun i => total s fun j => f i j b c := by
  have e : ∀ i ∈ s, (total s fun j => total t fun b => total t fun c => f i j b c) =
      total t fun b => total t fun c => total s fun j => f i j b c := by
    intro i _
    rw [total_comm]
    exact total_congr _ _ _ fun b _ => total_comm _ _ _
  rw [total_congr _ _ _ e, total_comm]
  exact total_congr _ _ _ fun b _ => total_comm _ _ _

/-- Il peso della matrice incrociata è `Tr(ρᵤ ρᵥ)` sul resto inaccessibile. -/
theorem trace_overlap (u v : Fin m → Col n) :
    (total (List.finRange n) fun i => total (List.finRange n) fun j =>
      cross (branches u v) i j * (cross (branches u v) i j).conj) =
    total (List.finRange m) fun b => total (List.finRange m) fun c =>
      reduced u c b * reduced v b c := by
  have e (i j : Fin n) : cross (branches u v) i j * (cross (branches u v) i j).conj =
      total (List.finRange m) fun b => total (List.finRange m) fun c =>
        ((u b i).conj * u c i) * ((v c j).conj * v b j) := by
    have k : cross (branches u v) i j =
        total (List.finRange m) fun b => (u b i).conj * v b j := by
      rw [← form_basis]
      apply total_congr
      intro b _
      rw [inner_basis, basis_inner]
    rw [k, conj_total, total_prod]
    apply total_congr; intro b _
    apply total_congr; intro c _
    ext <;> simp [Gauss.conj] <;> grind
  simp only [e]
  rw [swap4]
  apply total_congr; intro b _
  apply total_congr; intro c _
  unfold reduced
  rw [inner_eq, inner_eq, total_prod]

end Universe.Coherence
