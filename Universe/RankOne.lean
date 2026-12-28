/-
Il criterio del massimo per matrici incrociate di rango uno, in ogni dimensione.

Per `G i j = conj (x i) · y j`, cioè un solo termine `⟨x, y, 1⟩`, ogni porta ha
`|tr(WG)|² ≤ t` con `t = |x|² |y|²` (`upper`). Una porta massima su ℚ(i) vale
esattamente `t` (`value_eq`), quindi un massimo esiste se e solo se `t` è somma di
due quadrati razionali (`maximum_iff`): nessuna ipotesi su una radice `R`,
nessun numero reale. Con almeno due parole ogni razionale sotto `t` è superato
da una porta su ℚ(i) (`beat`), quindi `t` è l'estremo superiore (`cut`). Il
certificato di un solo termine costa esattamente `t` (`certificate`), quindi
`t` è anche il costo minimo dei certificati (`certificate_cut`, `no_gap`).
-/
import Universe.VisibilityMaximum
import Universe.AccessCeiling
import Universe.RationalCut
import Universe.FourSquares

namespace Universe.RankOne

open Universe.Ring Universe.RationalRecovery Universe.VisibilityBounds
open Universe.Recoverability Universe.VisibilityMaximum
open Universe.LocalRecovery (normSq normSq_nonneg normSq_eq_zero)

variable {n : Nat}

/-- La matrice incrociata del solo termine `⟨x, y, 1⟩`. -/
def outer (x y : Col n) : Matrix n := fun i j => (x i).conj * y j

/-- `t = |x|² |y|²`. -/
def value (x y : Col n) : Rat := (inner x x).re * (inner y y).re

private theorem self_im (w : Col n) : (inner w w).im = 0 := by
  have h := congrArg Gauss.im (symm w w)
  simp only [Gauss.conj] at h
  grind

private theorem inner_smul (u b : Col n) (a : Gauss) :
    inner u (fun i => a * b i) = a * inner u b := by
  rw [inner_eq, inner_eq, ← total_mul]
  apply total_congr
  intro i _
  ext <;> simp <;> grind

theorem trace_outer (x b : Col n) : trace (outer x b) = inner x b := rfl

/-- `u* M v = ⟨u, b⟩ ⟨x, v⟩` per `M = outer x b`. -/
theorem sesq_outer (x b u v : Col n) :
    sesq (outer x b) u v = inner u b * inner x v := by
  unfold sesq
  rw [inner_eq x v, ← total_mul]
  apply total_congr
  intro j _
  change inner u (fun i => (x j).conj * b i) * v j = inner u b * ((x j).conj * v j)
  rw [inner_smul]
  ext <;> simp <;> grind

/-- Una porta agisce solo sul secondo vettore. -/
theorem act_outer (x y : Col n) {W : Matrix n} (hW : Unitary (act W)) :
    act W ∘ outer x y = outer x (act W y) := by
  funext j
  have e : (fun i => (x j).conj * y i) = diff y y (1 - (x j).conj) := by
    funext i
    simp only [diff]
    ext <;> simp <;> grind
  change act W (fun i => (x j).conj * y i) = fun i => (x j).conj * act W y i
  rw [e, linear hW]
  funext i
  simp only [diff]
  ext <;> simp <;> grind

theorem pair_outer (x y : Col n) {W : Matrix n} (hW : Unitary (act W)) :
    pair W (outer x y) = inner x (act W y) := by
  rw [pair_trace, act_outer x y hW, trace_outer]

/-- **Limite superiore.** Ogni porta ha guadagno al più `|x|² |y|²`. -/
theorem upper (x y : Col n) (W : Matrix n) (hW : Unitary (act W)) :
    normSq (pair W (outer x y)) ≤ value x y := by
  have b := bound W hW [⟨x, y, 1, by decide⟩]
  rw [← factor_signal] at b
  have e : cross [(⟨x, y, 1, by decide⟩ : Term n)] = outer x y := by
    funext i j
    change (⟨1, 0⟩ : Gauss) * ((x i).conj * y j) + 0 = (x i).conj * y j
    ext <;> simp <;> grind
  rw [e] at b
  simp only [cost] at b
  unfold value
  grind

/-- **Valore.** Una porta massima su ℚ(i) vale esattamente `|x|² |y|²`. -/
theorem value_eq (x y : Col n) {W : Matrix n} (h : Maximum W (outer x y)) :
    normSq (pair W (outer x y)) = value x y := by
  have hW := h.1
  have al := (aligned_iff _).mp ((maximum_optimal hW).mp h)
  rw [act_outer x y hW] at al
  rw [pair_outer x y hW]
  have nb : inner (act W y) (act W y) = inner y y := hW.1 y y
  unfold value
  rw [← nb]
  generalize act W y = b at al
  have herm := hermitian (m := outer x b) (c := (trace (outer x b)).conj)
    (fun w => (al w).1) x b
  rw [sesq_outer, sesq_outer, trace_outer] at herm
  have ib := self_im b
  have ix := self_im x
  by_cases c0 : inner x b = 0
  · have z (w : Col n) : sesq (outer x b) w w = 0 := by
      have q := (al w).2
      rw [trace_outer, c0] at q
      have e : ((0 : Gauss).conj * sesq (outer x b) w w).re = 0 := by
        simp [Gauss.conj]; grind
      rw [e, Rat.zero_mul] at q
      exact normSq_eq_zero (Rat.le_antisymm q (normSq_nonneg _))
    have mz (j i : Fin n) : outer x b j i = 0 := eq_zero_of_quadratic z j i
    have s0 : sesq (outer x b) b x = 0 := by
      apply total_zero
      intro j _
      have : inner b (outer x b j) = 0 := by
        rw [inner_eq]
        exact total_zero _ _ fun i _ => by rw [mz]; exact Gauss.mul_zero _
      rw [this, Gauss.zero_mul]
    rw [sesq_outer] at s0
    have r := congrArg Gauss.re s0
    rw [c0]
    simp [normSq] at r ⊢
    grind
  · have hr := congrArg Gauss.re herm
    have hi := congrArg Gauss.im herm
    generalize inner x b = c at hr hi c0 ⊢
    generalize inner b b = bb, inner x x = xx at hr hi ib ix ⊢
    simp [Gauss.conj] at hr hi
    have e1 : c.re * (xx.re * bb.re - normSq c) = 0 := by unfold normSq; grind
    have e2 : c.im * (xx.re * bb.re - normSq c) = 0 := by unfold normSq; grind
    apply Classical.byContradiction
    intro ne
    have d : xx.re * bb.re - normSq c ≠ 0 := by grind
    have r0 := (Rat.mul_eq_zero.mp e1).resolve_right d
    have i0 := (Rat.mul_eq_zero.mp e2).resolve_right d
    exact c0 (Gauss.ext r0 i0)

private theorem reduced_outer (x b : Col n) (a : Gauss) (i j : Fin n) :
    inner (fun k => a * ((x j).conj * b k)) (fun k => a * ((x i).conj * b k)) =
      ((⟨normSq a, 0⟩ : Gauss) * (x j * (x i).conj)) * inner b b := by
  rw [inner_eq, inner_eq, ← total_mul]
  apply total_congr
  intro k _
  ext <;> simp [normSq, Gauss.conj] <;> grind

private theorem unitary_id : Unitary (fun v : Col n => v) :=
  ⟨fun _ _ => rfl, fun v => ⟨v, rfl⟩⟩

/-- **Criterio.** In ogni dimensione una matrice di rango uno ha una porta
massima su ℚ(i) se e solo se `|x|² |y|²` è somma di due quadrati razionali. -/
theorem maximum_iff (x y : Col n) :
    (∃ W, Maximum W (outer x y)) ↔ ∃ a b : Rat, a * a + b * b = value x y := by
  constructor
  · rintro ⟨W, h⟩
    exact ⟨_, _, value_eq x y h⟩
  · rintro ⟨a, b, h⟩
    by_cases t0 : value x y = 0
    · obtain ⟨W, hW⟩ := matrix_of_unitary (unitary_id (n := n))
      have uW : Unitary (act W) := by rw [hW]; exact unitary_id
      refine ⟨W, uW, fun V hV => ?_⟩
      have := upper x y V hV
      have := normSq_nonneg (pair W (outer x y))
      grind
    · let s := (inner x x).re
      have hs : s ≠ 0 := fun e => t0 (by unfold value; rw [show (inner x x).re = 0 from e,
        Rat.zero_mul])
      have sp : 0 < s := by have := inner_nonneg x; grind
      have si := Rat.inv_mul_cancel _ hs
      have ix := self_im x
      have iy := self_im y
      let r : Columns n := scale ⟨s⁻¹, 0⟩ (outer x x)
      have hr : Positive r := by
        intro w
        rw [sesq_scale, sesq_outer, symm w x]
        have p := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr sp)) (normSq_nonneg (inner x w))
        generalize inner x w = q at p ⊢
        refine ⟨?_, ?_⟩
        · simp [Gauss.conj]; grind
        · simp [normSq, Gauss.conj] at p ⊢; grind
      have tr : trace r = 1 := by
        rw [trace_scale, trace_outer]
        change (⟨s⁻¹, 0⟩ : Gauss) * inner x x = 1
        have xx : inner x x = ⟨s, 0⟩ := Gauss.ext rfl ix
        rw [xx]
        ext <;> simp <;> grind
      have gram : ∀ i j, reduced (outer x y) i j =
          (⟨value x y, 0⟩ : Gauss) * reduced r i j := by
        intro i j
        have e1 := reduced_outer x y 1 i j
        have e2 := reduced_outer x x ⟨s⁻¹, 0⟩ i j
        have o1 : reduced (outer x y) i j =
            inner (fun k => (1 : Gauss) * ((x j).conj * y k))
              (fun k => (1 : Gauss) * ((x i).conj * y k)) := by
          unfold reduced outer
          simp only [Gauss.one_mul]
        rw [o1, e1]
        change _ = (⟨value x y, 0⟩ : Gauss) *
          inner (fun k => (⟨s⁻¹, 0⟩ : Gauss) * ((x j).conj * x k))
            (fun k => (⟨s⁻¹, 0⟩ : Gauss) * ((x i).conj * x k))
        rw [e2]
        unfold value
        change _ = (⟨s * (inner y y).re, 0⟩ : Gauss) * _
        have xx : inner x x = ⟨s, 0⟩ := Gauss.ext rfl ix
        rw [xx]
        generalize inner y y = yy, x j * (x i).conj = z at iy ⊢
        have k : s * (s⁻¹ * s⁻¹ * s) = 1 := by
          calc s * (s⁻¹ * s⁻¹ * s) = (s⁻¹ * s) * (s⁻¹ * s) := by grind
            _ = 1 := by rw [si]; decide +kernel
        ext <;> simp [normSq] <;> grind
      obtain ⟨W, hW, _⟩ := (criterion (outer x y) r (value x y) t0 hr tr gram).mpr ⟨a, b, h⟩
      exact ⟨W, hW⟩

/-- Se `|x|² |y|²` non è somma di due quadrati, ogni porta è migliorata da un'altra. -/
theorem no_maximum (x y : Col n) (h : ¬ ∃ a b : Rat, a * a + b * b = value x y) :
    ∀ W, Unitary (act W) → ∃ U, Unitary (act U) ∧
      normSq (pair W (outer x y)) < normSq (pair U (outer x y)) := by
  intro W hW
  apply Classical.byContradiction
  intro hn
  apply h
  apply (maximum_iff x y).mp
  refine ⟨W, hW, fun U hU => ?_⟩
  by_cases le : normSq (pair U (outer x y)) ≤ normSq (pair W (outer x y))
  · exact le
  · exact False.elim (hn ⟨U, hU, by grind⟩)

/-! Il controesempio 3×3 di rango uno con `t = 3/4`. -/

/-- Il vettore `(1, 0, 0)`. -/
def first : Col 3 := fun i => if i.val = 0 then 1 else 0

/-- Il vettore `(1/2, 1/2, 1/2)`. -/
def halves : Col 3 := fun _ => ⟨1 / 2, 0⟩

theorem three_quarters_value : value first halves = 3 / 4 := by decide +kernel

/-- **Ostacolo in dimensione tre.** La matrice 3×3 di rango uno con una riga
`(1/2, 1/2, 1/2)` ha ogni guadagno al più `3/4`, e nessuna porta su ℚ(i) è
massima: ogni porta è migliorata da un'altra. -/
theorem three_quarters :
    (∀ W, Unitary (act W) → normSq (pair W (outer first halves)) ≤ 3 / 4) ∧
    (¬ ∃ W, Maximum W (outer first halves)) ∧
    ∀ W, Unitary (act W) → ∃ U, Unitary (act U) ∧
      normSq (pair W (outer first halves)) < normSq (pair U (outer first halves)) := by
  have none : ¬ ∃ a b : Rat, a * a + b * b = value first halves := by
    rintro ⟨a, b, h⟩
    rw [three_quarters_value] at h
    exact Universe.AccessCeiling.no_three_quarters a b h
  refine ⟨fun W hW => ?_, fun h => none ((maximum_iff _ _).mp h), no_maximum _ _ none⟩
  have := upper first halves W hW
  rw [three_quarters_value] at this
  exact this

/-! Densità: con almeno due parole `|x|² |y|²` è l'estremo superiore. -/

/-- Un vettore di due coordinate messo nelle prime due di `n`. -/
def pad (hn : 2 ≤ n) (u : Col 2) : Col n := fun i =>
  if i = ⟨0, by omega⟩ then u 0 else if i = ⟨1, by omega⟩ then u 1 else 0

private theorem ip (u v : Col 2) :
    inner u v = (u 0).conj * v 0 + ((u 1).conj * v 1 + 0) := rfl

private theorem inner_pad (hn : 2 ≤ n) (u v : Col 2) :
    inner (pad hn u) (pad hn v) = inner u v := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have ne : i1 ≠ i0 := by
    intro e
    have := congrArg Fin.val e
    simp [i0, i1] at this
  have e : (fun i => ((pad hn u) i).conj * (pad hn v) i) = fun i =>
      (if i = i0 then (fun _ => (u 0).conj * v 0) i else 0) +
        (if i = i1 then (fun _ => (u 1).conj * v 1) i else 0) := by
    funext i
    change (if i = i0 then u 0 else if i = i1 then u 1 else 0).conj *
      (if i = i0 then v 0 else if i = i1 then v 1 else 0) = _
    have ne' : ¬ i0 = i1 := fun h => ne h.symm
    by_cases h0 : i = i0
    · rw [h0]
      simp only [ne', eq_self, ite_true, ite_false]
      ext <;> simp <;> grind
    · by_cases h1 : i = i1
      · rw [h1]
        simp only [ne, eq_self, ite_true, ite_false]
        ext <;> simp <;> grind
      · simp only [h0, h1, ite_false]
        ext <;> simp [Gauss.conj] <;> grind
  rw [inner_eq, e, total_add, total_indicator _ (List.nodup_finRange n),
    total_indicator _ (List.nodup_finRange n), ip]
  simp only [List.mem_finRange, ite_true]
  ext <;> simp <;> grind

/-- Ogni vettore su ℚ(i) ha la norma di un vettore di due coordinate: sono i
quattro quadrati di `Universe.FourSquares.rational_iff`. -/
private theorem two_coordinates (x : Col n) :
    ∃ u : Col 2, inner u u = inner x x := by
  obtain ⟨a, b, c, d, h⟩ := (Universe.FourSquares.rational_iff _).mpr (inner_nonneg x)
  refine ⟨fun i => if i = 0 then ⟨a, b⟩ else ⟨c, d⟩, ?_⟩
  have ix := self_im x
  rw [ip]
  ext
  · simp [Gauss.conj]; grind
  · simp [Gauss.conj]; grind

private theorem move (hn : 2 ≤ n) (x : Col n) (u : Col 2) (h : inner u u = inner x x) :
    ∃ P : Col n → Col n, Unitary P ∧ P (pad hn u) = x := by
  obtain ⟨P, hP, hit⟩ := (full_iff (fun _ : Fin 1 => pad hn u) (fun _ => x)).mpr (by
    funext i j
    change inner (pad hn u) (pad hn u) = inner x x
    rw [inner_pad, h])
  exact ⟨P, hP, hit 0⟩

/-- **Densità.** Con almeno due parole, ogni razionale sotto `|x|² |y|²` è
superato da una porta unitaria su ℚ(i). -/
theorem beat (hn : 2 ≤ n) (x y : Col n) (q : Rat) (h : q < value x y) :
    ∃ W, Unitary (act W) ∧ q < normSq (pair W (outer x y)) := by
  obtain ⟨u, hu⟩ := two_coordinates x
  obtain ⟨v, hv⟩ := two_coordinates y
  have fro : Universe.VisibilityOptimum.frobenius (outer u v) = value x y := by
    unfold value
    rw [← hu, ← hv, ip, ip]
    unfold Universe.VisibilityOptimum.frobenius outer
    generalize u 0 = a, u 1 = b, v 0 = c, v 1 = d
    simp [normSq, Gauss.conj]
    grind
  obtain ⟨W₂, hW₂, lt⟩ := Universe.RationalCut.beat (outer u v) q (Or.inl (by rw [fro]; exact h))
  unfold Universe.VisibilityOptimum.visibilitySq at lt
  rw [pair_outer u v hW₂] at lt
  have nz : inner (act W₂ v) (act W₂ v) = inner y y := (hW₂.1 v v).trans hv
  generalize act W₂ v = z at lt nz
  obtain ⟨P, hP, eP⟩ := move hn x u hu
  obtain ⟨R, hR, eR⟩ := (full_iff (fun _ : Fin 1 => y) (fun _ => pad hn z)).mpr (by
    funext i j
    change inner y y = inner (pad hn z) (pad hn z)
    rw [inner_pad, nz])
  obtain ⟨W, hW⟩ := matrix_of_unitary (unitary_comp hP hR)
  have uW : Unitary (act W) := by rw [hW]; exact unitary_comp hP hR
  refine ⟨W, uW, ?_⟩
  have e : inner x (act W y) = inner u z := by
    rw [hW]
    change inner x (P (R y)) = _
    rw [eR 0]
    calc inner x (P (pad hn z)) = inner (P (pad hn u)) (P (pad hn z)) := by rw [eP]
      _ = inner u z := by rw [hP.1, inner_pad]
  rw [pair_outer x y uW, e]
  exact lt

/-- **Taglio.** Con almeno due parole un razionale è superato da una porta su
ℚ(i) se e solo se sta sotto `|x|² |y|²`: è l'estremo superiore, senza radici. -/
theorem cut (hn : 2 ≤ n) (x y : Col n) (q : Rat) :
    q < value x y ↔ ∃ W, Unitary (act W) ∧ q < normSq (pair W (outer x y)) := by
  refine ⟨beat hn x y q, ?_⟩
  rintro ⟨W, hW, lt⟩
  have := upper x y W hW
  grind

/-- **Estremo superiore e raggiungimento, separati.** Con almeno due parole
`t = |x|² |y|²` è l'estremo superiore dei guadagni su ℚ(i); è raggiunto se e
solo se è somma di due quadrati razionali. -/
theorem supremum_attained_iff (hn : 2 ≤ n) (x y : Col n) :
    (∀ W, Unitary (act W) → normSq (pair W (outer x y)) ≤ value x y) ∧
    (∀ q, q < value x y → ∃ W, Unitary (act W) ∧ q < normSq (pair W (outer x y))) ∧
    ((∃ W, Unitary (act W) ∧ normSq (pair W (outer x y)) = value x y) ↔
      ∃ a b : Rat, a * a + b * b = value x y) := by
  refine ⟨upper x y, beat hn x y, ?_, ?_⟩
  · rintro ⟨W, _, e⟩
    exact ⟨_, _, e⟩
  · intro h
    obtain ⟨W, hW⟩ := (maximum_iff x y).mpr h
    exact ⟨W, hW.1, value_eq x y hW⟩

/-! Il taglio dei certificati: il certificato di un solo termine costa `t`. -/

/-- **Certificato.** La fattorizzazione di un solo termine `⟨x, y, 1⟩` dà
`outer x y` e costa esattamente `|x|² |y|²`. -/
theorem certificate (x y : Col n) :
    ∃ ts : List (Term n), cross ts = outer x y ∧
      cost Term.x ts * cost Term.y ts = value x y := by
  refine ⟨[⟨x, y, 1, by decide⟩], ?_, ?_⟩
  · funext i j
    change (⟨1, 0⟩ : Gauss) * ((x i).conj * y j) + 0 = (x i).conj * y j
    ext <;> simp <;> grind
  · simp only [cost]
    unfold value
    grind

/-- **Completezza dei certificati.** Con almeno due parole una fattorizzazione
razionale di `outer x y` costa al più `q` se e solo se `|x|² |y|² ≤ q`: il
costo minimo è raggiunto e coincide con l'estremo superiore dei guadagni. -/
theorem certificate_cut (hn : 2 ≤ n) (x y : Col n) (q : Rat) :
    value x y ≤ q ↔ ∃ ts : List (Term n), cross ts = outer x y ∧
      cost Term.x ts * cost Term.y ts ≤ q := by
  constructor
  · intro h
    obtain ⟨ts, e, c⟩ := certificate x y
    exact ⟨ts, e, by rw [c]; exact h⟩
  · rintro ⟨ts, e, c⟩
    apply Classical.byContradiction
    intro hlt
    obtain ⟨W, hW, lt⟩ := beat hn x y q (by grind)
    have b := bound W hW ts
    rw [← factor_signal, e] at b
    grind

/-- **Nessun intervallo.** Con almeno due parole, per `q₁ < q₂` una porta su
ℚ(i) supera `q₁` oppure una fattorizzazione razionale costa meno di `q₂`. -/
theorem no_gap (hn : 2 ≤ n) (x y : Col n) (q₁ q₂ : Rat) (lt : q₁ < q₂) :
    (∃ W, Unitary (act W) ∧ q₁ < normSq (pair W (outer x y))) ∨
      ∃ ts : List (Term n), cross ts = outer x y ∧
        cost Term.x ts * cost Term.y ts < q₂ := by
  by_cases h : q₁ < value x y
  · exact Or.inl (beat hn x y q₁ h)
  · obtain ⟨ts, e, c⟩ := certificate x y
    exact Or.inr ⟨ts, e, by rw [c]; grind⟩

/-! Al più una parola: l'identità raggiunge `t`, e il taglio vale lo stesso. -/

/-- Con al più una parola l'identità ha guadagno esattamente `|x|² |y|²`. -/
theorem attained_small (hn : n ≤ 1) (x y : Col n) :
    ∃ W, Unitary (act W) ∧ normSq (pair W (outer x y)) = value x y := by
  obtain ⟨W, hW⟩ := matrix_of_unitary (unitary_id (n := n))
  have uW : Unitary (act W) := by rw [hW]; exact unitary_id
  refine ⟨W, uW, ?_⟩
  rw [pair_outer x y uW, hW]
  unfold value
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl | rfl
  · have e (u v : Col 0) : inner u v = 0 := rfl
    rw [e, e, e]
    decide +kernel
  · have e (u v : Col 1) : inner u v = (u 0).conj * v 0 + 0 := rfl
    rw [e, e, e]
    simp [normSq, Gauss.conj]
    grind

/-- Il taglio dei guadagni con al più una parola. -/
theorem cut_small (hn : n ≤ 1) (x y : Col n) (q : Rat) :
    q < value x y ↔ ∃ W, Unitary (act W) ∧ q < normSq (pair W (outer x y)) := by
  constructor
  · intro h
    obtain ⟨W, hW, e⟩ := attained_small hn x y
    exact ⟨W, hW, by rw [e]; exact h⟩
  · rintro ⟨W, hW, lt⟩
    have := upper x y W hW
    grind

end Universe.RankOne
