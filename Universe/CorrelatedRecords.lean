/-
Rumore correlato su `n` registri.

`Universe.KrausChannels` tratta due registri. Qui il flip congiunto e lo
smorzamento congiunto agiscono su `n` registri, e gli enunciati valgono
per ogni `n`.

Canali. `joint_kraus_complete`, `joint_kraus`: il flip congiunto
`(1 − p) ρ + p X⊗…⊗X ρ X⊗…⊗X` è una lista di Kraus completa su ogni numero
di registri. `joint_damp_complete`: lo stesso per lo smorzamento
congiunto, con operatori `diag(1, …, 1, s)` e `|0…0⟩⟨1…1|`.

Leggi. `flip_copies`, `damp_copies`: dopo il rumore congiunto le copie si
leggono solo sulle due parole costanti. I registri non sono mai in
disaccordo (`flip_agreement`, `damp_agreement`); con rumore indipendente
la parola con un solo registro diverso ha probabilità `p (1 − p)ⁿ`,
`(1 − s²) s²ⁿ` (`flip_disagreement`, `damp_disagreement`).

Tetti. `flip_ceiling`: `V² ≤ 4p(1 − p)` per ogni numero di registri, lo
stesso tetto di un registro solo. `flip_attained`: il tetto è raggiunto da
un guadagno compatibile ogni volta che `p(1 − p)` è un quadrato razionale.
`flip_sharp`: per `0 < p < 1`, `p ≠ 1/2` e almeno due registri sta sopra
il tetto prodotto `(4p(1 − p))ⁿ` di
`Universe.NoiseRecords.flipped_ceiling`. Lo stesso per lo smorzamento:
`damp_ceiling`, `damp_attained`, `damp_sharp`, contro
`Universe.NoiseRecords.damped_ceiling`. Il tetto prodotto è falso senza
indipendenza, per ogni numero di registri da due in su.

Recupero. `flip_recovery`: la porta `X ⊗ … ⊗ X` recupera 1 dopo il flip
congiunto, per ogni numero di registri.
-/
import Universe.KrausChannels

namespace Universe.CorrelatedRecords

open Universe.Ring Universe.JointReaders
open Universe.Recoverability (total total_congr total_zero total_add total_mul)
open Universe.LocalRecovery (normSq normSq_nonneg normSq_eq_zero parallelogram)
open Universe.NoiseChannels (real bitFlip copy ket flipLaw flipCoin)
open Universe.NoiseRecords (Reg diag copies sites power tensor unit damp dampLaw dampCoin)
open Universe.FiniteIdentifiability (run)
open Universe.DecoderRobustness (mix)
open Universe.ReaderIndependence (words)
open Universe.KrausChannels

variable {ι : Type}

/-- Identità dell'anello di Gauss, ridotta alle due componenti razionali. -/
local macro "gring" : tactic => `(tactic| (ext <;> simp [Gauss.conj] <;> grind))

private theorem on_true {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

private theorem on_false {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-! Le parole di `n` registri. -/

/-- Le parole di `n` registri. -/
abbrev reg (n : Nat) : List (List Bool) := words [false, true] n

theorem reg_succ (n : Nat) :
    reg (n + 1) = (reg n).map (false :: ·) ++ (reg n).map (true :: ·) := by
  change (reg n).map (false :: ·) ++ ((reg n).map (true :: ·) ++ []) = _
  rw [List.append_nil]

theorem mem_reg (n : Nat) (w : List Bool) : w ∈ reg n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [reg, words]
  | succ n ih =>
    rw [reg_succ]
    cases w with
    | nil => simp
    | cons a v => cases a <;> simp [ih]

theorem reg_nodup (n : Nat) : (reg n).Nodup := by
  induction n with
  | zero => simp [reg, words]
  | succ n ih =>
    rw [reg_succ, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.mpr (ih.imp fun h e => h (List.cons.inj e).2)
    · exact List.pairwise_map.mpr (ih.imp fun h e => h (List.cons.inj e).2)
    · intro a ha b hb
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
      simp

theorem replicate_mem (n : Nat) (b : Bool) : List.replicate n b ∈ reg n :=
  (mem_reg n _).mpr List.length_replicate

theorem flip_mem (n : Nat) (w : List Bool) (h : w ∈ reg n) : w.map not ∈ reg n :=
  (mem_reg n _).mpr (by rw [List.length_map]; exact (mem_reg n w).mp h)

/-- Le due parole costanti sono diverse, con almeno un registro. -/
theorem ends_ne (n : Nat) (b : Bool) :
    List.replicate (n + 1) b ≠ List.replicate (n + 1) (!b) := by
  intro e
  rw [List.replicate_succ, List.replicate_succ] at e
  cases b <;> simp at e

private theorem total_append {α : Type} (s t : List α) (f : α → Gauss) :
    total (s ++ t) f = total s f + total t f := by
  induction s with
  | nil => exact (Gauss.zero_add _).symm
  | cons i s ih =>
    change f i + total (s ++ t) f = f i + total s f + total t f
    rw [ih, Gauss.add_assoc]

private theorem total_map {α β : Type} (s : List α) (g : α → β) (f : β → Gauss) :
    total (s.map g) f = total s fun i => f (g i) := by
  induction s with
  | nil => rfl
  | cons i s ih => exact congrArg (f (g i) + ·) ih

theorem total_split (n : Nat) (f : List Bool → Gauss) :
    total (reg (n + 1)) f =
      total (reg n) (fun w => f (false :: w)) + total (reg n) (fun w => f (true :: w)) := by
  rw [reg_succ, total_append, total_map, total_map]

/-- Una funzione nulla fuori dalla parola costante `b…b`. -/
theorem total_point (n : Nat) (b : Bool) (G : List Bool → Gauss)
    (h : ∀ w ∈ reg n, w ≠ List.replicate n b → G w = 0) :
    total (reg n) G = G (List.replicate n b) := by
  induction n generalizing G with
  | zero => exact Gauss.add_zero _
  | succ n ih =>
    have mem (a : Bool) (w : List Bool) (hw : w ∈ reg n) : a :: w ∈ reg (n + 1) :=
      (mem_reg _ _).mpr (by rw [List.length_cons, (mem_reg n w).mp hw])
    have z : total (reg n) (fun w => G ((!b) :: w)) = 0 :=
      total_zero _ _ fun w hw => h _ (mem _ w hw) (by cases b <;> simp [List.replicate_succ])
    have k := ih (fun w => G (b :: w)) fun w hw ne =>
      h _ (mem _ w hw) (by simpa [List.replicate_succ] using ne)
    rw [total_split]
    cases b
    · simp only [Bool.not_false] at z
      rw [z, k, Gauss.add_zero]
      rfl
    · simp only [Bool.not_true] at z
      rw [z, k, Gauss.zero_add]
      rfl

/-- Una funzione nulla fuori dalle due parole costanti. -/
theorem total_ends (n : Nat) (G : List Bool → Gauss)
    (h : ∀ w ∈ reg (n + 1), w ≠ List.replicate (n + 1) false →
      w ≠ List.replicate (n + 1) true → G w = 0) :
    total (reg (n + 1)) G =
      G (List.replicate (n + 1) false) + G (List.replicate (n + 1) true) := by
  have mem (a : Bool) (w : List Bool) (hw : w ∈ reg n) : a :: w ∈ reg (n + 1) :=
    (mem_reg _ _).mpr (by rw [List.length_cons, (mem_reg n w).mp hw])
  rw [total_split,
    total_point n false (fun w => G (false :: w)) fun w hw ne =>
      h _ (mem _ w hw) (by simpa [List.replicate_succ] using ne) (by simp [List.replicate_succ]),
    total_point n true (fun w => G (true :: w)) fun w hw ne =>
      h _ (mem _ w hw) (by simp [List.replicate_succ]) (by simpa [List.replicate_succ] using ne)]
  rfl

/-! Le copie. -/

/-- Lo stato di `n` copie del ramo `b` è `|b…b⟩⟨b…b|`. -/
theorem copies_outer (b : Bool) (n : Nat) : copies b n = outer (point n b) (point n b) := by
  unfold copies
  induction n with
  | zero =>
    funext r c
    cases r <;> cases c <;> simp [power, unit, outer, point, Gauss.conj] <;> gring
  | succ n ih =>
    funext r c
    cases r with
    | nil => simp [power, tensor, outer, point, List.replicate_succ]; gring
    | cons a rs =>
      cases c with
      | nil => simp [power, tensor, outer, point, List.replicate_succ, Gauss.conj]; gring
      | cons d cs =>
        change copy b a d * power (copy b) n rs cs = _
        rw [ih]
        cases a <;> cases d <;> cases b <;>
          simp [copy, NoiseChannels.outer, outer, ket, point, List.replicate_succ,
            Gauss.conj] <;> gring

private theorem point_sq (n : Nat) (b : Bool) (w : List Bool) :
    (point n b w * (point n b w).conj).re = if w = List.replicate n b then 1 else 0 := by
  unfold point
  split <;> simp [Gauss.conj] <;> grind

/-- La legge di `n` copie: tutta sulla parola costante. -/
theorem copies_diag (b : Bool) (n : Nat) (w : List Bool) :
    diag (copies b n) w = if w = List.replicate n b then 1 else 0 := by
  rw [copies_outer]
  exact point_sq n b w

private theorem double_not (r : List Bool) : (r.map not).map not = r := by
  induction r with
  | nil => rfl
  | cons a r ih => simp [ih]

private theorem flip_replicate (n : Nat) (b : Bool) (w : List Bool) :
    w.map not = List.replicate n b ↔ w = List.replicate n (!b) := by
  constructor
  · intro h
    have e := congrArg (List.map not) h
    rw [double_not, List.map_replicate] at e
    exact e
  · intro h
    rw [h, List.map_replicate, Bool.not_not]

/-- La parola speculare scambia i due rami. -/
theorem copies_flip (b : Bool) (n : Nat) (w : List Bool) :
    diag (copies b n) (w.map not) = diag (copies (!b) n) w := by
  rw [copies_diag, copies_diag]
  by_cases h : w = List.replicate n (!b)
  · rw [on_true h, on_true ((flip_replicate n b w).mpr h)]
  · rw [on_false h, on_false fun k => h ((flip_replicate n b w).mp k)]

/-! Flip congiunto su `n` registri. -/

/-- Seleziona un elemento: se le righe `r`, `c` di `K` sono le righe
`r'`, `c'` dell'identità, `K M K†` in `(r, c)` è `M` in `(r', c')`. -/
theorem conj_select [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (K M : Mat ι) (r c r' c' : ι)
    (hr : r' ∈ xs) (hc : c' ∈ xs) (kr : ∀ a, K r a = one r' a) (kc : ∀ b, K c b = one c' b) :
    conj xs K M r c = M r' c' := by
  unfold conj mul dag
  rw [total_congr xs _ (fun b => one c' b * M r' b) fun b hb => by
    rw [total_congr xs _ (fun a => one r' a * M a b) fun a _ => by rw [kr], total_one xs hn r' hr,
      kc]
    unfold one
    split <;> gring]
  exact total_one xs hn c' hc _

theorem flip_all_row (r a : List Bool) : flipAll r a = one (r.map not) a := by
  unfold flipAll one
  by_cases h : a = r.map not
  · rw [on_true h, on_true h.symm]
  · rw [on_false h, on_false fun k => h k.symm]

/-- Sul registro di `n` qubit il flip congiunto è il canale di Kraus
`Universe.KrausChannels.jointKraus`. -/
theorem joint_kraus (p : Rat) (n : Nat) (M : Reg) (r c : List Bool) (hr : r ∈ reg n)
    (hc : c ∈ reg n) : apply (reg n) (jointKraus p) M r c = jointFlip p M r c := by
  simp only [jointKraus, apply, jointFlip]
  rw [conj_select (reg n) (reg_nodup n) one M r c r c hr hc (fun _ => rfl) fun _ => rfl,
    conj_select (reg n) (reg_nodup n) flipAll M r c (r.map not) (c.map not) (flip_mem n r hr)
      (flip_mem n c hc) (flip_all_row r) (flip_all_row c)]
  gring

/-- `(K†K)(r, c)` per un operatore le cui colonne sono colonne
dell'identità permutate: `K k r = 1` esattamente quando `k = σ r`. -/
private theorem gram_select [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (K : Mat ι)
    (σ : ι → ι) (r c : ι) (hr : σ r ∈ xs) (kr : ∀ k, K k r = one (σ r) k) :
    mul xs (dag K) K r c = K (σ r) c := by
  unfold mul dag
  rw [total_congr xs _ (fun k => one (σ r) k * K k c) fun k _ => by
    rw [kr]
    unfold one
    split <;> gring]
  exact total_one xs hn (σ r) hr _

/-- Il flip congiunto conserva la traccia su ogni numero di registri. -/
theorem joint_kraus_complete (p : Rat) (n : Nat) : Complete (reg n) (jointKraus p) := by
  intro r hr c _
  simp only [jointKraus, gram]
  rw [gram_select (reg n) (reg_nodup n) one id r c hr fun k => by
      unfold one
      by_cases h : k = r
      · rw [on_true h, id, on_true h.symm]
      · rw [on_false h, id, on_false fun e => h e.symm],
    gram_select (reg n) (reg_nodup n) flipAll (fun w => w.map not) r c (flip_mem n r hr)
      fun k => by
      unfold flipAll one
      by_cases h : r = k.map not
      · rw [on_true h, on_true (by rw [h, double_not])]
      · rw [on_false h, on_false fun e => h (by rw [← e, double_not])]]
  have e : flipAll (r.map not) c = one r c := by
    unfold flipAll one
    rw [double_not]
    by_cases h : c = r
    · rw [on_true h, on_true h.symm]
    · rw [on_false h, on_false fun e => h e.symm]
  rw [e, id]
  unfold one
  split <;> simp only [real] <;> gring

/-- Leggi di `n + 1` copie dopo il flip congiunto: solo le due parole
costanti. -/
theorem flip_copies (p : Rat) (b : Bool) (n : Nat) (w : List Bool) :
    diag (jointFlip p (copies b (n + 1))) w =
      if w = List.replicate (n + 1) b then 1 - p
      else if w = List.replicate (n + 1) (!b) then p else 0 := by
  rw [correlated_reading, copies_flip, copies_diag, copies_diag]
  unfold mix
  by_cases h : w = List.replicate (n + 1) b <;> by_cases k : w = List.replicate (n + 1) (!b)
  · exact absurd (h.symm.trans k) (ends_ne n b)
  · rw [on_true h, on_false k, on_true h]; grind
  · rw [on_false h, on_true k, on_false h, on_true k]; grind
  · rw [on_false h, on_false k, on_false h, on_false k]; grind

/-- Dopo il flip congiunto i registri non sono mai in disaccordo: ogni
parola non costante ha probabilità zero, per ogni `p` e ogni numero di
registri. -/
theorem flip_agreement (p : Rat) (b : Bool) (n : Nat) (w : List Bool)
    (h0 : w ≠ List.replicate (n + 1) false) (h1 : w ≠ List.replicate (n + 1) true) :
    diag (jointFlip p (copies b (n + 1))) w = 0 := by
  rw [flip_copies]
  cases b
  · rw [on_false h0, Bool.not_false, on_false h1]
  · rw [on_false h1, Bool.not_true, on_false h0]

private theorem flip_law_same (p : Rat) (b : Bool) (n : Nat) :
    flipLaw p b n (List.replicate n b) = (1 - p) ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero]; rfl
  | succ n ih =>
    change flipCoin p b b * flipLaw p b n (List.replicate n b) = _
    rw [ih, Rat.pow_succ]
    simp [flipCoin]
    grind

/-- Con flip indipendenti la parola con il solo primo registro scambiato
ha probabilità `p (1 − p)ⁿ`. -/
theorem flip_disagreement (p : Rat) (b : Bool) (n : Nat) :
    diag (sites (bitFlip p) (n + 1) (copies b (n + 1))) ((!b) :: List.replicate n b) =
      p * (1 - p) ^ n := by
  rw [NoiseRecords.independent_flips]
  change flipCoin p b (!b) * flipLaw p b n (List.replicate n b) = _
  rw [flip_law_same]
  cases b <;> simp [flipCoin]

/-- `n + 1` registri con flip congiunto, non accessibili: `V² ≤ 4p(1 − p)`
per ogni guadagno compatibile, lo stesso tetto di un registro solo. Gli
altri registri non aggiungono informazione. -/
theorem flip_ceiling (p : Rat) (n : Nat) (G : List Bool → Gauss)
    (hg : ∀ w ∈ reg (n + 1), normSq (G w) ≤
      diag (jointFlip p (copies false (n + 1))) w * diag (jointFlip p (copies true (n + 1))) w) :
    normSq (total (reg (n + 1)) G) ≤ 4 * p * (1 - p) := by
  have z : ∀ w ∈ reg (n + 1), w ≠ List.replicate (n + 1) false →
      w ≠ List.replicate (n + 1) true → G w = 0 := by
    intro w hw h0 h1
    have k := hg w hw
    rw [flip_agreement p false n w h0 h1, Rat.zero_mul] at k
    exact normSq_eq_zero (by have := normSq_nonneg (G w); grind)
  have a := hg _ (replicate_mem (n + 1) false)
  have d := hg _ (replicate_mem (n + 1) true)
  rw [flip_copies, flip_copies] at a d
  have ne := ends_ne n false
  simp only [Bool.not_false] at ne
  simp only [Bool.not_false, Bool.not_true, ne, ne.symm, ↓reduceIte] at a d
  rw [total_ends n G z]
  have par := parallelogram (G (List.replicate (n + 1) false)) (G (List.replicate (n + 1) true))
  have pos := normSq_nonneg
    (G (List.replicate (n + 1) false) - G (List.replicate (n + 1) true))
  grind

/-- Il guadagno che vale `s` sulle due parole costanti. -/
def ends (n : Nat) (s : Rat) : List Bool → Gauss :=
  fun w => if w = List.replicate n false ∨ w = List.replicate n true then ⟨s, 0⟩ else 0

/-- Il tetto è raggiunto: se `s² = p(1 − p)`, il guadagno `ends` è
compatibile con le due leggi e vale esattamente `4p(1 − p)`, per ogni
numero di registri. -/
theorem flip_attained (p s : Rat) (hs : s * s = p * (1 - p)) (n : Nat) :
    (∀ w ∈ reg (n + 1), normSq (ends (n + 1) s w) ≤
      diag (jointFlip p (copies false (n + 1))) w *
        diag (jointFlip p (copies true (n + 1))) w) ∧
    normSq (total (reg (n + 1)) (ends (n + 1) s)) = 4 * p * (1 - p) := by
  have ne := ends_ne n false
  simp only [Bool.not_false] at ne
  have sq : normSq (⟨s, 0⟩ : Gauss) = s * s := by simp [normSq]; grind
  constructor
  · intro w _
    rw [flip_copies, flip_copies]
    simp only [Bool.not_false, Bool.not_true, ends]
    by_cases h0 : w = List.replicate (n + 1) false
    · have h1 : w ≠ List.replicate (n + 1) true := fun k => ne (h0.symm.trans k)
      rw [on_true (Or.inl h0), on_true h0, on_false h1, on_true h0, sq, hs]
      grind
    · by_cases h1 : w = List.replicate (n + 1) true
      · rw [on_true (Or.inr h1), on_false h0, on_true h1, on_true h1, sq, hs]
        grind
      · rw [on_false (by rintro (k | k) <;> contradiction), on_false h0, on_false h1, on_false h1,
          on_false h0]
        exact (show normSq 0 ≤ (0 : Rat) * 0 by decide +kernel)
  · rw [total_ends n _ fun w _ h0 h1 => by
      unfold ends
      rw [on_false (by rintro (k | k) <;> contradiction)]]
    unfold ends
    rw [on_true (Or.inl rfl), on_true (Or.inr rfl)]
    simp [normSq]
    grind

private theorem pow_small (x : Rat) (h0 : 0 < x) (h1 : x < 1) (n : Nat) :
    0 < x ^ (n + 1) ∧ x ^ (n + 1) < 1 := by
  induction n with
  | zero =>
    rw [Rat.pow_succ, Rat.pow_zero]
    grind
  | succ n ih =>
    rw [Rat.pow_succ]
    have a := Rat.mul_pos ih.1 h0
    have b := Rat.mul_pos (show 0 < 1 - x ^ (n + 1) by grind) h0
    grind

/-- Una potenza da due in su di un numero fra 0 e 1 sta sotto il numero. -/
theorem product_below (x : Rat) (h0 : 0 < x) (h1 : x < 1) (n : Nat) : x ^ (n + 2) < x := by
  rw [Rat.pow_succ]
  have k := pow_small x h0 h1 n
  have b := Rat.mul_pos (show 0 < 1 - x ^ (n + 1) by grind) h0
  grind

/-- Il tetto prodotto è falso con rumore correlato, per ogni numero di
registri da due in su. Per `0 < p < 1`, `p ≠ 1/2` e `s² = p(1 − p)`, il
guadagno compatibile `ends` vale `4p(1 − p)`, sopra il tetto
`(4p(1 − p))ⁿ⁺²` dei flip indipendenti
(`Universe.NoiseRecords.flipped_ceiling`). -/
theorem flip_sharp (p s : Rat) (h0 : 0 < p) (h1 : p < 1) (hp : 2 * p ≠ 1)
    (hs : s * s = p * (1 - p)) (n : Nat) :
    (∀ w ∈ reg (n + 2), normSq (ends (n + 2) s w) ≤
      diag (jointFlip p (copies false (n + 2))) w *
        diag (jointFlip p (copies true (n + 2))) w) ∧
    (4 * (p * (1 - p))) ^ (n + 2) < normSq (total (reg (n + 2)) (ends (n + 2) s)) := by
  obtain ⟨c, v⟩ := flip_attained p s hs (n + 1)
  refine ⟨c, ?_⟩
  rw [v]
  have pos := Rat.mul_pos h0 (show 0 < 1 - p by grind)
  have lt : 4 * (p * (1 - p)) < 1 := by
    by_cases k : 2 * p < 1
    · have := Rat.mul_pos (show 0 < 1 - 2 * p by grind) (show 0 < 1 - 2 * p by grind)
      grind
    · have := Rat.mul_pos (show 0 < 2 * p - 1 by grind) (show 0 < 2 * p - 1 by grind)
      grind
  have b := product_below (4 * (p * (1 - p))) (by grind) lt n
  grind

/-- A `p = 1/5`, per ogni `n`: su `n + 2` registri un guadagno compatibile
vale `16/25`, sopra il tetto prodotto `(16/25)ⁿ⁺²`. -/
theorem flip_sharp_point (n : Nat) :
    (∀ w ∈ reg (n + 2), normSq (ends (n + 2) (2/5) w) ≤
      diag (jointFlip (1/5) (copies false (n + 2))) w *
        diag (jointFlip (1/5) (copies true (n + 2))) w) ∧
    normSq (total (reg (n + 2)) (ends (n + 2) (2/5))) = 16/25 ∧
    (4 * ((1/5 : Rat) * (1 - 1/5))) ^ (n + 2) < 16/25 := by
  have a := flip_attained (1/5) (2/5) (by decide +kernel) (n + 1)
  have b := flip_sharp (1/5) (2/5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) n
  have e : (4 : Rat) * (1/5) * (1 - 1/5) = 16/25 := by decide +kernel
  refine ⟨a.1, a.2.trans e, ?_⟩
  have k := b.2
  rw [a.2, e] at k
  exact k

/-! Smorzamento congiunto su `n` registri. -/

/-- `diag(1, …, 1, s)`: nessun decadimento. -/
def keepAll (n : Nat) (s : Rat) : Mat (List Bool) :=
  fun r c => if r = c then (if r = List.replicate n true then real s else 1) else 0

/-- `|0…0⟩⟨1…1|`: tutti i registri decadono insieme. -/
def dropAll (n : Nat) : Mat (List Bool) :=
  fun r c => if r = List.replicate n false ∧ c = List.replicate n true then 1 else 0

/-- Smorzamento congiunto di `n` registri: `K ρ K† + (1 − s²) L ρ L†`. -/
def dampAll (n : Nat) (s : Rat) : Kraus (List Bool) :=
  [(1, keepAll n s), (1 - s * s, dropAll n)]

def dampedAll (n : Nat) (s : Rat) (M : Reg) : Reg := apply (reg n) (dampAll n s) M

/-- `(K†K)(r, c)` quando la colonna `r` di `K` è `x` volte la colonna `r'`
dell'identità. -/
private theorem gram_column [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (K : Mat ι)
    (r c r' : ι) (hr : r' ∈ xs) (x : Gauss) (kr : ∀ k, K k r = one r' k * x) :
    mul xs (dag K) K r c = x.conj * K r' c := by
  unfold mul dag
  rw [total_congr xs _ (fun k => one r' k * (x.conj * K k c)) fun k _ => by
    rw [kr]
    unfold one
    split <;> gring]
  exact total_one xs hn r' hr _

/-- Lo smorzamento congiunto conserva la traccia su ogni numero di
registri. -/
theorem joint_damp_complete (s : Rat) (n : Nat) : Complete (reg n) (dampAll n s) := by
  intro r hr c _
  simp only [dampAll, gram]
  rw [gram_column (reg n) (reg_nodup n) (keepAll n s) r c r hr
      (if r = List.replicate n true then real s else 1) fun k => by
      unfold keepAll one
      by_cases h : k = r
      · subst h
        simp
        split <;> gring
      · rw [on_false h, on_false fun e => h e.symm]
        gring,
    gram_column (reg n) (reg_nodup n) (dropAll n) r c (List.replicate n false)
      (replicate_mem n false) (if r = List.replicate n true then 1 else 0) fun k => by
      unfold dropAll one
      by_cases h : k = List.replicate n false <;> by_cases h' : r = List.replicate n true <;>
        simp [h, h', eq_comm] <;> gring]
  unfold keepAll dropAll one
  by_cases h1 : r = List.replicate n true <;> by_cases h2 : r = c <;>
    by_cases h3 : c = List.replicate n true <;> simp_all [real] <;> gring

/-- Un operatore applicato alla parola costante ne dà la colonna. -/
theorem act_point (n : Nat) (K : Mat (List Bool)) (b : Bool) (r : List Bool) :
    act (reg n) K (point n b) r = K r (List.replicate n b) := by
  unfold act
  rw [total_congr (reg n) _ (fun k => one (List.replicate n b) k * K r k) fun k _ => by
    unfold point one
    by_cases h : k = List.replicate n b
    · rw [on_true h, on_true h.symm]
      gring
    · rw [on_false h, on_false fun e => h e.symm]
      gring]
  exact total_one (reg n) (reg_nodup n) _ (replicate_mem n b) _

/-- Leggi di `n + 1` copie dopo lo smorzamento congiunto. -/
theorem damp_copies (s : Rat) (n : Nat) (w : List Bool) :
    diag (dampedAll (n + 1) s (copies false (n + 1))) w =
      (if w = List.replicate (n + 1) false then 1 else 0) ∧
    diag (dampedAll (n + 1) s (copies true (n + 1))) w =
      if w = List.replicate (n + 1) false then 1 - s * s
      else if w = List.replicate (n + 1) true then s * s else 0 := by
  have ne := ends_ne n false
  simp only [Bool.not_false] at ne
  constructor <;>
    simp only [diag, dampedAll, dampAll, apply, copies_outer, conj_outer, outer, act_point] <;>
    by_cases h0 : w = List.replicate (n + 1) false <;>
    by_cases h1 : w = List.replicate (n + 1) true <;>
    simp_all [keepAll, dropAll, real, Gauss.conj] <;> grind

/-- Anche lo smorzamento congiunto non lascia mai i registri in
disaccordo. -/
theorem damp_agreement (s : Rat) (b : Bool) (n : Nat) (w : List Bool)
    (h0 : w ≠ List.replicate (n + 1) false) (h1 : w ≠ List.replicate (n + 1) true) :
    diag (dampedAll (n + 1) s (copies b (n + 1))) w = 0 := by
  cases b
  · rw [(damp_copies s n w).1, on_false h0]
  · rw [(damp_copies s n w).2, on_false h0, on_false h1]

private theorem damp_law_same (s : Rat) (n : Nat) :
    dampLaw s true n (List.replicate n true) = (s * s) ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero]; rfl
  | succ n ih =>
    change dampCoin s true true * dampLaw s true n (List.replicate n true) = _
    rw [ih, Rat.pow_succ]
    simp [dampCoin]
    grind

/-- Con smorzamenti indipendenti, nel ramo 1, la parola con il solo primo
registro decaduto ha probabilità `(1 − s²) s²ⁿ`. -/
theorem damp_disagreement (s : Rat) (n : Nat) :
    diag (sites (damp s) (n + 1) (copies true (n + 1))) (false :: List.replicate n true) =
      (1 - s * s) * (s * s) ^ n := by
  rw [NoiseRecords.independent_damping]
  change dampCoin s true false * dampLaw s true n (List.replicate n true) = _
  rw [damp_law_same]
  simp [dampCoin]

/-- `n + 1` registri con smorzamento congiunto, non accessibili:
`V² ≤ 1 − s²` per ogni guadagno compatibile, per ogni numero di registri. -/
theorem damp_ceiling (s : Rat) (n : Nat) (G : List Bool → Gauss)
    (hg : ∀ w ∈ reg (n + 1), normSq (G w) ≤
      diag (dampedAll (n + 1) s (copies false (n + 1))) w *
        diag (dampedAll (n + 1) s (copies true (n + 1))) w) :
    normSq (total (reg (n + 1)) G) ≤ 1 - s * s := by
  have z : ∀ w ∈ reg (n + 1), w ≠ List.replicate (n + 1) false → G w = 0 := by
    intro w hw h0
    have k := hg w hw
    rw [(damp_copies s n w).1, on_false h0, Rat.zero_mul] at k
    exact normSq_eq_zero (by have := normSq_nonneg (G w); grind)
  have a := hg _ (replicate_mem (n + 1) false)
  rw [(damp_copies s n _).1, (damp_copies s n _).2, on_true rfl, on_true rfl, Rat.one_mul] at a
  rwa [total_point (n + 1) false G z]

/-- Il guadagno che vale `t` sulla parola di tutti zeri. -/
def origin (n : Nat) (t : Rat) : List Bool → Gauss :=
  fun w => if w = List.replicate n false then ⟨t, 0⟩ else 0

/-- Il tetto è raggiunto: se `t² = 1 − s²`, il guadagno `origin` è
compatibile e vale esattamente `1 − s²`. -/
theorem damp_attained (s t : Rat) (ht : t * t = 1 - s * s) (n : Nat) :
    (∀ w ∈ reg (n + 1), normSq (origin (n + 1) t w) ≤
      diag (dampedAll (n + 1) s (copies false (n + 1))) w *
        diag (dampedAll (n + 1) s (copies true (n + 1))) w) ∧
    normSq (total (reg (n + 1)) (origin (n + 1) t)) = 1 - s * s := by
  have sq : normSq (⟨t, 0⟩ : Gauss) = t * t := by simp [normSq]; grind
  constructor
  · intro w _
    rw [(damp_copies s n w).1, (damp_copies s n w).2]
    unfold origin
    by_cases h0 : w = List.replicate (n + 1) false
    · rw [on_true h0, on_true h0, on_true h0, sq, ht]
      grind
    · rw [on_false h0, on_false h0, Rat.zero_mul]
      exact (show normSq 0 ≤ (0 : Rat) by decide +kernel)
  · rw [total_point (n + 1) false _ fun w _ h0 => by
      unfold origin
      rw [on_false h0]]
    unfold origin
    rw [on_true rfl, sq, ht]

/-- Il tetto prodotto è falso anche per il rumore non unitale, per ogni
numero di registri da due in su. Per `0 < s² < 1` e `t² = 1 − s²`, il
guadagno compatibile `origin` vale `1 − s²`, sopra il tetto `(1 − s²)ⁿ⁺²`
degli smorzamenti indipendenti (`Universe.NoiseRecords.damped_ceiling`). -/
theorem damp_sharp (s t : Rat) (h0 : 0 < s * s) (h1 : s * s < 1) (ht : t * t = 1 - s * s)
    (n : Nat) :
    (∀ w ∈ reg (n + 2), normSq (origin (n + 2) t w) ≤
      diag (dampedAll (n + 2) s (copies false (n + 2))) w *
        diag (dampedAll (n + 2) s (copies true (n + 2))) w) ∧
    (1 - s * s) ^ (n + 2) < normSq (total (reg (n + 2)) (origin (n + 2) t)) := by
  obtain ⟨c, v⟩ := damp_attained s t ht (n + 1)
  refine ⟨c, ?_⟩
  rw [v]
  exact product_below (1 - s * s) (by grind) (by grind) n

/-- A `s = 3/5`, per ogni `n`: su `n + 2` registri un guadagno compatibile
vale `16/25`, sopra il tetto prodotto `(16/25)ⁿ⁺²`. -/
theorem damp_sharp_point (n : Nat) :
    (∀ w ∈ reg (n + 2), normSq (origin (n + 2) (4/5) w) ≤
      diag (dampedAll (n + 2) (3/5) (copies false (n + 2))) w *
        diag (dampedAll (n + 2) (3/5) (copies true (n + 2))) w) ∧
    normSq (total (reg (n + 2)) (origin (n + 2) (4/5))) = 16/25 ∧
    (1 - (3/5 : Rat) * (3/5)) ^ (n + 2) < 16/25 := by
  have a := damp_attained (3/5) (4/5) (by decide +kernel) (n + 1)
  have b := damp_sharp (3/5) (4/5) (by decide +kernel) (by decide +kernel) (by decide +kernel) n
  have e : 1 - (3/5 : Rat) * (3/5) = 16/25 := by decide +kernel
  refine ⟨a.1, a.2.trans e, ?_⟩
  have k := b.2
  rw [a.2] at k
  rw [e] at k ⊢
  exact k

/-! Il recupero non cambia. -/

private theorem power_flip (A : NoiseChannels.Op) (n : Nat) (r c : List Bool) :
    power A n (r.map not) (c.map not) = power (fun a b => A (!a) (!b)) n r c := by
  induction n generalizing r c with
  | zero => cases r <;> cases c <;> rfl
  | succ n ih =>
    cases r with
    | nil => rfl
    | cons a rs =>
      cases c with
      | nil => rfl
      | cons b cs =>
        change A (!a) (!b) * power A n (rs.map not) (cs.map not) = _
        rw [ih]
        rfl

private theorem one_pow (n : Nat) : (1 : Rat) ^ n = 1 := by
  induction n with
  | zero => exact Rat.pow_zero _
  | succ n ih => rw [Rat.pow_succ, ih]; decide +kernel

/-- La porta `X ⊗ … ⊗ X` commuta con il flip congiunto e recupera tutto,
per ogni numero di registri, come con i flip indipendenti
(`Universe.NoiseRecords.flipped_recovery`). -/
theorem flip_recovery (p : Rat) (n : Nat) :
    NoiseRecords.gainN n (power NoiseChannels.pauliX n) (jointFlip p (NoiseRecords.crosses n)) =
      1 := by
  have e : jointFlip p (NoiseRecords.crosses n) = fun r c =>
      real (1 - p) * power NoiseChannels.cross n r c +
        (fun r c => real p * power (fun a b => NoiseChannels.cross (!a) (!b)) n r c +
          (fun _ _ => (0 : Gauss)) r c) r c := by
    funext r c
    unfold jointFlip NoiseRecords.crosses
    rw [power_flip]
    gring
  have z : KrausChannels.gain (reg n) (power NoiseChannels.pauliX n) (fun _ _ => (0 : Gauss)) = 0 := by
    unfold KrausChannels.gain tr mul
    exact total_zero _ _ fun x _ => total_zero _ _ fun k _ => Gauss.zero_mul _
  rw [e, gain_words, gain_lin, gain_lin, z, ← gain_words, ← gain_words,
    NoiseRecords.gain_power NoiseChannels.pauliX NoiseChannels.cross 1 (by decide +kernel),
    NoiseRecords.gain_power NoiseChannels.pauliX (fun a b => NoiseChannels.cross (!a) (!b)) 1
      (by decide +kernel), one_pow]
  simp only [real]
  gring

end Universe.CorrelatedRecords
