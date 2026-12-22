/-
Tre lettori con errori diversi, uguali fra i due rami.
Le leggi speculari sono disgiunte anche fuori dalle disuguaglianze triangolari.
-/
import Universe.TripleReaders
import Universe.DecoderRobustness
import Universe.RationalCut

namespace Universe.UnequalReaders

open Universe.Ring Universe.JointReaders Universe.ReaderIndependence
open Universe.ObserverInformation Universe.DecoderRobustness
open Universe.LocalRecovery (normSq)
open Universe.Recoverability (total)
open Universe.TripleReaders (Word words_nodup all_words bit)

/-- The even-parity tetrahedron. -/
def evenLaw (a b c : Rat) (w : Word) : Rat :=
  match w with
  | (false,false,false) => 1-(a+b+c)/2
  | (false,true,true) => (b+c-a)/2
  | (true,false,true) => (a+c-b)/2
  | (true,true,false) => (a+b-c)/2
  | _ => 0

def firstLaw (a b c : Rat) (w : Word) : Rat :=
  match w with
  | (false,false,false) => 1-a
  | (true,false,false) => a-b-c
  | (true,true,false) => b
  | (true,false,true) => c
  | _ => 0

def secondLaw (a b c : Rat) (w : Word) : Rat :=
  match w with
  | (false,false,false) => 1-b
  | (false,true,false) => b-a-c
  | (true,true,false) => a
  | (false,true,true) => c
  | _ => 0

def thirdLaw (a b c : Rat) (w : Word) : Rat :=
  match w with
  | (false,false,false) => 1-c
  | (false,false,true) => c-a-b
  | (true,false,true) => a
  | (false,true,true) => b
  | _ => 0

def law0 (a b c : Rat) (w : Word) : Rat :=
  if b+c < a then firstLaw a b c w
  else if a+c < b then secondLaw a b c w
  else if a+b < c then thirdLaw a b c w
  else evenLaw a b c w

def mirror (w : Word) : Word := (!w.1,!w.2.1,!w.2.2)

def law (a b c : Rat) (branch : Bool) (w : Word) : Rat :=
  law0 a b c (if branch then mirror w else w)

def errors (a b c : Rat) : Nat → Rat
  | 0 => a
  | 1 => b
  | _ => c

def marginal (a b c : Rat) (branch : Bool) (i : Nat) : Rat :=
  sum Universe.TripleReaders.words fun w => if bit w i = branch then 0 else law a b c branch w

/-- All four simplices give admissible masses in their respective regions. -/
theorem law_nonneg (a b c : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : 2*a ≤ 1) (hb' : 2*b ≤ 1) (hc' : 2*c ≤ 1)
    (branch : Bool) (w : Word) : 0 ≤ law a b c branch w := by
  obtain ⟨x,y,z⟩ := w
  by_cases h1 : b+c < a <;> by_cases h2 : a+c < b <;> by_cases h3 : a+b < c <;>
    cases branch <;> cases x <;> cases y <;> cases z <;>
    simp [law,mirror,law0,firstLaw,secondLaw,thirdLaw,evenLaw,h1,h2,h3] <;> grind

theorem law_total (a b c : Rat) (branch : Bool) :
    sum Universe.TripleReaders.words (law a b c branch) = 1 := by
  cases branch <;> simp [Universe.TripleReaders.words,sum,law,mirror,law0,firstLaw,secondLaw,thirdLaw,evenLaw] <;> grind

theorem marginal_error (a b c : Rat) (branch : Bool) (i : Nat) :
    marginal a b c branch i = errors a b c i := by
  cases branch <;> cases i with
  | zero => simp [marginal,Universe.TripleReaders.words,sum,bit,errors,law,mirror,law0,firstLaw,secondLaw,thirdLaw,evenLaw] <;> grind
  | succ i =>
    cases i <;> simp [marginal,Universe.TripleReaders.words,sum,bit,errors,law,mirror,law0,firstLaw,secondLaw,thirdLaw,evenLaw] <;> grind

/-- None of the four possible supports contains an antipodal pair. -/
theorem disjoint_support (a b c : Rat) (w : Word) :
    law a b c false w * law a b c true w = 0 := by
  obtain ⟨x,y,z⟩ := w
  cases x <;> cases y <;> cases z <;>
    simp [law,mirror,law0,firstLaw,secondLaw,thirdLaw,evenLaw] <;> grind

theorem exact_zero (a b c : Rat) :
    Exact Universe.TripleReaders.words (law a b c false) (law a b c true) 0 := by
  refine ⟨⟨fun _ => 0, ?_, by decide +kernel⟩, ⟨fun _ => 0, ?_, by decide +kernel⟩⟩
  · intro w _
    rw [disjoint_support]
    exact ⟨Rat.le_refl, by simp⟩
  · intro w _
    rw [disjoint_support]
    exact ⟨Rat.le_refl, by simp⟩

def decoder (a b c : Rat) (w : Word) : Bool := decide (law a b c false w = 0)

theorem decoder_perfect (a b c : Rat) :
    wrongMass Universe.TripleReaders.words (law a b c false) (law a b c true) (decoder a b c) = 0 := by
  unfold wrongMass
  rw [sum_congr _ _ (fun _ => 0) ?_]
  · decide +kernel
  · intro w _
    have h := disjoint_support a b c w
    unfold decoder
    by_cases hz : law a b c false w = 0
    · simp [hz]
    · have hq := (Rat.mul_eq_zero.mp h).resolve_left hz
      simp [hz,hq]

/-- Every compatible gain disappears, irrespective of how small or large
the three individual errors are within their symmetric range. -/
theorem no_visibility (a b c : Rat) (l : List (Share Word))
    (p : ∀ w, massP l w = law a b c false w) (q : ∀ w, massQ l w = law a b c true w) :
    gain l = 0 := by
  have up : Upper Universe.TripleReaders.words (massP l) (massQ l) 0 := by
    refine ⟨fun _ => 0, ?_, by decide +kernel⟩
    intro w _
    rw [p,q,disjoint_support]
    exact ⟨Rat.le_refl,by simp⟩
  have h := joint_bound Universe.TripleReaders.words words_nodup l (fun s _ => all_words s.key) 0 up
  exact Universe.LocalRecovery.normSq_eq_zero (Rat.le_antisymm (by grind) (Universe.LocalRecovery.normSq_nonneg _))

/-- The probability-law extremum is zero for every admissible heterogeneous triple. -/
theorem realizes_zero (a b c : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : 2*a ≤ 1) (hb' : 2*b ≤ 1) (hc' : 2*c ≤ 1) :
    (∀ branch w, 0 ≤ law a b c branch w) ∧
    (∀ branch, sum Universe.TripleReaders.words (law a b c branch) = 1) ∧
    (∀ branch i, marginal a b c branch i = errors a b c i) ∧
    Exact Universe.TripleReaders.words (law a b c false) (law a b c true) 0 :=
  ⟨law_nonneg a b c ha hb hc ha' hb' hc', law_total a b c,
    marginal_error a b c, exact_zero a b c⟩

/-! Appending arbitrary branch-dependent binary channels preserves disjointness. -/

variable {X Y : Type}

def coin (e : Rat) (branch bit : Bool) : Rat :=
  if branch = bit then 1-e else e

def appendLaw (P : X → Rat) (e : Rat) (branch : Bool) (z : X × Bool) : Rat :=
  P z.1 * coin e branch z.2

theorem coin_total (e : Rat) (branch : Bool) :
    sum [false,true] (coin e branch) = 1 := by
  cases branch <;> simp [sum,coin] <;> grind

theorem append_nonneg (P : X → Rat) (e : Rat) (he : 0 ≤ e) (h1 : e ≤ 1)
    (hp : ∀ x, 0 ≤ P x) (branch : Bool) (z : X × Bool) :
    0 ≤ appendLaw P e branch z := by
  apply Rat.mul_nonneg (hp z.1)
  unfold coin
  split <;> grind

theorem append_total (xs : List X) (P : X → Rat) (e : Rat) (branch : Bool)
    (n : sum xs P = 1) :
    sum (pairs xs [false,true]) (appendLaw P e branch) = 1 := by
  unfold appendLaw
  rw [sum_pairs, sum_product, n, coin_total]
  decide +kernel

theorem append_old_error (xs : List X) (P : X → Rat) (e : Rat) (branch : Bool)
    (d : X → Bool) :
    sum (pairs xs [false,true]) (fun z => if d z.1 = branch then 0 else
      appendLaw P e branch z) = sum xs (fun x => if d x = branch then 0 else P x) := by
  rw [sum_pairs]
  apply sum_congr
  intro x _
  by_cases h : d x = branch
  · simp [h,sum]; decide +kernel
  · simp [h,appendLaw,sum,coin]
    cases branch <;> simp <;> grind

theorem append_new_error (xs : List X) (P : X → Rat) (e : Rat) (branch : Bool)
    (n : sum xs P = 1) :
    sum (pairs xs [false,true]) (fun z => if z.2 = branch then 0 else
      appendLaw P e branch z) = e := by
  rw [sum_pairs]
  rw [sum_congr xs _ (fun x => e * P x) ?_, sum_mul, n]
  · grind
  · intro x _
    cases branch <;> simp [appendLaw,sum,coin] <;> grind

theorem append_disjoint (P Q : X → Rat) (e : Rat)
    (h : ∀ x, P x * Q x = 0) (z : X × Bool) :
    appendLaw P e false z * appendLaw Q e true z = 0 := by
  unfold appendLaw
  have := h z.1
  grind

/-- Every nonnegative rational lower affinity certificate obeys the
error ceiling of any single decoder. -/
theorem lower_decoder_ceiling (xs : List X) (P Q : X → Rat) (d : X → Bool)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (nP : sum xs P = 1) (nQ : sum xs Q = 1)
    (e : Rat) (herr : wrongMass xs P Q d = 2*e)
    (s : Rat) (hs : 0 ≤ s) (hL : Lower xs P Q s) :
    s*s ≤ 4*e*(1-e) := by
  obtain ⟨r, hr, hsum⟩ := hL
  have v := decoder_visibility xs P Q d (fun x => (⟨r x,0⟩ : Gauss)) hp hq nP nQ
    (fun x hx => by have := (hr x hx).2; change r x*r x+0*0 ≤ _; grind)
  rw [Universe.JointReaders.total_real, herr] at v
  unfold normSq at v
  have nn := sum_nonneg xs r (fun x hx => (hr x hx).1)
  have := Rat.mul_nonneg (show 0≤sum xs r-s by grind) (show 0≤sum xs r+s by grind)
  grind

/-- A common stochastic kernel preserves an exact rational affinity witness.
The kernel can have arbitrary correlations among the appended outcomes. -/
theorem common_kernel_exact (xs : List X) (ys : List Y) (P Q r : X → Rat)
    (K : X → Y → Rat) (hk : ∀ x y, 0 ≤ K x y)
    (nk : ∀ x, sum ys (K x) = 1)
    (hr : ∀ x, 0 ≤ r x) (sq : ∀ x, r x * r x = P x * Q x) :
    Exact (pairs xs ys) (fun z => P z.1 * K z.1 z.2)
      (fun z => Q z.1 * K z.1 z.2) (sum xs r) := by
  have nonneg : ∀ z : X × Y, 0 ≤ r z.1 * K z.1 z.2 :=
    fun z => Rat.mul_nonneg (hr z.1) (hk z.1 z.2)
  have root : ∀ z : X × Y, (r z.1 * K z.1 z.2) * (r z.1 * K z.1 z.2) =
      (P z.1 * K z.1 z.2) * (Q z.1 * K z.1 z.2) := by
    intro z
    have := sq z.1
    grind
  have total_root : sum (pairs xs ys) (fun z => r z.1 * K z.1 z.2) = sum xs r := by
    rw [sum_pairs]
    apply sum_congr
    intro x _
    change (sum ys fun y => r x * K x y) = r x
    rw [sum_mul, nk]
    grind
  refine ⟨⟨fun z => r z.1 * K z.1 z.2, ?_, by rw [total_root]; exact Rat.le_refl⟩,
    ⟨fun z => r z.1 * K z.1 z.2, ?_, by rw [total_root]; exact Rat.le_refl⟩⟩
  · intro z _
    exact ⟨nonneg z, by rw [root z]; exact Rat.le_refl⟩
  · intro z _
    exact ⟨nonneg z, by rw [root z]; exact Rat.le_refl⟩

/-! The entire interval at fixed heterogeneous marginal errors. -/

def mixedLaw (a b c delta : Rat) (branch : Bool) (w : Word) : Rat :=
  mix delta (law a b c branch w) (law a b c (!branch) w)

theorem mixed_total (a b c delta : Rat) (branch : Bool) :
    sum Universe.TripleReaders.words (mixedLaw a b c delta branch) = 1 :=
  mix_normalized _ _ _ _ (law_total a b c branch) (law_total a b c (!branch))

theorem mixed_error (a b c delta : Rat) (branch : Bool) (i : Nat) :
    (sum Universe.TripleReaders.words fun w =>
      if bit w i = branch then 0 else mixedLaw a b c delta branch w) =
        delta+(1-2*delta)*errors a b c i := by
  let ws := Universe.TripleReaders.words
  let f := fun w => if bit w i = branch then 0 else law a b c branch w
  let q := fun w => if bit w i = branch then 0 else law a b c (!branch) w
  have hf : sum ws f = errors a b c i := marginal_error _ _ _ _ _
  have hq : sum ws q = 1-errors a b c i := by
    have h := marginal_error a b c (!branch) i
    have t := law_total a b c (!branch)
    have eq : sum ws (fun w => q w + (if bit w i = !branch then 0 else law a b c (!branch) w)) =
        sum ws (law a b c (!branch)) := by
      apply sum_congr
      intro w _
      unfold q
      cases branch <;> cases bit w i <;> simp <;> grind
    rw [Universe.FiniteIdentifiability.sum_add, t] at eq
    change sum ws (fun w => if bit w i = !branch then 0 else law a b c (!branch) w) =
      errors a b c i at h
    rw [h] at eq
    grind
  rw [sum_congr _ _ (fun w => (1-delta)*f w+delta*q w) ?_,
    Universe.FiniteIdentifiability.sum_add, sum_mul, sum_mul, hf, hq]
  · grind
  · intro w _
    unfold f q mixedLaw mix
    split <;> simp <;> grind

def baseError (e delta : Rat) : Rat := if 2*delta = 1 then 0 else (e-delta)/(1-2*delta)

theorem base_error (e delta : Rat) (_hd : 0 ≤ delta) (he : delta ≤ e) (h1 : 2*e ≤ 1) :
    0 ≤ baseError e delta ∧ 2*baseError e delta ≤ 1 ∧
      delta+(1-2*delta)*baseError e delta = e := by
  unfold baseError
  split
  · grind
  · rename_i hn
    have hpos : 0 < 1-2*delta := by grind
    have hc : ((e-delta)/(1-2*delta))*(1-2*delta) = e-delta :=
      Rat.div_mul_cancel (Rat.ne_of_gt hpos)
    have hw : 0 ≤ (e-delta)/(1-2*delta) := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
    have := Rat.mul_le_mul_of_nonneg_right (show 2*(e-delta) ≤ 1-2*delta by grind)
      (show 0 ≤ (1-2*delta)⁻¹ by exact Rat.le_of_lt (Rat.inv_pos.mpr hpos))
    have hc2 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hpos)
    rw [Rat.div_def] at hc hw ⊢
    grind

theorem mixed_decoder_wrong (a b c delta : Rat) :
    wrongMass Universe.TripleReaders.words (mixedLaw a b c delta false)
      (mixedLaw a b c delta true) (decoder a b c) = 2*delta := by
  have h := mixture_wrong Universe.TripleReaders.words (law a b c false) (law a b c true)
    (decoder a b c) delta (law_total _ _ _ _) (law_total _ _ _ _)
  rw [decoder_perfect] at h
  change wrongMass Universe.TripleReaders.words
    (fun x => mix delta (law a b c false x) (law a b c true x))
    (fun x => mix delta (law a b c true x) (law a b c false x)) (decoder a b c) = _
  grind

/-- A common disjoint-support mixture witnesses every strict lower square
threshold, even when the real affinity has no rational square root. -/
theorem mixture_lower_cut (xs : List X) (P Q : X → Rat) (delta q : Rat)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (nP : sum xs P = 1) (nQ : sum xs Q = 1)
    (disjoint : ∀ x, P x*Q x = 0)
    (h0 : 0 ≤ q) (h1 : q < 4*delta*(1-delta)) :
    ∃ s : Rat, 0 ≤ s ∧ q < s*s ∧
      Lower xs (fun x => mix delta (P x) (Q x)) (fun x => mix delta (Q x) (P x)) s := by
  obtain ⟨r, hr, lo, hi⟩ := Universe.RationalCut.square_between (q/4) (delta*(1-delta))
    (by grind) (by grind)
  refine ⟨2*r, by grind, by grind, ⟨fun x => r*(P x+Q x), ?_, ?_⟩⟩
  · intro x _
    have nonneg := Rat.add_nonneg (hp x) (hq x)
    refine ⟨Rat.mul_nonneg (Rat.le_of_lt hr) nonneg, ?_⟩
    have mult := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hi) (sq_nonneg (P x+Q x))
    have h := disjoint x
    calc
      _ = (r*r)*((P x+Q x)*(P x+Q x)) := by grind
      _ ≤ delta*(1-delta)*((P x+Q x)*(P x+Q x)) := mult
      _ = _ := by unfold mix; grind
  · rw [sum_mul, Universe.FiniteIdentifiability.sum_add, nP,nQ]
    grind

/-- Each admissible joint error is feasible at the prescribed three
marginals. The same decoder from the original support is used. -/
theorem realizes_mixed (a b c delta : Rat) (hd : 0 ≤ delta)
    (ha : delta ≤ a) (hb : delta ≤ b) (hc : delta ≤ c)
    (ha' : 2*a ≤ 1) (hb' : 2*b ≤ 1) (hc' : 2*c ≤ 1) :
    let A := baseError a delta
    let B := baseError b delta
    let C := baseError c delta
    (∀ branch w, 0 ≤ mixedLaw A B C delta branch w) ∧
    (∀ branch, sum Universe.TripleReaders.words (mixedLaw A B C delta branch) = 1) ∧
    (∀ branch i, (sum Universe.TripleReaders.words fun w =>
      if bit w i = branch then 0 else mixedLaw A B C delta branch w) = errors a b c i) ∧
    wrongMass Universe.TripleReaders.words (mixedLaw A B C delta false)
      (mixedLaw A B C delta true) (decoder A B C) = 2*delta ∧
    (∀ q : Rat, 0 ≤ q → q < 4*delta*(1-delta) →
      ∃ s : Rat, 0 ≤ s ∧ q < s*s ∧ Lower Universe.TripleReaders.words
        (mixedLaw A B C delta false) (mixedLaw A B C delta true) s) := by
  dsimp only
  have A := base_error a delta hd ha ha'
  have B := base_error b delta hd hb hb'
  have C := base_error c delta hd hc hc'
  have nn := law_nonneg _ _ _ A.1 B.1 C.1 A.2.1 B.2.1 C.2.1
  refine ⟨fun branch w => mix_nonneg delta _ _ hd (by grind) (nn branch w) (nn (!branch) w),
    mixed_total _ _ _ _, ?_, mixed_decoder_wrong _ _ _ _, ?_⟩
  · intro branch i
    rw [mixed_error]
    cases i with
    | zero => exact A.2.2
    | succ i =>
      cases i with
      | zero => exact B.2.2
      | succ i => exact C.2.2
  · intro q hq hq'
    exact mixture_lower_cut _ _ _ delta q (nn false) (nn true)
      (law_total _ _ _ _) (law_total _ _ _ _) (disjoint_support _ _ _) hq hq'

/-- The support decoder is Bayes-optimal for mixtures up to one half. -/
theorem mixed_decoder_optimal (a b c delta : Rat) (_hd : 0 ≤ delta) (h1 : 2*delta ≤ 1)
    (hp : ∀ branch w, 0 ≤ law a b c branch w) (d : Word → Bool) :
    2*delta ≤ wrongMass Universe.TripleReaders.words (mixedLaw a b c delta false)
      (mixedLaw a b c delta true) d := by
  rw [← mixed_decoder_wrong a b c delta]
  unfold wrongMass
  apply sum_le
  intro w _
  have dis := disjoint_support a b c w
  have P := hp false w
  have Q := hp true w
  unfold decoder mixedLaw mix
  by_cases z : law a b c false w = 0
  · have h := Rat.mul_nonneg (show 0 ≤ 1-2*delta by grind) Q
    cases d w <;> simp [z] <;> grind
  · have z' := (Rat.mul_eq_zero.mp dis).resolve_left z
    have h := Rat.mul_nonneg (show 0 ≤ 1-2*delta by grind) P
    cases d w <;> simp [z,z'] <;> grind

/-- The mixture realizes the squared affinity cut exactly, from below
and above, without adjoining irrational roots. -/
theorem mixed_upper (a b c delta : Rat) (hd : 0 ≤ delta) (h1 : 2*delta ≤ 1)
    (hp : ∀ branch w, 0 ≤ law a b c branch w) (s : Rat) (hs : 0 ≤ s)
    (hL : Lower Universe.TripleReaders.words (mixedLaw a b c delta false)
      (mixedLaw a b c delta true) s) : s*s ≤ 4*delta*(1-delta) := by
  apply lower_decoder_ceiling _ _ _ (decoder a b c)
  · intro w
    exact mix_nonneg delta _ _ hd (by grind) (hp false w) (hp true w)
  · intro w
    exact mix_nonneg delta _ _ hd (by grind) (hp true w) (hp false w)
  · exact mixed_total a b c delta false
  · exact mixed_total a b c delta true
  · exact mixed_decoder_wrong _ _ _ _
  · exact hs
  · exact hL

end Universe.UnequalReaders
