/- Exact lower-affinity cut of heterogeneous two-reader laws.
   The four-corner reduction uses rational witnesses, not real square roots. -/
import Universe.UnequalReaders

namespace Universe.TwoUnequalReaders

open Universe.JointReaders Universe.ReaderIndependence
open Universe.DecoderRobustness (mix)
open Universe.FiniteIdentifiability (sum_add)

variable {X : Type}

/-- Joint concavity of the geometric mean, expressed on nonnegative
rational lower witnesses. No square-root extension is needed. -/
theorem geometric_mix (x y p q r s k : Rat)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (_hr : 0 ≤ r) (_hs : 0 ≤ s)
    (hr2 : r*r ≤ x*y) (hs2 : s*s ≤ p*q)
    (hk : 0 ≤ k) (hk1 : k ≤ 1) :
    mix k r s * mix k r s ≤ mix k x p * mix k y q := by
  have r1 := Rat.mul_le_mul_of_nonneg_right hr2 (sq_nonneg s)
  have s1 := Rat.mul_le_mul_of_nonneg_left hs2 (Rat.mul_nonneg hx hy)
  have rs : (r*s)*(r*s) ≤ (x*q)*(p*y) := by grind
  have amgm : (2*(r*s))*(2*(r*s)) ≤ (x*q+p*y)*(x*q+p*y) := by
    have d := sq_nonneg (x*q-p*y)
    grind
  have cross := le_of_sq (Rat.add_nonneg (Rat.mul_nonneg hx hq) (Rat.mul_nonneg hp hy)) amgm
  have a := Rat.mul_le_mul_of_nonneg_left hr2 (sq_nonneg (1-k))
  have b := Rat.mul_le_mul_of_nonneg_left hs2 (sq_nonneg k)
  have c := Rat.mul_le_mul_of_nonneg_left cross (Rat.mul_nonneg (show 0 ≤ 1-k by grind) hk)
  unfold mix
  grind

/-- Concavity for full finite-law rational lower certificates. -/
theorem lower_mix (xs : List X) (P Q R S : X → Rat) (k v : Rat)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (hr : ∀ x, 0 ≤ R x) (hs : ∀ x, 0 ≤ S x)
    (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (h1 : Lower xs P Q v) (h2 : Lower xs R S v) :
    Lower xs (fun x => mix k (P x) (R x)) (fun x => mix k (Q x) (S x)) v := by
  obtain ⟨r, nr, sr⟩ := h1
  obtain ⟨s, ns, ss⟩ := h2
  refine ⟨fun x => mix k (r x) (s x), ?_, ?_⟩
  · intro x hx
    refine ⟨Rat.add_nonneg (Rat.mul_nonneg (by grind) (nr x hx).1)
      (Rat.mul_nonneg hk (ns x hx).1), ?_⟩
    exact geometric_mix _ _ _ _ _ _ _ (hp x) (hq x) (hr x) (hs x)
      (nr x hx).1 (ns x hx).1 (nr x hx).2 (ns x hx).2 hk hk1
  · unfold mix
    rw [sum_add, sum_mul, sum_mul]
    have h := Rat.mul_le_mul_of_nonneg_left sr (show 0 ≤ 1-k by grind)
    have h' := Rat.mul_le_mul_of_nonneg_left ss hk
    grind

/-- a,b are the two fixed symmetric error rates; t is the probability
that both readers err in the specified branch. -/
def law (a b t : Rat) (branch : Bool) (z : Bool × Bool) : Rat :=
  if z.1 = branch then (if z.2 = branch then 1-a-b+t else b-t)
  else (if z.2 = branch then a-t else t)

theorem law_nonneg (a b t : Rat) (_ha : 0 ≤ a) (hab : a ≤ b) (hb : 2*b ≤ 1)
    (ht : 0 ≤ t) (hta : t ≤ a) (branch : Bool) (z : Bool × Bool) :
    0 ≤ law a b t branch z := by
  obtain ⟨x,y⟩ := z
  cases branch <;> cases x <;> cases y <;> simp [law] <;> grind

theorem law_total (a b t : Rat) (branch : Bool) :
    sum outcomes (law a b t branch) = 1 := by
  cases branch <;> simp [outcomes,pairs,sum,law] <;> grind

theorem law_marginals (a b t : Rat) (branch bit : Bool) :
    law a b t branch (bit, false) + law a b t branch (bit, true) =
      (if bit = branch then 1-a else a) ∧
    law a b t branch (false, bit) + law a b t branch (true, bit) =
      (if bit = branch then 1-b else b) := by
  cases branch <;> cases bit <;> simp [law] <;> grind

/-- Conversely the given binary marginals determine the whole table from
the one simultaneous-error cell, including degenerate boundary rates. -/
theorem law_complete (a b : Rat) (branch : Bool) (P : Bool × Bool → Rat)
    (h1 : ∀ bit, P (bit,false)+P (bit,true) = if bit=branch then 1-a else a)
    (h2 : ∀ bit, P (false,bit)+P (true,bit) = if bit=branch then 1-b else b) :
    P = law a b (P (!branch,!branch)) branch := by
  funext z
  obtain ⟨x,y⟩ := z
  have h10 := h1 false
  have h11 := h1 true
  have h20 := h2 false
  have h21 := h2 true
  cases branch <;> cases x <;> cases y <;> simp [law] at * <;> grind

/-- Nonnegative tables with the prescribed first marginal have a feasible
simultaneous-error coordinate. -/
theorem law_coordinate (a : Rat) (branch : Bool) (P : Bool × Bool → Rat)
    (hp : ∀ z, 0 ≤ P z)
    (h1 : ∀ bit, P (bit,false)+P (bit,true) = if bit=branch then 1-a else a) :
    0 ≤ P (!branch,!branch) ∧ P (!branch,!branch) ≤ a := by
  refine ⟨hp _, ?_⟩
  have h := h1 (!branch)
  have k := hp (!branch,branch)
  cases branch <;> simp at h k ⊢ <;> grind

theorem law_interpolate (a b k : Rat) (branch : Bool) :
    law a b (k*a) branch = fun z => mix k (law a b 0 branch z) (law a b a branch z) := by
  funext z
  obtain ⟨x,y⟩ := z
  cases branch <;> cases x <;> cases y <;> simp [law,mix] <;> grind

/-- All four corner certificates imply the same lower certificate at every
feasible pair of correlations, including zero and half error. -/
theorem corner_cut (a b t u v : Rat)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 2*b ≤ 1)
    (ht : 0 ≤ t) (hta : t ≤ a) (hu : 0 ≤ u) (hua : u ≤ a)
    (h00 : Lower outcomes (law a b 0 false) (law a b 0 true) v)
    (h01 : Lower outcomes (law a b 0 false) (law a b a true) v)
    (h10 : Lower outcomes (law a b a false) (law a b 0 true) v)
    (h11 : Lower outcomes (law a b a false) (law a b a true) v) :
    Lower outcomes (law a b t false) (law a b u true) v := by
  by_cases az : a = 0
  · have tz : t=0 := by grind
    have uz : u=0 := by grind
    simpa [tz,uz] using h00
  have ap : 0 < a := by grind
  let k := t/a
  let l := u/a
  have ik : k*a=t := Rat.div_mul_cancel az
  have il : l*a=u := Rat.div_mul_cancel az
  have invpos := Rat.inv_pos.mpr ap
  have kn : 0 ≤ k := by unfold k; rw [Rat.div_def]; exact Rat.mul_nonneg ht (Rat.le_of_lt invpos)
  have ln : 0 ≤ l := by unfold l; rw [Rat.div_def]; exact Rat.mul_nonneg hu (Rat.le_of_lt invpos)
  have k1 : k≤1 := by
    apply Classical.byContradiction
    intro h
    have hlt : 1 < k := by grind
    have := Rat.mul_lt_mul_of_pos_right hlt ap
    rw [ik, Rat.one_mul] at this
    grind
  have l1 : l≤1 := by
    apply Classical.byContradiction
    intro h
    have hlt : 1 < l := by grind
    have := Rat.mul_lt_mul_of_pos_right hlt ap
    rw [il,Rat.one_mul] at this
    grind
  have nonneg (w : Rat) (hw : 0≤w) (hwa : w≤a) (branch : Bool) :=
    law_nonneg a b w ha hab hb hw hwa branch
  have h0 := lower_mix outcomes _ _ _ _ l v
    (nonneg 0 (by decide) ha false) (nonneg 0 (by decide) ha true)
    (nonneg 0 (by decide) ha false) (nonneg a ha (by grind) true) ln l1 h00 h01
  have h1 := lower_mix outcomes _ _ _ _ l v
    (nonneg a ha (by grind) false) (nonneg 0 (by decide) ha true)
    (nonneg a ha (by grind) false) (nonneg a ha (by grind) true) ln l1 h10 h11
  have same (P : Bool × Bool → Rat) : (fun x => mix l (P x) (P x)) = P := by
    funext x
    unfold mix
    grind
  rw [same, ← law_interpolate a b l true, il] at h0 h1
  have h := lower_mix outcomes _ _ _ _ k v
    (nonneg 0 (by decide) ha false) (nonneg u hu hua true)
    (nonneg a ha (by grind) false) (nonneg u hu hua true) kn k1 h0 h1
  have same' : (fun x => mix k (law a b u true x) (law a b u true x)) = law a b u true := by
    funext x
    unfold mix
    grind
  rw [same', ← law_interpolate a b k false, ik] at h
  exact h

/-- Exact rational lower cut: the universal optimization reduces to four
attainable vertices. Necessity follows by specializing the free parameters. -/
theorem corner_iff (a b v : Rat) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 2*b ≤ 1) :
    (∀ t u : Rat, 0≤t → t≤a → 0≤u → u≤a →
      Lower outcomes (law a b t false) (law a b u true) v) ↔
    Lower outcomes (law a b 0 false) (law a b 0 true) v ∧
    Lower outcomes (law a b 0 false) (law a b a true) v ∧
    Lower outcomes (law a b a false) (law a b 0 true) v ∧
    Lower outcomes (law a b a false) (law a b a true) v := by
  constructor
  · intro h
    exact ⟨h 0 0 (by decide) ha (by decide) ha,
      h 0 a (by decide) ha ha (by grind),
      h a 0 ha (by grind) (by decide) ha,
      h a a ha (by grind) ha (by grind)⟩
  · intro h t u ht hta hu hua
    exact corner_cut a b t u v ha hab hb ht hta hu hua h.1 h.2.1 h.2.2.1 h.2.2.2

/-- A concrete four-cell certificate. -/
theorem lower_four (P Q : Bool × Bool → Rat) (v : Rat) :
    Lower outcomes P Q v ↔ ∃ r1 r2 r3 r4 : Rat,
      0≤r1 ∧ 0≤r2 ∧ 0≤r3 ∧ 0≤r4 ∧
      r1*r1 ≤ P (false,false)*Q (false,false) ∧
      r2*r2 ≤ P (false,true)*Q (false,true) ∧
      r3*r3 ≤ P (true,false)*Q (true,false) ∧
      r4*r4 ≤ P (true,true)*Q (true,true) ∧ v≤r1+r2+r3+r4 := by
  constructor
  · rintro ⟨r,h,e⟩
    have h1 := h (false,false) (by decide)
    have h2 := h (false,true) (by decide)
    have h3 := h (true,false) (by decide)
    have h4 := h (true,true) (by decide)
    refine ⟨_,_,_,_,h1.1,h2.1,h3.1,h4.1,h1.2,h2.2,h3.2,h4.2,?_⟩
    change v≤r (false,false)+(r (false,true)+(r (true,false)+(r (true,true)+0))) at e
    grind
  · rintro ⟨r1,r2,r3,r4,n1,n2,n3,n4,h1,h2,h3,h4,e⟩
    let r : Bool × Bool → Rat := fun z => if z.1 then (if z.2 then r4 else r3)
      else (if z.2 then r2 else r1)
    refine ⟨r,?_,?_⟩
    · intro z _
      obtain ⟨x,y⟩ := z
      cases x <;> cases y <;> simp [r] <;> constructor <;> assumption
    · change v≤r1+(r2+(r3+(r4+0)))
      grind

private theorem equal_roots (x y v h : Rat) (nx : 0≤x) (ny : 0≤y) (nv : 0≤v)
    (hx : x*x≤h) (hy : y*y≤h) (hv : v≤x+y) : v*v≤4*h := by
  have d := sq_nonneg (x-y)
  have e := Rat.mul_le_mul_of_nonneg_right hv nv
  have f := Rat.mul_le_mul_of_nonneg_left hv (Rat.add_nonneg nx ny)
  grind

/-- At the two specular corners, the cut is exactly a single square inequality. -/
theorem cut00 (a b v : Rat) (nv : 0≤v) :
    Lower outcomes (law a b 0 false) (law a b 0 true) v ↔ v*v≤4*a*b := by
  rw [lower_four]
  simp only [law, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  constructor
  · rintro ⟨r1,r2,r3,r4,n1,n2,n3,n4,h1,h2,h3,h4,hv⟩
    have z1 : r1=0 := Rat.le_antisymm (le_of_sq (by decide : 0 ≤ (0:Rat)) (by grind)) n1
    have z4 : r4=0 := Rat.le_antisymm (le_of_sq (by decide : 0 ≤ (0:Rat)) (by grind)) n4
    have h := equal_roots r2 r3 v (a*b) n2 n3 nv (by grind) (by grind) (by grind)
    grind
  · intro h
    exact ⟨0,v/2,v/2,0,by decide,by grind,by grind,by decide,
      by grind,by grind,by grind,by grind,by grind⟩

theorem cut11 (a b v : Rat) (nv : 0≤v) :
    Lower outcomes (law a b a false) (law a b a true) v ↔ v*v≤4*a*(1-b) := by
  rw [lower_four]
  simp only [law, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  constructor
  · rintro ⟨r1,r2,r3,r4,n1,n2,n3,n4,h1,h2,h3,h4,hv⟩
    have z2 : r2=0 := Rat.le_antisymm (le_of_sq (by decide : 0 ≤ (0:Rat)) (by grind)) n2
    have z3 : r3=0 := Rat.le_antisymm (le_of_sq (by decide : 0 ≤ (0:Rat)) (by grind)) n3
    have h := equal_roots r1 r4 v (a*(1-b)) n1 n4 nv (by grind) (by grind) (by grind)
    grind
  · intro h
    exact ⟨v/2,0,0,v/2,by grind,by decide,by decide,by grind,
      by grind,by grind,by grind,by grind,by grind⟩

/-- The non-specular two-root corner, represented without irrational scalars. -/
def mixedCut (a b v : Rat) : Prop :=
  ∃ x y : Rat, 0≤x ∧ 0≤y ∧ x*x≤a*(1-a-b) ∧ y*y≤a*(b-a) ∧ v≤x+y

theorem cut01 (a b v : Rat) :
    Lower outcomes (law a b 0 false) (law a b a true) v ↔ mixedCut a b v := by
  rw [lower_four]
  simp only [law, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mixedCut]
  constructor
  · rintro ⟨r1,r2,r3,r4,n1,n2,n3,n4,h1,h2,h3,h4,hv⟩
    have z2 : r2=0 := Rat.le_antisymm (le_of_sq (by decide : 0 ≤ (0:Rat)) (by grind)) n2
    have z4 : r4=0 := Rat.le_antisymm (le_of_sq (by decide : 0 ≤ (0:Rat)) (by grind)) n4
    exact ⟨r1,r3,n1,n3,by grind,by grind,by grind⟩
  · rintro ⟨x,y,nx,ny,hx,hy,hv⟩
    exact ⟨x,0,y,0,nx,by decide,ny,by decide,by grind,by grind,by grind,by grind,by grind⟩

theorem cut10 (a b v : Rat) :
    Lower outcomes (law a b a false) (law a b 0 true) v ↔ mixedCut a b v := by
  rw [lower_four]
  simp only [law, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mixedCut]
  constructor
  · rintro ⟨r1,r2,r3,r4,n1,n2,n3,n4,h1,h2,h3,h4,hv⟩
    have z1 : r1=0 := Rat.le_antisymm (le_of_sq (by decide : 0 ≤ (0:Rat)) (by grind)) n1
    have z3 : r3=0 := Rat.le_antisymm (le_of_sq (by decide : 0 ≤ (0:Rat)) (by grind)) n3
    exact ⟨r4,r2,n4,n2,by grind,by grind,by grind⟩
  · rintro ⟨x,y,nx,ny,hx,hy,hv⟩
    exact ⟨0,y,0,x,by decide,ny,by decide,nx,by grind,by grind,by grind,by grind,by grind⟩

/-- The complete rational lower cut at fixed heterogeneous marginals.
The unnecessary fourth corner is removed by a≤b≤1/2.
It characterizes the rationals `v ≥ 0` below the affinity of every law with
these marginals. That their supremum is the minimum affinity is a statement
over the reals and is not proved here. It is not a universally attainable
quantum visibility. -/
theorem least_cut (a b v : Rat) (ha : 0≤a) (hab : a≤b) (hb : 2*b≤1)
    (nv : 0≤v) :
    (∀ t u : Rat, 0≤t → t≤a → 0≤u → u≤a →
       Lower outcomes (law a b t false) (law a b u true) v) ↔
       v*v≤4*a*b ∧ mixedCut a b v := by
  rw [corner_iff a b v ha hab hb, cut00 a b v nv, cut01, cut10, cut11 a b v nv]
  constructor
  · intro h
    exact ⟨h.1,h.2.1⟩
  · intro h
    have le := Rat.mul_le_mul_of_nonneg_left (show b≤1-b by grind) (show 0≤4*a by grind)
    exact ⟨h.1,h.2,h.2,by grind⟩

end Universe.TwoUnequalReaders
