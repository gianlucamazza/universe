/-
Taglio razionale del supremo: separazione di quadrati e testimoni unitari.
Nessuna radice reale nel kernel.
-/
import Universe.VisibilityOptimum
import Universe.JointReaders

namespace Universe.RationalCut

open Universe.Ring Universe.LocalRecovery Universe.RationalRecovery Universe.VisibilityBounds
open Universe.JointReaders (sq_nonneg le_of_sq)

private theorem div_pos (a b : Rat) (ha : 0 < a) (hb : 0 < b) : 0 < a/b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

/-- Every nonnegative rational interval contains a square of a positive rational. -/
theorem square_between (q h : Rat) (hq : 0 ≤ q) (hh : q < h) :
    ∃ r : Rat, 0 < r ∧ q < r*r ∧ r*r < h := by
  let k := 1 + (2*q+3)/(h-q)
  have hg : 0 < h-q := by grind
  have hk : 1 < k := by
    have := div_pos (2*q+3) (h-q) (by grind) hg
    unfold k
    grind
  have hk0 : 0 < k := by grind
  have kx : k*(h-q) = h-q + (2*q+3) := by
    unfold k
    have a := Rat.div_mul_cancel (a := 2*q+3) (Rat.ne_of_gt hg)
    grind
  let f := k*k*q
  have hf : 0 ≤ f := Rat.mul_nonneg (sq_nonneg k) hq
  have hfloor : 0 ≤ f.floor := by
    have a := Rat.lt_floor_add_one f
    apply Classical.byContradiction
    intro hn
    have hz : f.floor + 1 ≤ 0 := by omega
    have hz' : (↑(f.floor+1) : Rat) ≤ 0 := by exact Rat.intCast_nonpos.mpr hz
    grind
  let n := f.floor.toNat
  have hn : (↑n : Rat) = ↑f.floor := by
    change (↑f.floor.toNat : Rat) = ↑f.floor
    exact (show (↑(↑f.floor.toNat : Int) : Rat) = ↑f.floor from congrArg (fun x : Int => (x : Rat)) (Int.toNat_of_nonneg hfloor))
  let z : Rat := ↑(Nat.sqrt n)
  have hz : 0 ≤ z := Rat.natCast_nonneg
  have h1 : z*z ≤ f := by
    have nn := Rat.natCast_le_natCast.mpr (Nat.sqrt_le n)
    rw [Rat.natCast_mul, hn] at nn
    exact Rat.le_trans nn (Rat.floor_le f)
  have h2 : f < (z+1)*(z+1) := by
    have nn := Nat.lt_succ_sqrt n
    have ni : n+1 ≤ (Nat.sqrt n).succ*(Nat.sqrt n).succ := by omega
    have nr := Rat.natCast_le_natCast.mpr ni
    simp only [Rat.natCast_mul, Nat.succ_eq_add_one, Rat.natCast_add] at nr
    change (↑n : Rat)+1 ≤ (z+1)*(z+1) at nr
    rw [hn] at nr
    have ff := Rat.lt_floor_add_one f
    rw [Rat.intCast_add] at ff
    change f < (↑f.floor : Rat)+1 at ff
    grind
  have zbound : z ≤ k*(q+1) := by
    apply le_of_sq (Rat.mul_nonneg (by grind : 0 ≤ k) (by grind : 0 ≤ q+1))
    have p := Rat.mul_nonneg (sq_nonneg k) (show 0 ≤ (q+1)*(q+1)-q by
      have := sq_nonneg q; grind)
    unfold f at h1
    grind
  have hgap : (z+1)*(z+1) < k*k*h := by
    have a := Rat.mul_pos hk0 (show 0 < k*(h-q)-(2*q+3) by grind)
    unfold f at h1
    grind
  let r := (z+1)/k
  have hr : 0 < r := div_pos _ _ (by grind) hk0
  have id : r*k = z+1 := Rat.div_mul_cancel (Rat.ne_of_gt hk0)
  have eq : k*k*(r*r) = (z+1)*(z+1) := by
    calc
      _ = (r*k)*(r*k) := by grind
      _ = _ := by rw [id]
  have lo : q < r*r := by
    apply Rat.lt_of_mul_lt_mul_left (c := k*k) _ (sq_nonneg k)
    rw [eq]
    exact h2
  have hi : r*r < h := by
    apply Rat.lt_of_mul_lt_mul_left (c := k*k) _ (sq_nonneg k)
    rw [eq]
    exact hgap
  exact ⟨r, hr, lo, hi⟩

private theorem sphere_positive (a b c d r : Rat) (ha : 0 ≤ a)
    (hr : 0 < r) (hs : r*r < a*a+b*b+c*c+d*d) :
    ∃ x y z w : Rat, x*x+y*y+z*z+w*w = 1 ∧ r < a*x+b*y+c*z+d*w ∧
      (c = 0 → z = 0) ∧ (d = 0 → w = 0) := by
  let s := r+a
  let L := b*b+c*c+d*d
  let v := s*s+L
  have hp : 0 < s := by grind
  have hl : 0 ≤ L := Rat.add_nonneg (Rat.add_nonneg (sq_nonneg b) (sq_nonneg c)) (sq_nonneg d)
  have hv : 0 < v := by
    have := Rat.mul_pos hp hp
    dsimp [v]; grind
  have hn := Rat.ne_of_gt hv
  let x := (s*s-L)/v
  let y := (2*s*b)/v
  let z := (2*s*c)/v
  let w := (2*s*d)/v
  have hx : x*v = s*s-L := Rat.div_mul_cancel hn
  have hy : y*v = 2*s*b := Rat.div_mul_cancel hn
  have hz : z*v = 2*s*c := Rat.div_mul_cancel hn
  have hw : w*v = 2*s*d := Rat.div_mul_cancel hn
  have eq : (x*x+y*y+z*z+w*w)*v*v = v*v := by
    calc
      _ = (x*v)*(x*v)+(y*v)*(y*v)+(z*v)*(z*v)+(w*v)*(w*v) := by grind
      _ = _ := by rw [hx,hy,hz,hw]; dsimp [v,L]; grind
  have eq0 : (x*x+y*y+z*z+w*w-1)*(v*v) = 0 := by grind
  have eq1 : x*x+y*y+z*z+w*w-1 = 0 :=
    (Rat.mul_eq_zero.mp eq0).resolve_right (Rat.ne_of_gt (Rat.mul_pos hv hv))
  have proj : (a*x+b*y+c*z+d*w-r)*v = s*(a*a+L-r*r) := by
    calc
      _ = a*(x*v)+b*(y*v)+c*(z*v)+d*(w*v)-r*v := by grind
      _ = _ := by rw [hx,hy,hz,hw]; dsimp [v,s,L]; grind
  have p := Rat.mul_pos hp (show 0 < a*a+L-r*r by dsimp [L]; grind)
  have gt : r < a*x+b*y+c*z+d*w := by
    apply Rat.lt_of_mul_lt_mul_left (c := v) _ (by grind)
    grind
  refine ⟨x,y,z,w,by grind,gt,?_,?_⟩
  · intro h; dsimp [z]; rw [h]; simp; rw [Rat.div_def,Rat.zero_mul]
  · intro h; dsimp [w]; rw [h]; simp; rw [Rat.div_def,Rat.zero_mul]

/-- Rational unit sphere support in four coordinates. -/
theorem sphere_support (a b c d r : Rat) (hr : 0 < r)
    (hs : r*r < a*a+b*b+c*c+d*d) :
    ∃ x y z w : Rat, x*x+y*y+z*z+w*w = 1 ∧ r < a*x+b*y+c*z+d*w ∧
      (c = 0 → z = 0) ∧ (d = 0 → w = 0) := by
  by_cases ha : 0 ≤ a
  · exact sphere_positive a b c d r ha hr hs
  · obtain ⟨x,y,z,w,hn,hd,hz,hw⟩ :=
      sphere_positive (-a) (-b) (-c) (-d) r (by grind) hr (by grind)
    refine ⟨-x,-y,-z,-w,by grind,by grind,?_,?_⟩
    · intro h; have := hz (by grind); grind
    · intro h; have := hw (by grind); grind

/-- The same rational support construction on the complex unit circle.
Use the four-coordinate formula with both extra coordinates zero. -/
theorem circle_support (a b r : Rat) (hr : 0 < r) (hs : r*r < a*a+b*b) :
    ∃ x y : Rat, x*x+y*y = 1 ∧ r < a*x+b*y := by
  obtain ⟨x,y,z,w,hn,hd,hz,hw⟩ := sphere_support a b 0 0 r hr (by grind)
  have z0 := hz rfl
  have w0 := hw rfl
  exact ⟨x,y,by grind,by grind⟩

open Universe.VisibilityOptimum

/-- Strict lower cut of the complex squared trace-norm bound, without roots. -/
def Below (G : Matrix 2) (q : Rat) : Prop :=
  q < frobenius G ∨ (q-frobenius G)*(q-frobenius G) < 4*detNorm G

/-- Choose a rational unit phase with a sufficiently high determinant projection. -/
theorem phase_for (G : Matrix 2) (q : Rat) (h : Below G q) :
    ∃ ω : Gauss, normSq ω = 1 ∧ q < frobenius G+2*(ω*det G).re := by
  by_cases hq : q < frobenius G
  · by_cases hp : 0 ≤ (det G).re
    · exact ⟨1,by decide +kernel,by rw [Gauss.one_mul]; grind⟩
    · refine ⟨-1,by decide +kernel,?_⟩
      simp only [Gauss.re_mul]
      change q < frobenius G+2*((-1 : Rat)*(det G).re-0*(det G).im)
      grind
  · have hD : (q-frobenius G)*(q-frobenius G) < 4*detNorm G :=
      h.resolve_left hq
    let k := (q-frobenius G)/2
    obtain ⟨r, hr, hkr, hrD⟩ := square_between (k*k) (detNorm G) (sq_nonneg k) (by dsimp [k]; grind)
    have hlt : k < r := by
      apply Classical.byContradiction
      intro hn
      have h := Rat.mul_nonneg (show 0 ≤ k-r by grind) (show 0 ≤ k+r by grind)
      grind
    obtain ⟨x,y,hu,hd⟩ := circle_support (det G).re (-(det G).im) r hr
      (by unfold detNorm normSq at hrD; grind)
    refine ⟨⟨x,y⟩,hu,?_⟩
    change q < frobenius G+2*(x*(det G).re-y*(det G).im)
    dsimp [k] at hlt
    grind

/-- A unitary with specified unit first column and rational unit determinant. -/
def complete (ω x y : Gauss) : Matrix 2 := fun i j =>
  if j = 0 then (if i = 0 then x else y)
  else (if i = 0 then -(ω*y.conj) else ω*x.conj)

theorem complete_unitary (ω x y : Gauss) (hω : normSq ω = 1)
    (hxy : normSq x + normSq y = 1) :
    Unitary (act (complete ω x y)) := by
  apply unitary_of_columns
  constructor
  · exact hxy
  · change normSq (-(ω*y.conj)) + normSq (ω*x.conj) = 1
    unfold normSq at *
    simp [Gauss.conj]
    grind
  · change x.conj * (-(ω*y.conj)) + y.conj*(ω*x.conj) = 0
    ext <;> simp [Gauss.conj] <;> grind

def firstA (G : Matrix 2) (ω : Gauss) := (G 0 0).conj + ω*G 1 1
def firstB (G : Matrix 2) (ω : Gauss) := (G 1 0).conj - ω*G 0 1

theorem first_norm (G : Matrix 2) (ω : Gauss) (hω : normSq ω = 1) :
    normSq (firstA G ω)+normSq (firstB G ω) = frobenius G+2*(ω*det G).re := by
  unfold firstA firstB frobenius det
  generalize G 0 0 = a, G 0 1 = b, G 1 0 = c, G 1 1 = d
  simp [normSq, Gauss.conj] at *
  grind

/-- The real part of the trace functional at fixed determinant is a
real four-coordinate inner product against the cofactor column. -/
theorem projection (G : Matrix 2) (ω x y : Gauss) :
    (pair (complete ω x y) G).re =
      (x*(firstA G ω).conj + y*(firstB G ω).conj).re := by
  change (x*G 0 0 + (-(ω*y.conj)*G 0 1+0) +
    (y*G 1 0+(ω*x.conj*G 1 1+0)+0)).re = _
  unfold firstA firstB
  generalize G 0 0 = a, G 0 1 = b, G 1 0 = c, G 1 1 = d
  simp [Gauss.conj]
  grind

/-- Every strictly suboptimal rational threshold is exceeded by an exactly
unitary Gaussian-rational gate, including both arithmetic obstructions. -/
theorem beat (G : Matrix 2) (q : Rat) (h : Below G q) :
    ∃ W, Unitary (act W) ∧ q < visibilitySq W G := by
  by_cases qneg : q < 0
  · refine ⟨complete 1 1 0,complete_unitary _ _ _ (by decide +kernel) (by decide +kernel),?_⟩
    have := normSq_nonneg (pair (complete 1 1 0) G)
    unfold visibilitySq; grind
  · obtain ⟨ω,hω,hq⟩ := phase_for G q h
    let a := firstA G ω
    let b := firstB G ω
    have hn := first_norm G ω hω
    obtain ⟨r,hr,hqr,hrH⟩ := square_between q (normSq a+normSq b) (by grind) (by
      change q < normSq (firstA G ω)+normSq (firstB G ω)
      rw [hn]; exact hq)
    obtain ⟨x,y,z,w,hu,hd,_,_⟩ := sphere_support a.re a.im b.re b.im r hr (by
      unfold normSq at hrH; grind)
    let X : Gauss := ⟨x,y⟩
    let Y : Gauss := ⟨z,w⟩
    let W := complete ω X Y
    have unit : Unitary (act W) := complete_unitary _ _ _ hω (by
      change x*x+y*y+(z*z+w*w) = 1; grind)
    refine ⟨W,unit,?_⟩
    have pr := projection G ω X Y
    change (pair W G).re = (X*a.conj+Y*b.conj).re at pr
    have pr' : (pair W G).re = a.re*x+a.im*y+b.re*z+b.im*w := by
      rw [pr]; simp [X,Y,Gauss.conj]; grind
    have p := Rat.mul_pos (show 0 < (pair W G).re-r by grind)
      (show 0 < (pair W G).re+r by grind)
    have im := sq_nonneg (pair W G).im
    unfold visibilitySq normSq
    grind

/-- Exact rational cut equivalence, not just an upper estimate. -/
theorem cut (G : Matrix 2) (q : Rat) :
    Below G q ↔ ∃ W, Unitary (act W) ∧ q < visibilitySq W G := by
  constructor
  · exact beat G q
  · rintro ⟨W,hW,hq⟩
    by_cases h : q < frobenius G
    · exact Or.inl h
    · right
      rcases upper W G hW with hu | hu
      · grind
      · have d := Rat.mul_pos (show 0 < visibilitySq W G-q by grind)
          (show 0 < visibilitySq W G+q-2*frobenius G by grind)
        grind

/-- If there is a rational maximum it must attain the complex bound;
the arithmetic criterion is necessary even for *any* rational maximum. -/
theorem maximum_iff (G : Matrix 2) :
    (∃ W, Unitary (act W) ∧ ∀ U, Unitary (act U) →
      visibilitySq U G ≤ visibilitySq W G) ↔
    ∃ δ : Rat, 0 ≤ δ ∧ δ*δ = detNorm G ∧ ∃ c : Gauss, normSq c = frobenius G+2*δ := by
  constructor
  · rintro ⟨W,hW,hmax⟩
    have nb : ¬ Below G (visibilitySq W G) := by
      intro h
      obtain ⟨U,hU,hlt⟩ := beat G _ h
      have := hmax U hU
      grind
    unfold Below at nb
    have hF : frobenius G ≤ visibilitySq W G := by grind
    have hD : 4*detNorm G ≤ (visibilitySq W G-frobenius G)*(visibilitySq W G-frobenius G) := by grind
    have hDn : 0 ≤ detNorm G := normSq_nonneg _
    have eq : (visibilitySq W G-frobenius G)*(visibilitySq W G-frobenius G) = 4*detNorm G := by
      rcases upper W G hW with h | h
      · rw [Rat.le_antisymm h hF] at hD ⊢
        have hz : frobenius G-frobenius G = 0 := by grind
        rw [hz] at hD ⊢
        grind
      · exact Rat.le_antisymm h hD
    exact (criterion G).1 ⟨W,hW,hF,eq⟩
  · rintro ⟨δ,hp,hδ,c,hc⟩
    obtain ⟨⟨W,hW,he⟩,hmax⟩ := maximum G δ c hp hδ hc
    exact ⟨W,hW,fun U hU => by rw [he]; exact hmax U hU⟩

/-- Failure of either arithmetic requirement rules out a maximum anywhere
below the cut, not only attainment of the complex bound. -/
theorem no_maximum (G : Matrix 2)
    (h : ¬ ∃ δ : Rat, 0 ≤ δ ∧ δ*δ = detNorm G ∧ ∃ c : Gauss, normSq c = frobenius G+2*δ) :
    ∀ W, Unitary (act W) → ∃ U, Unitary (act U) ∧ visibilitySq W G < visibilitySq U G := by
  intro W hW
  apply Classical.byContradiction
  intro hn
  apply h
  apply (maximum_iff G).1
  refine ⟨W,hW,?_⟩
  intro U hU
  by_cases le : visibilitySq U G ≤ visibilitySq W G
  · exact le
  · exact False.elim (hn ⟨U,hU,by grind⟩)

/-- The exact cut applies directly to two actual branches of every hidden dimension. -/
theorem branches_cut {m : Nat} (u v : Fin m → Col 2) (q : Rat) :
    Below (cross (branches u v)) q ↔
      ∃ W, Unitary (act W) ∧ q < normSq (signal u (act W ∘ v)) := by
  rw [cut]
  simp only [branches_visibility]

end Universe.RationalCut
