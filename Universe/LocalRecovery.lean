/-
Recupero locale con ampiezze complesse arbitrarie.

Il ramo `u` e il ramo `v` vivono su `k` qubit accessibili e su un resto
inaccessibile. `Vec k` scrive ogni ramo come albero binario sui qubit
accessibili, con alle foglie le componenti del resto. Ogni segnale
`⟨u|W v⟩` di un operatore `W` sui qubit accessibili dipende solo dalla
matrice di Gram `G a a' = ⟨u_a, v_a'⟩`, scritta a blocchi in `Mat k`.

Le stringhe di Pauli su `k` qubit sono una base ortogonale: la somma dei
`|segnale|²` su tutte le `4^k` stringhe vale `2^k Σ |G|²` (`parseval`).
Ne seguono il criterio esatto, anche con interferenza distruttiva, e una
stringa che realizza almeno la media. `Y` indica qui `XZ`, cioè `−iY`.
-/
import Universe.Ring

namespace Universe.LocalRecovery

open Universe.Ring Universe.Ring.Gauss

/-- Matrice `2^k × 2^k` a blocchi `[[a, b], [c, d]]` sul primo qubit. -/
inductive Mat : Nat → Type
  | leaf : Gauss → Mat 0
  | block {k : Nat} : Mat k → Mat k → Mat k → Mat k → Mat (k + 1)

inductive Letter
  | I | X | Y | Z
  deriving DecidableEq, Repr

/-- Segnale `Σ P_{aa'} G_{aa'}` della stringa `p`; la lista vuota è l'identità. -/
def sig : {k : Nat} → List Letter → Mat k → Gauss
  | _, _, .leaf g => g
  | _, [], .block a _ _ d => sig [] a + sig [] d
  | _, .I :: p, .block a _ _ d => sig p a + sig p d
  | _, .Z :: p, .block a _ _ d => sig p a - sig p d
  | _, .X :: p, .block _ b c _ => sig p b + sig p c
  | _, .Y :: p, .block _ b c _ => sig p c - sig p b

def normSq (z : Gauss) : Rat := z.re * z.re + z.im * z.im

/-- `Σ |G_{aa'}|²`. Per una matrice di Gram è `Tr(ρ_u ρ_v)` sul resto. -/
def weight : {k : Nat} → Mat k → Rat
  | _, .leaf g => normSq g
  | _, .block a b c d => weight a + weight b + weight c + weight d

/-- Tutte le entrate sono nulle: il resto distingue i rami senza errore. -/
def blind : {k : Nat} → Mat k → Prop
  | _, .leaf g => g = 0
  | _, .block a b c d => blind a ∧ blind b ∧ blind c ∧ blind d

/-- Somma di `f` sulle `4^k` stringhe di lunghezza `k`. -/
def total : Nat → (List Letter → Rat) → Rat
  | 0, f => f []
  | k + 1, f => total k fun p => f (.I :: p) + f (.X :: p) + f (.Y :: p) + f (.Z :: p)

theorem total_add (k : Nat) (f g : List Letter → Rat) :
    total k (fun p => f p + g p) = total k f + total k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [total]
    rw [← ih]
    congr 1
    funext p
    grind

theorem total_mul (k : Nat) (c : Rat) (f : List Letter → Rat) :
    total k (fun p => c * f p) = c * total k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [total]
    rw [← ih]
    congr 1
    funext p
    grind

theorem total_zero (k : Nat) (f : List Letter → Rat) (h : ∀ p, p.length = k → f p = 0) :
    total k f = 0 := by
  induction k generalizing f with
  | zero => exact h [] rfl
  | succ k ih =>
    apply ih
    intro p hp
    have a := h (.I :: p) (by simp [hp]); have b := h (.X :: p) (by simp [hp])
    have c := h (.Y :: p) (by simp [hp]); have d := h (.Z :: p) (by simp [hp])
    simp only [a, b, c, d]
    grind

/-- Il massimo supera la media: qualche stringa porta almeno `total / 4^k`. -/
theorem total_le (k : Nat) (f : List Letter → Rat) :
    ∃ p, p.length = k ∧ total k f ≤ 4 ^ k * f p := by
  induction k generalizing f with
  | zero => exact ⟨[], rfl, by simp [total]⟩
  | succ k ih =>
    obtain ⟨p, hp, le⟩ := ih fun p => f (.I :: p) + f (.X :: p) + f (.Y :: p) + f (.Z :: p)
    have pos : (0 : Rat) ≤ 4 ^ k := Rat.pow_nonneg (by decide)
    have best : ∃ l, f (.I :: p) + f (.X :: p) + f (.Y :: p) + f (.Z :: p) ≤ 4 * f (l :: p) := by
      by_cases a : f (.X :: p) ≤ f (.I :: p) ∧ f (.Y :: p) ≤ f (.I :: p) ∧ f (.Z :: p) ≤ f (.I :: p)
      · exact ⟨.I, by grind⟩
      by_cases b : f (.Y :: p) ≤ f (.X :: p) ∧ f (.Z :: p) ≤ f (.X :: p)
      · exact ⟨.X, by grind⟩
      by_cases c : f (.Z :: p) ≤ f (.Y :: p)
      · exact ⟨.Y, by grind⟩
      · exact ⟨.Z, by grind⟩
    obtain ⟨l, hl⟩ := best
    refine ⟨l :: p, by simp [hp], ?_⟩
    have := Rat.mul_le_mul_of_nonneg_left hl pos
    simp only [total]
    rw [Rat.pow_succ]
    grind

theorem zero_add_zero : (0 : Gauss) + 0 = 0 := by ext <;> simp <;> grind

theorem zero_sub_zero : (0 : Gauss) - 0 = 0 := by ext <;> simp <;> grind

theorem normSq_zero : normSq 0 = 0 := by simp [normSq]; grind

theorem normSq_nonneg (z : Gauss) : 0 ≤ normSq z := by
  have sq (x : Rat) : 0 ≤ x * x := by
    rcases (Rat.le_total : (0 : Rat) ≤ x ∨ x ≤ 0) with h | h
    · exact Rat.mul_nonneg h h
    · have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ -x) (by grind : (0 : Rat) ≤ -x)
      grind
  exact Rat.add_nonneg (sq _) (sq _)

theorem normSq_eq_zero {z : Gauss} (h : normSq z = 0) : z = 0 := by
  have sq (x : Rat) : 0 ≤ x * x := by
    rcases (Rat.le_total : (0 : Rat) ≤ x ∨ x ≤ 0) with h | h
    · exact Rat.mul_nonneg h h
    · have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ -x) (by grind : (0 : Rat) ≤ -x)
      grind
  have zero (x : Rat) (hx : x * x = 0) : x = 0 := by
    rcases Rat.mul_eq_zero.mp hx with h | h <;> exact h
  unfold normSq at h
  have hr : z.re * z.re = 0 := Rat.le_antisymm (by grind [sq z.im]) (sq _)
  have hi : z.im * z.im = 0 := Rat.le_antisymm (by grind [sq z.re]) (sq _)
  exact Gauss.ext (zero _ hr) (zero _ hi)

theorem normSq_mul (z w : Gauss) : normSq (z * w) = normSq z * normSq w := by
  simp only [normSq, re_mul, im_mul]
  grind

/-- `|a + b|² + |a − b|² = 2|a|² + 2|b|²`. -/
theorem parallelogram (a b : Gauss) :
    normSq (a + b) + normSq (a - b) = 2 * normSq a + 2 * normSq b := by
  simp only [normSq, re_add, im_add, re_sub, im_sub]
  grind

theorem weight_nonneg {k : Nat} (G : Mat k) : 0 ≤ weight G := by
  induction G with
  | leaf g => exact normSq_nonneg g
  | block a b c d ha hb hc hd =>
    exact Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg ha hb) hc) hd

theorem weight_eq_zero {k : Nat} {G : Mat k} (h : weight G = 0) : blind G := by
  induction G with
  | leaf g => exact normSq_eq_zero h
  | block a b c d ha hb hc hd =>
    simp only [weight] at h
    have := weight_nonneg a; have := weight_nonneg b
    have := weight_nonneg c; have := weight_nonneg d
    exact ⟨ha (by grind), hb (by grind), hc (by grind), hd (by grind)⟩

/-- Le `4^k` stringhe di Pauli sono una base ortogonale degli operatori. -/
theorem parseval {k : Nat} (G : Mat k) :
    total k (fun p => normSq (sig p G)) = 2 ^ k * weight G := by
  induction G with
  | leaf g => simp [total, sig, weight]
  | @block k a b c d ha hb hc hd =>
    have step : (fun p => normSq (sig (.I :: p) (.block a b c d))
        + normSq (sig (.X :: p) (.block a b c d))
        + normSq (sig (.Y :: p) (.block a b c d))
        + normSq (sig (.Z :: p) (.block a b c d))) =
        fun p => 2 * normSq (sig p a) + 2 * normSq (sig p b)
          + 2 * normSq (sig p c) + 2 * normSq (sig p d) := by
      funext p
      have h1 := parallelogram (sig p a) (sig p d)
      have h2 := parallelogram (sig p c) (sig p b)
      have h3 : normSq (sig p b + sig p c) = normSq (sig p c + sig p b) := by
        simp only [normSq, re_add, im_add]; grind
      simp only [sig]
      grind
    simp only [total]
    rw [step, total_add, total_add, total_add, total_mul, total_mul, total_mul, total_mul,
      ha, hb, hc, hd, Rat.pow_succ, weight]
    grind

/-- Se il resto è un registro perfetto, nessuna stringa produce segnale. -/
theorem sig_blind {k : Nat} {G : Mat k} (h : blind G) (p : List Letter) : sig p G = 0 := by
  induction G generalizing p with
  | leaf g => exact h
  | block a b c d ha hb hc hd =>
    obtain ⟨za, zb, zc, zd⟩ := h
    have e := zero_add_zero
    have f := zero_sub_zero
    cases p with
    | nil => simp only [sig, ha za, hd zd, e]
    | cons l p =>
      cases l <;> simp only [sig, ha za p, hb zb p, hc zc p, hd zd p, e, f]

/-- Criterio esatto: qualche stringa di Pauli dà segnale se e solo se il resto non è perfetto. -/
theorem pauli_iff {k : Nat} (G : Mat k) :
    (∃ p, p.length = k ∧ sig p G ≠ 0) ↔ ¬ blind G := by
  constructor
  · rintro ⟨p, _, ne⟩ b
    exact ne (sig_blind b p)
  · intro nb
    apply Classical.byContradiction
    intro none
    apply nb
    apply weight_eq_zero
    have z := total_zero k (fun p => normSq (sig p G)) fun p hp => by
      have : sig p G = 0 := Classical.byContradiction fun ne => none ⟨p, hp, ne⟩
      rw [this, normSq_zero]
    rw [parseval] at z
    have : (0 : Rat) < 2 ^ k := Rat.pow_pos (by decide)
    rcases Rat.mul_eq_zero.mp z with h | h
    · grind
    · exact h

theorem four_pow (k : Nat) : (4 : Rat) ^ k = 2 ^ k * 2 ^ k := by
  induction k with
  | zero => simp [Rat.pow_zero]
  | succ k ih => simp only [Rat.pow_succ, ih]; grind

/-- La stringa migliore porta almeno `Σ|G|² / 2^k`: `2^k |segnale|² ≥ Σ|G|²`. -/
theorem best_string {k : Nat} (G : Mat k) :
    ∃ p, p.length = k ∧ weight G ≤ 2 ^ k * normSq (sig p G) := by
  obtain ⟨p, hp, le⟩ := total_le k fun p => normSq (sig p G)
  refine ⟨p, hp, ?_⟩
  rw [parseval] at le
  have pos : (0 : Rat) < 2 ^ k := Rat.pow_pos (by decide)
  have four := four_pow k
  rw [four, Rat.mul_assoc] at le
  exact Rat.le_of_mul_le_mul_left le pos

/-- Con guadagno non nullo la moltiplicazione è iniettiva su `ℚ(i)`. -/
theorem injective_of_ne {g : Gauss} (h : g ≠ 0) : Function.Injective (g * ·) := by
  intro z w e
  have d : g * (z - w) = 0 := by
    have := congrArg re e; have := congrArg im e
    ext <;> simp at * <;> grind
  have n := congrArg normSq d
  rw [normSq_mul] at n
  rw [normSq_zero] at n
  rcases Rat.mul_eq_zero.mp n with n | n
  · exact absurd (normSq_eq_zero n) h
  · have q := normSq_eq_zero n
    have := congrArg re q; have := congrArg im q
    ext <;> simp at * <;> grind

/-- Fase identificabile con una porta di Pauli controllata se e solo se il resto non è perfetto. -/
theorem identification_iff {k : Nat} (G : Mat k) :
    (∃ p, p.length = k ∧ Function.Injective (sig p G * ·)) ↔ ¬ blind G := by
  rw [← pauli_iff]
  constructor
  · rintro ⟨p, hp, inj⟩
    refine ⟨p, hp, fun z => ?_⟩
    have : sig p G * 0 = sig p G * 1 := by rw [z]; ext <;> simp <;> grind
    exact absurd (inj this) (by decide)
  · rintro ⟨p, hp, ne⟩
    exact ⟨p, hp, injective_of_ne ne⟩

/-! Operatori arbitrari sui qubit accessibili. -/

/-- `Σ W_{aa'} G_{aa'}`, il segnale `⟨u|W v⟩` di un operatore qualsiasi. -/
def pair : {k : Nat} → Mat k → Mat k → Gauss
  | _, .leaf w, .leaf g => w * g
  | _, .block w x y z, .block a b c d => pair w a + pair x b + pair y c + pair z d

/-- Nessun operatore sui siti accessibili, unitario o no, vede un resto perfetto. -/
theorem pair_blind {k : Nat} (W : Mat k) {G : Mat k} (h : blind G) : pair W G = 0 := by
  induction W with
  | leaf w => cases G with | leaf g => simp only [pair, show g = 0 from h]; ext <;> simp <;> grind
  | block w x y z hw hx hy hz =>
    cases G with
    | block a b c d =>
      obtain ⟨za, zb, zc, zd⟩ := h
      simp only [pair, hw za, hx zb, hy zc, hz zd]
      ext <;> simp <;> grind

def scale (s : Gauss) : {k : Nat} → Mat k → Mat k
  | _, .leaf w => .leaf (s * w)
  | _, .block w x y z => .block (scale s w) (scale s x) (scale s y) (scale s z)

def zero : (k : Nat) → Mat k
  | 0 => .leaf 0
  | k + 1 => .block (zero k) (zero k) (zero k) (zero k)

/-- La matrice della stringa `p`, con l'identità sui qubit che la lista non nomina. -/
def pauli : (k : Nat) → List Letter → Mat k
  | 0, _ => .leaf 1
  | k + 1, [] => .block (pauli k []) (zero k) (zero k) (pauli k [])
  | k + 1, .I :: p => .block (pauli k p) (zero k) (zero k) (pauli k p)
  | k + 1, .Z :: p => .block (pauli k p) (zero k) (zero k) (scale (-1) (pauli k p))
  | k + 1, .X :: p => .block (zero k) (pauli k p) (pauli k p) (zero k)
  | k + 1, .Y :: p => .block (zero k) (scale (-1) (pauli k p)) (pauli k p) (zero k)

theorem pair_zero {k : Nat} (G : Mat k) : pair (zero k) G = 0 := by
  induction G with
  | leaf g => ext <;> simp [pair, zero] <;> grind
  | block a b c d ha hb hc hd => simp only [zero, pair, ha, hb, hc, hd]; ext <;> simp <;> grind

theorem pair_scale {k : Nat} (s : Gauss) (W G : Mat k) :
    pair (scale s W) G = s * pair W G := by
  induction W with
  | leaf w => cases G with | leaf g => simp only [scale, pair]; ext <;> simp <;> grind
  | block w x y z hw hx hy hz =>
    cases G with
    | block a b c d =>
      simp only [scale, pair, hw, hx, hy, hz]
      ext <;> simp <;> grind

theorem sig_pair {k : Nat} (p : List Letter) (G : Mat k) : sig p G = pair (pauli k p) G := by
  induction G generalizing p with
  | leaf g => ext <;> simp [sig, pauli, pair] <;> grind
  | @block k a b c d ha hb hc hd =>
    cases p with
    | nil =>
      simp only [sig, pauli, pair, pair_zero, ← ha, ← hd]
      ext <;> simp <;> grind
    | cons l p =>
      cases l <;> simp only [sig, pauli, pair, pair_zero, pair_scale, ← ha, ← hb, ← hc, ← hd] <;>
        ext <;> simp <;> grind

/-- Criterio per operatori qualsiasi: basta una stringa di Pauli, che è unitaria. -/
theorem recovery_iff {k : Nat} (G : Mat k) :
    (∃ W, pair W G ≠ 0) ↔ ¬ blind G := by
  constructor
  · rintro ⟨W, ne⟩ b
    exact ne (pair_blind W b)
  · intro nb
    obtain ⟨p, _, ne⟩ := (pauli_iff G).mpr nb
    exact ⟨pauli k p, by rw [← sig_pair]; exact ne⟩

/-! Dagli stati alla matrice di Gram. -/

/-- Ramo su `k` qubit accessibili; alle foglie le ampiezze del resto. -/
inductive Vec : Nat → Type
  | leaf : List Gauss → Vec 0
  | pair {k : Nat} : Vec k → Vec k → Vec (k + 1)

/-- `Σ conj(x_i) y_i`. -/
def dot : List Gauss → List Gauss → Gauss
  | x :: xs, y :: ys => conj x * y + dot xs ys
  | _, _ => 0

def ip : {k : Nat} → Vec k → Vec k → Gauss
  | _, .leaf x, .leaf y => dot x y
  | _, .pair u0 u1, .pair v0 v1 => ip u0 v0 + ip u1 v1

def gram : {k : Nat} → Vec k → Vec k → Mat k
  | _, .leaf x, .leaf y => .leaf (dot x y)
  | _, .pair u0 u1, .pair v0 v1 =>
    .block (gram u0 v0) (gram u0 v1) (gram u1 v0) (gram u1 v1)

def neg : {k : Nat} → Vec k → Vec k
  | _, .leaf x => .leaf (x.map (- ·))
  | _, .pair v0 v1 => .pair (neg v0) (neg v1)

/-- La stringa `p` sui qubit accessibili, identità sul resto. -/
def act : {k : Nat} → List Letter → Vec k → Vec k
  | _, _, .leaf x => .leaf x
  | _, [], .pair v0 v1 => .pair (act [] v0) (act [] v1)
  | _, .I :: p, .pair v0 v1 => .pair (act p v0) (act p v1)
  | _, .Z :: p, .pair v0 v1 => .pair (act p v0) (neg (act p v1))
  | _, .X :: p, .pair v0 v1 => .pair (act p v1) (act p v0)
  | _, .Y :: p, .pair v0 v1 => .pair (neg (act p v1)) (act p v0)

theorem dot_neg (x y : List Gauss) : dot x (y.map (- ·)) = - dot x y := by
  induction x generalizing y with
  | nil => cases y <;> ext <;> simp [dot] <;> grind
  | cons a x ih =>
    cases y with
    | nil => ext <;> simp [dot] <;> grind
    | cons b y =>
      simp only [List.map_cons, dot, ih]
      ext <;> simp [conj] <;> grind

theorem ip_neg {k : Nat} (u v : Vec k) : ip u (neg v) = - ip u v := by
  induction u with
  | leaf x => cases v with | leaf y => exact dot_neg x y
  | pair u0 u1 h0 h1 =>
    cases v with
    | pair v0 v1 => simp only [neg, ip, h0, h1]; ext <;> simp <;> grind

/-- Il segnale dello stato è il segnale della sua matrice di Gram. -/
theorem signal {k : Nat} (p : List Letter) (u v : Vec k) :
    ip u (act p v) = sig p (gram u v) := by
  induction u generalizing p with
  | leaf x => cases v with | leaf y => rfl
  | pair u0 u1 h0 h1 =>
    cases v with
    | pair v0 v1 =>
      cases p with
      | nil => simp only [act, ip, gram, sig, h0, h1]
      | cons l p =>
        cases l <;> simp only [act, ip, gram, sig, ip_neg, h0, h1] <;> ext <;> simp <;> grind

/-- Il criterio sugli stati: qualche stringa sui siti accessibili dà `⟨u|P v⟩ ≠ 0`
se e solo se le componenti inaccessibili dei due rami non sono tutte ortogonali. -/
theorem state_iff {k : Nat} (u v : Vec k) :
    (∃ p, p.length = k ∧ ip u (act p v) ≠ 0) ↔ ¬ blind (gram u v) := by
  simp only [signal]
  exact pauli_iff _

/-! Interferenza distruttiva: la parità con segno di `RecordReversal`.
Il primo registro è accessibile, il secondo no. I flip `I` e `X` si
cancellano, la stringa `Y = XZ` no. -/

def parity : Vec 1 := .pair (.leaf [1, 0]) (.leaf [0, 1])
def signedParity : Vec 1 := .pair (.leaf [0, 1]) (.leaf [-1, 0])

theorem flips_cancel :
    sig [.I] (gram parity signedParity) = 0 ∧ sig [.X] (gram parity signedParity) = 0 := by
  constructor <;> ext <;> simp [sig, gram, parity, signedParity, dot, conj] <;> grind

theorem phase_flip_survives : sig [.Y] (gram parity signedParity) = 2 := by
  ext <;> simp [sig, gram, parity, signedParity, dot, conj] <;> grind

end Universe.LocalRecovery
