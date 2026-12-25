/-
Il teorema dei quattro quadrati di Lagrange, senza dipendenze.

Ogni naturale è somma di quattro quadrati interi (`lagrange`). La prova è la
discesa classica, scritta senza la nozione di primo: un numero con un divisore
proprio si riduce ai due fattori con l'identità di Eulero
(`Universe.StateRealization.euler`); un numero dispari senza divisori propri ha
un multiplo piccolo della forma `x² + y² + 1`, per il principio dei cassetti
(`pigeon`); da un multiplo `m N` si scende a un multiplo più piccolo con i
residui bilanciati (`descend`, `descent`).

Ne segue che ogni razionale non negativo è somma di quattro quadrati razionali
(`rational_iff`) e che l'ipotesi di `Universe.StateRealization.lagrange_iff` è
soddisfatta: le leggi realizzabili con un bit ancillare sono esattamente quelle
a masse non negative (`realizable_iff`).
-/
import Universe.StateRealization

namespace Universe.FourSquares

open Universe.Ring Universe.StateRealization

/-- Somma di quattro quadrati interi. -/
def Four (n : Int) : Prop :=
  ∃ a b c d : Int, a * a + b * b + c * c + d * d = n

/-- Il prodotto di due somme di quattro quadrati lo è, per l'identità di Eulero. -/
theorem four_mul {m n : Int} (hm : Four m) (hn : Four n) : Four (m * n) := by
  obtain ⟨a, b, c, d, rfl⟩ := hm
  obtain ⟨e, f, g, h, rfl⟩ := hn
  exact ⟨_, _, _, _, (euler a b c d e f g h).symm⟩

/-- Principio dei cassetti: `n + 1` valori sotto `n` hanno una ripetizione. -/
theorem pigeon (n : Nat) : ∀ f : Nat → Nat, (∀ i, i ≤ n → f i < n) →
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  induction n with
  | zero => intro f h; exact absurd (h 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | succ n ih =>
    intro f h
    by_cases hk : ∃ k, k ≤ n + 1 ∧ f k = n
    · obtain ⟨k, hkn, hkf⟩ := hk
      by_cases hs : ∃ l, l ≤ n + 1 ∧ l ≠ k ∧ f l = n
      · obtain ⟨l, hln, hlk, hlf⟩ := hs
        rcases Nat.lt_or_gt_of_ne hlk with q | q
        · exact ⟨l, k, q, hkn, by omega⟩
        · exact ⟨k, l, q, hln, by omega⟩
      · let s : Nat → Nat := fun i => if i < k then i else i + 1
        have hs' : ∀ i, i ≤ n → f (s i) < n := by
          intro i hi
          have h1 : s i ≤ n + 1 := by simp only [s]; split <;> omega
          have h2 : s i ≠ k := by simp only [s]; split <;> omega
          have h3 := h (s i) h1
          have h4 : f (s i) ≠ n := fun e => hs ⟨s i, h1, h2, e⟩
          omega
        obtain ⟨i, j, hij, hj, e⟩ := ih (fun i => f (s i)) hs'
        refine ⟨s i, s j, ?_, ?_, e⟩
        · simp only [s]; split <;> split <;> omega
        · simp only [s]; split <;> omega
    · have h' : ∀ i, i ≤ n → f i < n := by
        intro i hi
        have h3 := h i (by omega)
        have h4 : f i ≠ n := fun e => hk ⟨i, by omega, e⟩
        omega
      obtain ⟨i, j, hij, hj, e⟩ := ih f h'
      exact ⟨i, j, hij, by omega, e⟩

private theorem residue (a M : Int) (hM : 0 < M) :
    ∃ r q : Int, a = r + M * q ∧ -M ≤ 2 * r ∧ 2 * r ≤ M := by
  have e := Int.emod_add_mul_ediv a M
  have h0 := Int.emod_nonneg a (Int.ne_of_gt hM)
  have h1 := Int.emod_lt_of_pos a hM
  by_cases h : 2 * (a % M) ≤ M
  · exact ⟨a % M, a / M, by grind, by grind, h⟩
  · exact ⟨a % M - M, a / M + 1, by grind, by grind, by grind⟩

private theorem square_le (r M : Int) (h1 : -M ≤ 2 * r) (h2 : 2 * r ≤ M) :
    4 * (r * r) ≤ M * M := by
  have := Int.mul_nonneg (show 0 ≤ M - 2 * r by omega) (show 0 ≤ M + 2 * r by omega)
  grind

private theorem self_nonneg (r : Int) : 0 ≤ r * r := by
  rcases Int.le_total 0 r with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (show 0 ≤ -r by omega) (show 0 ≤ -r by omega)
    grind

private theorem self_zero {r : Int} (h : r * r = 0) : r = 0 := by
  rcases Int.mul_eq_zero.mp h with q | q <;> exact q

private theorem half (r M : Int) (h : 4 * (r * r) = M * M) : ∃ k, 2 * r = M * k := by
  have e : (2 * r - M) * (2 * r + M) = 0 := by grind
  rcases Int.mul_eq_zero.mp e with q | q
  · exact ⟨1, by omega⟩
  · exact ⟨-1, by omega⟩

/-- Passo della discesa: da un multiplo `M N` somma di quattro quadrati si
scende a un multiplo `r N` con `0 < r < M`, oppure `M` divide `N`. -/
theorem descend (M N : Int) (hM : 0 < M) (h : Four (M * N)) :
    (∃ r, 0 < r ∧ r < M ∧ Four (r * N)) ∨ M ∣ N := by
  obtain ⟨a, b, c, d, h⟩ := h
  obtain ⟨a', α, rfl, la, ua⟩ := residue a M hM
  obtain ⟨b', β, rfl, lb, ub⟩ := residue b M hM
  obtain ⟨c', γ, rfl, lc, uc⟩ := residue c M hM
  obtain ⟨d', δ, rfl, ld, ud⟩ := residue d M hM
  have qa := square_le a' M la ua
  have qb := square_le b' M lb ub
  have qc := square_le c' M lc uc
  have qd := square_le d' M ld ud
  have na := self_nonneg a'
  have nb := self_nonneg b'
  have nc := self_nonneg c'
  have nd := self_nonneg d'
  let r := N - 2 * (a' * α + b' * β + c' * γ + d' * δ) - M * (α * α + β * β + γ * γ + δ * δ)
  have hr : N = r + 2 * (a' * α + b' * β + c' * γ + d' * δ) +
      M * (α * α + β * β + γ * γ + δ * δ) := by grind
  have hs : a' * a' + b' * b' + c' * c' + d' * d' = M * r := by grind
  have r0 : 0 ≤ r := by
    refine Int.le_of_mul_le_mul_left (a := M) ?_ hM
    rw [Int.mul_zero, ← hs]; omega
  have r1 : r ≤ M := by
    have : M * (4 * r) ≤ M * (4 * M) := by grind
    have := Int.le_of_mul_le_mul_left this hM
    omega
  by_cases z : r = 0
  · right
    rw [z, Int.mul_zero] at hs
    have ea : a' = 0 := self_zero (by omega)
    have eb : b' = 0 := self_zero (by omega)
    have ec : c' = 0 := self_zero (by omega)
    have ed : d' = 0 := self_zero (by omega)
    exact ⟨α * α + β * β + γ * γ + δ * δ, by rw [hr, z, ea, eb, ec, ed]; grind⟩
  by_cases t : r = M
  · right
    rw [t] at hs
    obtain ⟨ka, ea⟩ := half a' M (by omega)
    obtain ⟨kb, eb⟩ := half b' M (by omega)
    obtain ⟨kc, ec⟩ := half c' M (by omega)
    obtain ⟨kd, ed⟩ := half d' M (by omega)
    exact ⟨1 + ka * α + kb * β + kc * γ + kd * δ + (α * α + β * β + γ * γ + δ * δ),
      by rw [hr, t]; grind⟩
  left
  refine ⟨r, by omega, by omega, ?_⟩
  refine ⟨r + (a' * α + b' * β + c' * γ + d' * δ), a' * β - b' * α + c' * δ - d' * γ,
    a' * γ - b' * δ - c' * α + d' * β, a' * δ + b' * γ - c' * β - d' * α, ?_⟩
  have key : M * M * ((r + (a' * α + b' * β + c' * γ + d' * δ)) *
      (r + (a' * α + b' * β + c' * γ + d' * δ)) +
      (a' * β - b' * α + c' * δ - d' * γ) * (a' * β - b' * α + c' * δ - d' * γ) +
      (a' * γ - b' * δ - c' * α + d' * β) * (a' * γ - b' * δ - c' * α + d' * β) +
      (a' * δ + b' * γ - c' * β - d' * α) * (a' * δ + b' * γ - c' * β - d' * α) - r * N) = 0 := by
    grind
  rcases Int.mul_eq_zero.mp key with q | q
  · rcases Int.mul_eq_zero.mp q with q | q <;> omega
  · omega

/-- **Discesa.** Se un multiplo `m N` con `0 < m < N` è somma di quattro
quadrati e ogni divisore proprio di `N` dà la tesi, allora `N` è somma di
quattro quadrati. -/
theorem descent (N : Int) (split : ∀ M : Int, 1 < M → M < N → M ∣ N → Four N) :
    ∀ m : Nat, 0 < m → (m : Int) < N → Four (m * N) → Four N := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro pos lt h
    by_cases one : m = 1
    · rw [one] at h
      simpa using h
    rcases descend m N (by omega) h with ⟨r, r0, r1, hr⟩ | d
    · have e : ((r.toNat : Nat) : Int) = r := Int.toNat_of_nonneg (by omega)
      exact ih r.toNat (by omega) (by omega) (by omega) (by rw [e]; exact hr)
    · exact split m (by omega) lt d

/-- I quadrati di `0, …, k` sono distinti modulo `2k + 1`, se questo non ha
divisori propri. -/
private theorem distinct (k x y : Nat) (lt : x < y) (le : y ≤ k)
    (prime : ∀ g, g ∣ 2 * k + 1 → 1 < g → g < 2 * k + 1 → False) :
    (x * x) % (2 * k + 1) ≠ (y * y) % (2 * k + 1) := by
  intro e
  have xy : x * x ≤ y * y := Nat.mul_le_mul (Nat.le_of_lt lt) (Nat.le_of_lt lt)
  have d : 2 * k + 1 ∣ (y - x) * (y + x) := by
    rw [Nat.mul_comm (y - x), ← Nat.mul_self_sub_mul_self_eq]
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e.symm)
  have g1 : Nat.gcd (2 * k + 1) (y - x) ∣ 2 * k + 1 := Nat.gcd_dvd_left _ _
  have g2 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right (2 * k + 1) (y - x))
  have g3 : 0 < Nat.gcd (2 * k + 1) (y - x) := Nat.gcd_pos_of_pos_left _ (by omega)
  by_cases one : Nat.gcd (2 * k + 1) (y - x) = 1
  · have := Nat.le_of_dvd (by omega) (Nat.Coprime.dvd_of_dvd_mul_left one d)
    omega
  · exact prime _ g1 (by omega) (by omega)

/-- Un multiplo piccolo di `2k + 1` è della forma `x² + y² + 1`. -/
private theorem multiple (k : Nat) (hk : 0 < k)
    (prime : ∀ g, g ∣ 2 * k + 1 → 1 < g → g < 2 * k + 1 → False) :
    ∃ x y m : Nat, 0 < m ∧ m < 2 * k + 1 ∧ x * x + y * y + 1 = m * (2 * k + 1) := by
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * k + 1 := ⟨_, rfl⟩
  rw [← hn]
  have pos : 0 < n := by omega
  let f : Nat → Nat := fun i =>
    if i ≤ k then (i * i) % n else n - 1 - ((i - k - 1) * (i - k - 1)) % n
  have lt (i : Nat) : f i < n := by
    have := Nat.mod_lt (i * i) pos
    simp only [f]; split <;> omega
  have cross (x y : Nat) (hx : x ≤ k) (hy : y ≤ k)
      (e : (x * x) % n = n - 1 - (y * y) % n) :
      ∃ x y m : Nat, 0 < m ∧ m < n ∧ x * x + y * y + 1 = m * n := by
    have h1 := Nat.mod_lt (y * y) pos
    have a := Nat.mod_add_div (x * x) n
    have b := Nat.mod_add_div (y * y) n
    have eq : x * x + y * y + 1 = (x * x / n + y * y / n + 1) * n := by grind
    refine ⟨x, y, x * x / n + y * y / n + 1, Nat.succ_pos _, ?_, eq⟩
    refine Nat.lt_of_mul_lt_mul_right (a := n) ?_
    rw [← eq]
    have := Nat.mul_le_mul hx hx
    have := Nat.mul_le_mul hy hy
    have : n * n = 4 * (k * k) + 4 * k + 1 := by rw [hn]; grind
    omega
  obtain ⟨i, j, hij, hj, e⟩ := pigeon n f fun i _ => lt i
  have hi := Nat.mod_lt (i * i) pos
  have hi' := Nat.mod_lt ((i - k - 1) * (i - k - 1)) pos
  have hj' := Nat.mod_lt ((j - k - 1) * (j - k - 1)) pos
  simp only [f] at e
  split at e <;> split at e
  · exact absurd (hn ▸ e) (distinct k i j hij (by omega) prime)
  · exact cross i (j - k - 1) (by omega) (by omega) e
  · omega
  · exact absurd (hn ▸ (show ((i - k - 1) * (i - k - 1)) % n = ((j - k - 1) * (j - k - 1)) % n
      by omega)) (distinct k (i - k - 1) (j - k - 1) (by omega) (by omega) prime)

/-- Un divisore proprio riduce a due numeri più piccoli. -/
private theorem split (n : Nat) (ih : ∀ k : Nat, k < n → Four k)
    (g : Nat) (d : g ∣ n) (one : 1 < g) (lt : g < n) : Four n := by
  have e := Nat.mul_div_cancel' d
  have := four_mul (ih g lt) (ih (n / g) (Nat.div_lt_self (by omega) one))
  rwa [← Int.natCast_mul, e] at this

/-- **Teorema di Lagrange.** Ogni naturale è somma di quattro quadrati interi. -/
theorem lagrange (n : Nat) : Four n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases small : n ≤ 2
    · have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact ⟨0, 0, 0, 0, rfl⟩
      · exact ⟨1, 0, 0, 0, rfl⟩
      · exact ⟨1, 1, 0, 0, rfl⟩
    by_cases comp : ∃ g, g ∣ n ∧ 1 < g ∧ g < n
    · obtain ⟨g, d, one, lt⟩ := comp
      exact split n ih g d one lt
    have odd : n % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · exact absurd ⟨2, Nat.dvd_of_mod_eq_zero h, by omega, by omega⟩ comp
      · exact h
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    obtain ⟨x, y, m, pos, lt, e⟩ := multiple k (by omega) fun g d one lt => comp ⟨g, d, one, lt⟩
    refine descent _ ?_ m pos (by omega) ⟨x, y, 1, 0, ?_⟩
    · intro M one lt d
      have c : ((M.toNat : Nat) : Int) = M := Int.toNat_of_nonneg (by omega)
      rw [← c] at d
      exact absurd ⟨M.toNat, Int.natCast_dvd_natCast.mp d, by omega, by omega⟩ comp
    · have := congrArg (fun t : Nat => (t : Int)) e
      simp only [Int.natCast_add, Int.natCast_mul] at this
      simpa using this

/-- L'enunciato usato come ipotesi in `Universe.StateRealization` è dimostrato. -/
theorem statement : Lagrange := lagrange

/-- Un razionale è somma di quattro quadrati razionali se e solo se non è negativo. -/
theorem rational_iff (p : Rat) : FourSquares p ↔ 0 ≤ p :=
  ⟨four_nonneg, lagrange_four statement⟩

variable {ι : Type}

/-- **Realizzabilità senza ipotesi.** Una legge è realizzata da uno stato su
ℚ(i) con un bit ancillare se e solo se le masse non sono negative. -/
theorem realizable_iff (P : ι → Rat) :
    (∃ ψ : ι → Bool → Gauss, ∀ w, mass ψ w = P w) ↔ ∀ w, 0 ≤ P w :=
  lagrange_iff statement P

/-- Una legge non negativa di somma uno ha uno stato normalizzato su ℚ(i). -/
theorem normalized_state (ws : List ι) (P : ι → Rat) (nonneg : ∀ w, 0 ≤ P w)
    (one : JointReaders.sum ws P = 1) :
    ∃ ψ : ι → Bool → Gauss, (∀ w, mass ψ w = P w) ∧ JointReaders.sum ws (mass ψ) = 1 := by
  obtain ⟨ψ, h⟩ := (realizable_iff P).mpr nonneg
  exact ⟨ψ, h, normalized ws P ψ h one⟩

end Universe.FourSquares
