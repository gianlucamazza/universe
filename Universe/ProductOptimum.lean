/-
Il recupero dopo un canale su due registri.

`Universe.ChannelOptimum` tratta un registro: l'estremo superiore del
recupero è il taglio `F + 2√D` del blocco. Qui i registri sono due, con
indici in `ι × κ`, e la porta può essere una qualunque isometria sulla
coppia, anche non prodotto.

Porte prodotto. `gain_kron`: il guadagno di `U₁ ⊗ U₂` sul blocco
`C₁ ⊗ C₂` è il prodotto dei guadagni; `kron_isometry`: il prodotto di due
isometrie è un'isometria. Quindi, per canali indipendenti su due registri
di un qubit, ogni prodotto `q₁ q₂` di razionali sotto i due tagli è
superato da una porta prodotto razionale (`product_lower`), e sulle porte
prodotto il taglio è esatto (`product_gates_cut`).

Tutte le porte. `certificate`: se il blocco è `Σ w |a⟩⟨b|` con pesi non
negativi, ogni porta isometrica ha `V² ≤ (Σ w ‖a‖²)(Σ w ‖b‖²)`. Vale in
ogni dimensione. I certificati si moltiplicano sul prodotto tensore
(`tensor_certificate`), quindi limitano anche le porte non prodotto.

Il taglio. Un blocco due per due ha un certificato razionale di costo al
più `F + 2δ` per ogni `δ > 0` con `D ≤ δ²` (`cut_bil`, `cut_cost_left`,
`cut_cost`; il costo di destra è al più `1` solo allora, `cut_cost_iff`). Quindi `product_upper`: per `t₁`, `t₂` sui due tagli o
sopra, ogni porta isometrica sulla coppia ha `V² ≤ t₁ t₂`. Con
`product_lower`, l'estremo superiore su tutte le porte è il prodotto dei
due tagli. `product_maximum`: se i due massimi locali esistono, il
prodotto è un massimo su tutte le porte.

Limite polare. `polar_upper`: se `C = P G` con `P` hermitiano e positivo
e `G†` isometrica, allora `V² ≤ (tr P)²` per ogni porta isometrica; il
certificato è la fattorizzazione razionale di `P`
(`Universe.ChoiKraus.factor_positive`). Vale in ogni dimensione e per un
canale qualunque, anche correlato. `product_polar` è il caso di due
blocchi. `G` ha guadagno `tr P` (`polar_attained`); con l'ipotesi che anche
`G` sia isometrica, ridondante in dimensione finita ma non derivata qui, il
limite è un massimo (`polar_maximum`).

Canali indipendenti. `independent_block`: fra parole prodotto, il blocco
dopo il canale prodotto `kronKraus` è `C₁ ⊗ C₂`, in ogni dimensione;
`independent_qubits` è il caso di due registri di un qubit. Il canale
prodotto di due canali completi è completo (`kron_complete`).

Esempi. `mixed_pair`: bit flip `1/5` su un registro e depolarizzante `1/4`
sull'altro, massimo `9/16` su tutte le porte, raggiunto da `X ⊗ X`.
`twin_phase`: flip di fase correlato `1/5` su due registri che differiscono
in un bit, massimo `9/25`, raggiunto da `1 ⊗ X`. `kicked_pair`: due canali
`kicked` indipendenti, con i due limiti razionali attorno al valore.
`halved_pair`: due canali `halved`. Su un registro `3/4` non è raggiunto da
nessuna porta razionale; sulla coppia `9/16` è raggiunto da una porta
razionale, che è il prodotto di due porte locali non razionali.
-/
import Universe.ChannelOptimum
import Universe.ChoiKraus
import Universe.ShapleyReaders

namespace Universe.ProductOptimum

open Universe.Ring
open Universe.JointReaders (sum sum_congr sum_mul sum_le sum_nonneg)
open Universe.Recoverability (total total_congr total_zeros total_zero total_add total_mul
  total_comm)
open Universe.LocalRecovery (normSq normSq_nonneg normSq_mul)
open Universe.NoiseChannels (Op real cross pauliX bitFlip depolarize)
open Universe.ReaderIndependence (pairs mem_pairs sum_pairs sum_product)
open Universe.ShapleyReaders (sum_swap)
open Universe.KrausChannels
open Universe.CompletePositivity (total_pairs both)
open Universe.ChoiKraus (HermitianOn spread factor factor_positive spread_positive)
open Universe.ChannelOptimum (value Below gate_cut kickedBlock halvedBlock)

variable {ι κ α β : Type}

/-- Identità dell'anello di Gauss, ridotta alle due componenti razionali. -/
local macro "gring" : tactic => `(tactic| (ext <;> simp [Gauss.conj] <;> grind))

/-! Prodotto tensore. -/

/-- `A ⊗ B`. -/
def kron (A : Mat ι) (B : Mat κ) : Mat (ι × κ) := fun r c => A r.1 c.1 * B r.2 c.2

theorem total_prod (xs : List α) (ys : List β) (f : α → Gauss) (g : β → Gauss) :
    total xs f * total ys g = total xs fun x => total ys fun y => f x * g y := by
  rw [← total_mul_right]
  exact total_congr _ _ _ fun x _ => (total_mul _ _ _).symm

/-- Il guadagno di una porta prodotto su un blocco prodotto è il prodotto
dei guadagni. -/
theorem gain_kron (xs : List ι) (ys : List κ) (U1 C1 : Mat ι) (U2 C2 : Mat κ) :
    gain (pairs xs ys) (kron U1 U2) (kron C1 C2) = gain xs U1 C1 * gain ys U2 C2 := by
  unfold gain tr mul dag kron
  rw [total_pairs, total_prod]
  refine total_congr _ _ _ fun x _ => total_congr _ _ _ fun y _ => ?_
  rw [total_pairs, total_prod]
  exact total_congr _ _ _ fun k _ => total_congr _ _ _ fun l _ => by gring

theorem act_kron (xs : List ι) (ys : List κ) (U1 : Mat ι) (U2 : Mat κ) (v : Vec (ι × κ))
    (r : ι × κ) :
    act (pairs xs ys) (kron U1 U2) v r =
      act xs U1 (fun k => act ys U2 (fun l => v (k, l)) r.2) r.1 := by
  unfold act kron
  rw [total_pairs]
  refine total_congr _ _ _ fun k _ => ?_
  rw [← total_mul]
  exact total_congr _ _ _ fun l _ => Gauss.mul_assoc _ _ _

/-- Il prodotto di due isometrie è un'isometria sulla coppia. -/
theorem kron_isometry (xs : List ι) (ys : List κ) (U1 : Mat ι) (U2 : Mat κ)
    (h1 : Isometry xs U1) (h2 : Isometry ys U2) : Isometry (pairs xs ys) (kron U1 U2) := by
  intro v
  unfold norm
  rw [sum_pairs, sum_pairs,
    sum_congr xs _ (fun x => sum ys fun y =>
      normSq (act xs U1 (fun k => act ys U2 (fun l => v (k, l)) y) x))
      (fun x _ => sum_congr _ _ _ fun y _ => by rw [act_kron]),
    sum_swap,
    sum_congr ys (fun y => sum xs fun x =>
        normSq (act xs U1 (fun k => act ys U2 (fun l => v (k, l)) y) x))
      (fun y => sum xs fun k => normSq (act ys U2 (fun l => v (k, l)) y))
      (fun y _ => h1 fun k => act ys U2 (fun l => v (k, l)) y),
    sum_swap]
  exact sum_congr _ _ _ fun k _ => h2 fun l => v (k, l)

/-! Canali indipendenti: il blocco è un prodotto tensore. -/

theorem mul_kron (xs : List ι) (ys : List κ) (A1 B1 : Mat ι) (A2 B2 : Mat κ) :
    mul (pairs xs ys) (kron A1 A2) (kron B1 B2) = kron (mul xs A1 B1) (mul ys A2 B2) := by
  funext r c
  unfold mul kron
  rw [total_pairs, total_prod]
  exact total_congr _ _ _ fun k _ => total_congr _ _ _ fun l _ => by gring

theorem dag_kron (A : Mat ι) (B : Mat κ) : dag (kron A B) = kron (dag A) (dag B) := by
  funext r c
  unfold dag kron
  gring

theorem conj_kron (xs : List ι) (ys : List κ) (K1 M1 : Mat ι) (K2 M2 : Mat κ) :
    conj (pairs xs ys) (kron K1 K2) (kron M1 M2) = kron (conj xs K1 M1) (conj ys K2 M2) := by
  unfold conj
  rw [mul_kron, dag_kron, mul_kron]

/-- `|u₁⟩⟨v₁| ⊗ |u₂⟩⟨v₂|` è l'operatore fra le due parole prodotto. -/
theorem outer_kron (u1 v1 : Vec ι) (u2 v2 : Vec κ) :
    outer (fun x : ι × κ => u1 x.1 * u2 x.2) (fun x => v1 x.1 * v2 x.2) =
      kron (outer u1 v1) (outer u2 v2) := by
  funext r c
  unfold outer kron
  gring

/-- Due canali indipendenti sui due registri: operatori `K₁ ⊗ K₂`, pesi
`w₁ w₂`. -/
def kronKraus (ks1 : Kraus ι) (ks2 : Kraus κ) : Kraus (ι × κ) :=
  (pairs ks1 ks2).map fun p => (p.1.1 * p.2.1, kron p.1.2 p.2.2)

theorem apply_total (xs : List ι) (ks : Kraus ι) (M : Mat ι) (r c : ι) :
    apply xs ks M r c = total ks fun k => real k.1 * conj xs k.2 M r c := by
  induction ks with
  | nil => rfl
  | cons k ks ih => exact congrArg (real k.1 * conj xs k.2 M r c + ·) ih

private theorem apply_map (xs : List ι) (l : List α) (g : α → Rat × Mat ι) (M : Mat ι)
    (r c : ι) :
    apply xs (l.map g) M r c = total l fun p => real (g p).1 * conj xs (g p).2 M r c := by
  induction l with
  | nil => rfl
  | cons p l ih => exact congrArg (real (g p).1 * conj xs (g p).2 M r c + ·) ih

/-- Il canale prodotto su un operatore prodotto è il prodotto dei due
canali. -/
theorem apply_kron (xs : List ι) (ys : List κ) (ks1 : Kraus ι) (ks2 : Kraus κ) (M1 : Mat ι)
    (M2 : Mat κ) :
    apply (pairs xs ys) (kronKraus ks1 ks2) (kron M1 M2) =
      kron (apply xs ks1 M1) (apply ys ks2 M2) := by
  funext r c
  unfold kronKraus
  rw [apply_map, total_pairs]
  show _ = apply xs ks1 M1 r.1 c.1 * apply ys ks2 M2 r.2 c.2
  rw [apply_total, apply_total, total_prod]
  exact total_congr _ _ _ fun k _ => total_congr _ _ _ fun l _ => by
    show real (k.1 * l.1) * conj (pairs xs ys) (kron k.2 l.2) (kron M1 M2) r c = _
    rw [conj_kron]
    simp only [kron, real]
    gring

/-- **Il blocco di due canali indipendenti.** Fra le parole prodotto
`u₁ ⊗ u₂` e `v₁ ⊗ v₂`, il blocco dopo il canale prodotto è `C₁ ⊗ C₂`, con
`Cᵢ` il blocco del canale `i` fra `uᵢ` e `vᵢ`. Vale in ogni dimensione e
per ogni lista di Kraus. -/
theorem independent_block (xs : List ι) (ys : List κ) (ks1 : Kraus ι) (ks2 : Kraus κ)
    (u1 v1 : Vec ι) (u2 v2 : Vec κ) :
    apply (pairs xs ys) (kronKraus ks1 ks2)
        (outer (fun x => u1 x.1 * u2 x.2) (fun x => v1 x.1 * v2 x.2)) =
      kron (apply xs ks1 (outer u1 v1)) (apply ys ks2 (outer u2 v2)) := by
  rw [outer_kron, apply_kron]

/-- Il canale prodotto ha pesi non negativi. -/
theorem kron_weights (ks1 : Kraus ι) (ks2 : Kraus κ) (h1 : Weights ks1) (h2 : Weights ks2) :
    Weights (kronKraus ks1 ks2) := by
  intro k hk
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
  exact Rat.mul_nonneg (h1 _ (mem_pairs.mp hp).1) (h2 _ (mem_pairs.mp hp).2)

theorem gram_total (xs : List ι) (ks : Kraus ι) (r c : ι) :
    gram xs ks r c = total ks fun k => real k.1 * mul xs (dag k.2) k.2 r c := by
  induction ks with
  | nil => rfl
  | cons k ks ih => exact congrArg (real k.1 * mul xs (dag k.2) k.2 r c + ·) ih

private theorem gram_map (xs : List ι) (l : List α) (g : α → Rat × Mat ι) (r c : ι) :
    gram xs (l.map g) r c = total l fun p => real (g p).1 * mul xs (dag (g p).2) (g p).2 r c := by
  induction l with
  | nil => rfl
  | cons p l ih => exact congrArg (real (g p).1 * mul xs (dag (g p).2) (g p).2 r c + ·) ih

theorem gram_kron (xs : List ι) (ys : List κ) (ks1 : Kraus ι) (ks2 : Kraus κ) :
    gram (pairs xs ys) (kronKraus ks1 ks2) = kron (gram xs ks1) (gram ys ks2) := by
  funext r c
  unfold kronKraus
  rw [gram_map, total_pairs]
  show _ = gram xs ks1 r.1 c.1 * gram ys ks2 r.2 c.2
  rw [gram_total, gram_total, total_prod]
  exact total_congr _ _ _ fun k _ => total_congr _ _ _ fun l _ => by
    show real (k.1 * l.1) * mul (pairs xs ys) (dag (kron k.2 l.2)) (kron k.2 l.2) r c = _
    rw [dag_kron, mul_kron]
    simp only [kron, real]
    gring

/-- Il canale prodotto di due canali completi è completo. -/
theorem kron_complete [DecidableEq ι] [DecidableEq κ] (xs : List ι) (ys : List κ)
    (ks1 : Kraus ι) (ks2 : Kraus κ) (h1 : Complete xs ks1) (h2 : Complete ys ks2) :
    Complete (pairs xs ys) (kronKraus ks1 ks2) := by
  intro r hr c hc
  rw [gram_kron]
  unfold kron
  rw [h1 _ (mem_pairs.mp hr).1 _ (mem_pairs.mp hc).1, h2 _ (mem_pairs.mp hr).2 _ (mem_pairs.mp hc).2]
  obtain ⟨r1, r2⟩ := r
  obtain ⟨c1, c2⟩ := c
  unfold one
  by_cases a : r1 = c1 <;> by_cases b : r2 = c2 <;> simp [a, b] <;> decide +kernel

/-! Certificati: un limite per tutte le porte. -/

/-- `Σ w |a⟩⟨b|` su una famiglia di indici. -/
def bil (s : List α) (w : α → Rat) (a b : α → Vec ι) : Mat ι :=
  fun r c => total s fun p => real (w p) * (a p r * (b p c).conj)

/-- Il costo di un certificato da un lato: `Σ w ‖a‖²`. -/
def cost (xs : List ι) (s : List α) (w : α → Rat) (a : α → Vec ι) : Rat :=
  sum s fun p => w p * norm xs (a p)

theorem gain_congr (xs : List ι) (U C C' : Mat ι)
    (h : ∀ r ∈ xs, ∀ c ∈ xs, C r c = C' r c) : gain xs U C = gain xs U C' := by
  unfold gain tr mul
  exact total_congr _ _ _ fun r hr => total_congr _ _ _ fun k hk => by rw [h r hr k hk]

theorem gain_bil (xs : List ι) (U : Mat ι) (s : List α) (w : α → Rat) (a b : α → Vec ι) :
    gain xs U (bil s w a b) = total s fun p => real (w p) * dot xs (act xs U (b p)) (a p) := by
  induction s with
  | nil =>
    unfold gain tr mul
    exact total_zero _ _ fun x _ => total_zero _ _ fun k _ => Gauss.zero_mul _
  | cons p s ih =>
    change gain xs U (fun r c => real (w p) * outer (a p) (b p) r c + bil s w a b r c) =
      real (w p) * dot xs (act xs U (b p)) (a p) +
        total s fun p => real (w p) * dot xs (act xs U (b p)) (a p)
    rw [gain_lin, ih, gain_outer]

/-- **Certificato.** Se il blocco è `Σ w |a⟩⟨b|` con pesi non negativi,
ogni porta isometrica ha `V² ≤ (Σ w ‖a‖²)(Σ w ‖b‖²)`. -/
theorem certificate (xs : List ι) (U : Mat ι) (hU : Isometry xs U) (C : Mat ι) (s : List α)
    (w : α → Rat) (a b : α → Vec ι) (hw : ∀ p ∈ s, 0 ≤ w p)
    (hC : ∀ r ∈ xs, ∀ c ∈ xs, C r c = bil s w a b r c) :
    normSq (gain xs U C) ≤ cost xs s w a * cost xs s w b := by
  rw [gain_congr xs U C _ hC, gain_bil]
  refine compatible_total s _ _ _ (fun p hp => Rat.mul_nonneg (hw p hp) (norm_nonneg xs _))
    (fun p hp => Rat.mul_nonneg (hw p hp) (norm_nonneg xs _)) fun p hp => ?_
  have c := cauchy xs (act xs U (b p)) (a p)
  rw [hU] at c
  have m := Rat.mul_le_mul_of_nonneg_left c (Rat.mul_nonneg (hw p hp) (hw p hp))
  rw [normSq_mul]
  have e : normSq (real (w p)) = w p * w p := by simp [normSq, real]; grind
  rw [e]
  grind

/-- I certificati si moltiplicano. -/
theorem bil_kron (s1 : List α) (s2 : List β) (w1 : α → Rat) (w2 : β → Rat)
    (a1 b1 : α → Vec ι) (a2 b2 : β → Vec κ) :
    bil (pairs s1 s2) (fun p => w1 p.1 * w2 p.2) (fun p x => a1 p.1 x.1 * a2 p.2 x.2)
        (fun p x => b1 p.1 x.1 * b2 p.2 x.2) =
      kron (bil s1 w1 a1 b1) (bil s2 w2 a2 b2) := by
  funext r c
  unfold bil kron
  rw [total_pairs, total_prod]
  exact total_congr _ _ _ fun p _ => total_congr _ _ _ fun q _ => by
    simp only [real]
    gring

theorem norm_kron (xs : List ι) (ys : List κ) (a : Vec ι) (b : Vec κ) :
    norm (pairs xs ys) (fun x => a x.1 * b x.2) = norm xs a * norm ys b := by
  unfold norm
  rw [sum_pairs, ← sum_product]
  exact sum_congr _ _ _ fun x _ => sum_congr _ _ _ fun y _ => normSq_mul _ _

theorem cost_kron (xs : List ι) (ys : List κ) (s1 : List α) (s2 : List β) (w1 : α → Rat)
    (w2 : β → Rat) (a1 : α → Vec ι) (a2 : β → Vec κ) :
    cost (pairs xs ys) (pairs s1 s2) (fun p => w1 p.1 * w2 p.2)
        (fun p x => a1 p.1 x.1 * a2 p.2 x.2) =
      cost xs s1 w1 a1 * cost ys s2 w2 a2 := by
  unfold cost
  rw [sum_pairs, ← sum_product]
  exact sum_congr _ _ _ fun p _ => sum_congr _ _ _ fun q _ => by
    rw [norm_kron]
    grind

/-- **Certificato sul prodotto.** Due blocchi con certificato danno un
limite su tutte le porte isometriche della coppia, anche non prodotto. -/
theorem tensor_certificate (xs : List ι) (ys : List κ) (W : Mat (ι × κ))
    (hW : Isometry (pairs xs ys) W) (C1 : Mat ι) (C2 : Mat κ) (s1 : List α) (s2 : List β)
    (w1 : α → Rat) (w2 : β → Rat) (a1 b1 : α → Vec ι) (a2 b2 : β → Vec κ)
    (hw1 : ∀ p ∈ s1, 0 ≤ w1 p) (hw2 : ∀ p ∈ s2, 0 ≤ w2 p)
    (hC1 : ∀ r ∈ xs, ∀ c ∈ xs, C1 r c = bil s1 w1 a1 b1 r c)
    (hC2 : ∀ r ∈ ys, ∀ c ∈ ys, C2 r c = bil s2 w2 a2 b2 r c) :
    normSq (gain (pairs xs ys) W (kron C1 C2)) ≤
      (cost xs s1 w1 a1 * cost ys s2 w2 a2) * (cost xs s1 w1 b1 * cost ys s2 w2 b2) := by
  rw [← cost_kron, ← cost_kron]
  refine certificate (pairs xs ys) W hW _ (pairs s1 s2) _ _ _ (fun p hp => ?_) fun r hr c hc => ?_
  · obtain ⟨h1, h2⟩ := mem_pairs.mp hp
    exact Rat.mul_nonneg (hw1 _ h1) (hw2 _ h2)
  · rw [bil_kron]
    unfold kron
    rw [hC1 _ (mem_pairs.mp hr).1 _ (mem_pairs.mp hc).1,
      hC2 _ (mem_pairs.mp hr).2 _ (mem_pairs.mp hc).2]

/-! Il caso polare: `C = P G`. -/

theorem spread_total (l : List (Rat × Vec ι)) (r c : ι) :
    spread l r c = total l fun p => real p.1 * (p.2 r * (p.2 c).conj) := by
  induction l with
  | nil => rfl
  | cons p l ih => exact congrArg (real p.1 * (p.2 r * (p.2 c).conj) + ·) ih

/-- La traccia di `Σ w |a⟩⟨a|` è `Σ w ‖a‖²`. -/
theorem spread_trace (xs : List ι) (l : List (Rat × Vec ι)) :
    (tr xs (spread l)).re = cost xs l Prod.fst Prod.snd := by
  unfold tr cost norm
  rw [re_total, sum_congr xs _ (fun x => sum l fun p => p.1 * normSq (p.2 x)) fun x _ => by
    rw [spread_total, re_total]
    exact sum_congr _ _ _ fun p _ => by simp [real, Gauss.conj, normSq]; grind]
  rw [sum_swap]
  exact sum_congr _ _ _ fun p _ => sum_mul _ _ _

/-- Il certificato di un blocco polare: `C = P G`, con `P` hermitiano e
positivo e `G†` isometrica, ha i due costi uguali a `tr P`. -/
theorem polar_certificate [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (C P G : Mat ι)
    (hh : HermitianOn xs P) (hp : Positive xs P) (hG : Isometry xs (dag G))
    (hC : ∀ r ∈ xs, ∀ c ∈ xs, C r c = mul xs P G r c) :
    (∀ p ∈ factor xs P, 0 ≤ p.1) ∧
      (∀ r ∈ xs, ∀ c ∈ xs, C r c =
        bil (factor xs P) Prod.fst Prod.snd (fun p => act xs (dag G) p.2) r c) ∧
      cost xs (factor xs P) Prod.fst Prod.snd = (tr xs P).re ∧
      cost xs (factor xs P) Prod.fst (fun p => act xs (dag G) p.2) = (tr xs P).re := by
  obtain ⟨w, e⟩ := factor_positive xs hn P hh hp
  have t : cost xs (factor xs P) Prod.fst Prod.snd = (tr xs P).re := by
    rw [← spread_trace]
    unfold tr
    rw [total_congr xs _ _ fun x hx => e x hx x hx]
  refine ⟨w, fun r hr c hc => ?_, t, ?_⟩
  · rw [hC r hr c hc]
    unfold mul bil
    rw [total_congr xs _ (fun k => total (factor xs P) fun p =>
        real p.1 * (p.2 r * ((p.2 k).conj * G k c))) fun k hk => by
      rw [← e r hr k hk, spread_total, ← total_mul_right]
      exact total_congr _ _ _ fun p _ => by gring]
    rw [total_comm]
    refine total_congr _ _ _ fun p _ => ?_
    rw [total_mul, total_mul]
    unfold act dag
    rw [conj_total]
    have i : (total xs fun k => (p.2 k).conj * G k c) =
        total xs fun i => ((G i c).conj * p.2 i).conj :=
      total_congr _ _ _ fun k _ => by gring
    rw [i]
  · rw [← t]
    unfold cost
    exact sum_congr _ _ _ fun p _ => by rw [hG]

/-- **Limite polare.** Se `C = P G` con `P` hermitiano e positivo e `G†`
isometrica, ogni porta isometrica ha `V² ≤ (tr P)²`. Vale per ogni
dimensione e ogni blocco, anche dopo un canale correlato. -/
theorem polar_upper [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (C P G : Mat ι)
    (hh : HermitianOn xs P) (hp : Positive xs P) (hG : Isometry xs (dag G))
    (hC : ∀ r ∈ xs, ∀ c ∈ xs, C r c = mul xs P G r c) (W : Mat ι) (hW : Isometry xs W) :
    normSq (gain xs W C) ≤ (tr xs P).re * (tr xs P).re := by
  obtain ⟨w, e, t1, t2⟩ := polar_certificate xs hn C P G hh hp hG hC
  have h := certificate xs W hW C (factor xs P) Prod.fst Prod.snd
    (fun p => act xs (dag G) p.2) w e
  rwa [t1, t2] at h

/-- **Due blocchi polari.** Per canali indipendenti su due registri, con
`Cᵢ = Pᵢ Gᵢ`, ogni porta isometrica sulla coppia, anche non prodotto, ha
`V² ≤ (tr P₁ · tr P₂)²`. -/
theorem product_polar [DecidableEq ι] [DecidableEq κ] (xs : List ι) (hx : xs.Nodup)
    (ys : List κ) (hy : ys.Nodup) (C1 P1 G1 : Mat ι) (C2 P2 G2 : Mat κ)
    (hh1 : HermitianOn xs P1) (hp1 : Positive xs P1) (hG1 : Isometry xs (dag G1))
    (hC1 : ∀ r ∈ xs, ∀ c ∈ xs, C1 r c = mul xs P1 G1 r c)
    (hh2 : HermitianOn ys P2) (hp2 : Positive ys P2) (hG2 : Isometry ys (dag G2))
    (hC2 : ∀ r ∈ ys, ∀ c ∈ ys, C2 r c = mul ys P2 G2 r c)
    (W : Mat (ι × κ)) (hW : Isometry (pairs xs ys) W) :
    normSq (gain (pairs xs ys) W (kron C1 C2)) ≤
      ((tr xs P1).re * (tr ys P2).re) * ((tr xs P1).re * (tr ys P2).re) := by
  obtain ⟨w1, e1, s1, t1⟩ := polar_certificate xs hx C1 P1 G1 hh1 hp1 hG1 hC1
  obtain ⟨w2, e2, s2, t2⟩ := polar_certificate ys hy C2 P2 G2 hh2 hp2 hG2 hC2
  have h := tensor_certificate xs ys W hW C1 C2 (factor xs P1) (factor ys P2) Prod.fst Prod.fst
    Prod.snd (fun p => act xs (dag G1) p.2) Prod.snd (fun p => act ys (dag G2) p.2) w1 w2 e1 e2
  rwa [s1, s2, t1, t2] at h

/-! Il limite polare è raggiunto. -/

theorem dag_dag (A : Mat ι) : dag (dag A) = A := by
  funext r c
  unfold dag
  gring

/-- `⟨u, u⟩` è `‖u‖²`, come numero di Gauss. -/
theorem dot_self_real (xs : List ι) (u : Vec ι) : dot xs u u = real (norm xs u) := by
  unfold dot norm real
  rw [← Universe.JointReaders.total_real]
  exact total_congr _ _ _ fun x _ => by
    ext <;> simp [normSq, Gauss.conj] <;> grind

/-- **Il guadagno della porta polare.** Se `C = P G` con `P` hermitiano e
positivo e `G†` isometrica, la porta `G` ha guadagno `tr P`. -/
theorem polar_attained [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (C P G : Mat ι)
    (hh : HermitianOn xs P) (hp : Positive xs P) (hG : Isometry xs (dag G))
    (hC : ∀ r ∈ xs, ∀ c ∈ xs, C r c = mul xs P G r c) :
    gain xs G C = real (tr xs P).re := by
  obtain ⟨_, e, t, _⟩ := polar_certificate xs hn C P G hh hp hG hC
  rw [gain_congr xs G C _ e, gain_bil, ← t]
  unfold cost real
  rw [← Universe.JointReaders.total_real]
  refine total_congr _ _ _ fun p _ => ?_
  have d : dot xs (act xs G (act xs (dag G) p.2)) p.2 = real (norm xs p.2) := by
    have a := dot_adjoint xs (dag G) (act xs (dag G) p.2) p.2
    rw [dag_dag] at a
    rw [← a, dot_self_real, hG]
  rw [d]
  simp only [real]
  gring

/-- **Il massimo polare.** Se `C = P G` con `P` hermitiano e positivo e
`G`, `G†` isometriche, `(tr P)²` è il massimo di `V²` sulle porte
isometriche, e `G` lo raggiunge. -/
theorem polar_maximum [DecidableEq ι] (xs : List ι) (hn : xs.Nodup) (C P G : Mat ι)
    (hh : HermitianOn xs P) (hp : Positive xs P) (hU : Isometry xs G)
    (hG : Isometry xs (dag G)) (hC : ∀ r ∈ xs, ∀ c ∈ xs, C r c = mul xs P G r c) :
    (∀ W : Mat ι, Isometry xs W → normSq (gain xs W C) ≤ (tr xs P).re * (tr xs P).re) ∧
      Isometry xs G ∧ normSq (gain xs G C) = (tr xs P).re * (tr xs P).re := by
  refine ⟨polar_upper xs hn C P G hh hp hG hC, hU, ?_⟩
  rw [polar_attained xs hn C P G hh hp hG hC]
  simp [normSq, real]
  grind

/-! Due registri di un qubit. -/

/-- `V²` di una porta sulla coppia di registri. -/
def value2 (W C : Mat (Bool × Bool)) : Rat := normSq (gain both W C)

/-- Sulle porte prodotto `V²` è il prodotto. -/
theorem product_value (U1 U2 C1 C2 : Op) :
    value2 (kron U1 U2) (kron C1 C2) = value U1 C1 * value U2 C2 := by
  unfold value2 both value
  rw [gain_kron, normSq_mul, bits_gain, bits_gain]

/-- **Sotto il prodotto dei tagli.** Per due blocchi indipendenti, ogni
prodotto di razionali non negativi sotto i due tagli è superato da una
porta prodotto razionale. -/
theorem product_lower (C1 C2 : Op) (q1 q2 : Rat) (h1 : 0 ≤ q1) (h2 : 0 ≤ q2)
    (b1 : Below C1 q1) (b2 : Below C2 q2) :
    ∃ U1 U2 : Op, Isometry bits U1 ∧ Isometry bits U2 ∧ Isometry both (kron U1 U2) ∧
      q1 * q2 < value2 (kron U1 U2) (kron C1 C2) := by
  obtain ⟨U1, i1, v1⟩ := (gate_cut C1 q1).mp b1
  obtain ⟨U2, i2, v2⟩ := (gate_cut C2 q2).mp b2
  refine ⟨U1, U2, i1, i2, kron_isometry bits bits U1 U2 i1 i2, ?_⟩
  rw [product_value]
  have a := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt v2) h1
  have b := Rat.mul_lt_mul_of_pos_right v1 (show 0 < value U2 C2 by grind)
  grind

/-- **Il taglio sulle porte prodotto.** Un razionale `q ≥ 0` è superato da
una porta prodotto se e solo se sta sotto un prodotto `q₁ q₂` di razionali
sotto i due tagli. È il prodotto dei due tagli, scritto senza radici. -/
theorem product_gates_cut (C1 C2 : Op) (q : Rat) (hq : 0 ≤ q) :
    (∃ U1 U2 : Op, Isometry bits U1 ∧ Isometry bits U2 ∧
        q < value2 (kron U1 U2) (kron C1 C2)) ↔
      ∃ q1 q2 : Rat, 0 ≤ q1 ∧ 0 ≤ q2 ∧ Below C1 q1 ∧ Below C2 q2 ∧ q ≤ q1 * q2 := by
  constructor
  · rintro ⟨U1, U2, i1, i2, h⟩
    rw [product_value] at h
    obtain ⟨x, ex⟩ : ∃ x : Rat, x = value U1 C1 := ⟨_, rfl⟩
    obtain ⟨y, ey⟩ : ∃ y : Rat, y = value U2 C2 := ⟨_, rfl⟩
    have x0 : 0 ≤ x := ex ▸ normSq_nonneg _
    have y0 : 0 ≤ y := ey ▸ normSq_nonneg _
    rw [← ex, ← ey] at h
    have xy : 0 < x * y := by grind
    have ypos : 0 < y := by
      by_cases p : y = 0
      · rw [p, Rat.mul_zero] at xy
        exact absurd xy (by decide +kernel)
      · grind
    have spos : 0 < q + x * y := by grind
    have yi : y⁻¹ * y = 1 := Rat.inv_mul_cancel _ (by grind)
    have si : (q + x * y)⁻¹ * (q + x * y) = 1 := Rat.inv_mul_cancel _ (by grind)
    have yip : 0 < y⁻¹ := Rat.inv_pos.mpr ypos
    have sip : 0 < (q + x * y)⁻¹ := Rat.inv_pos.mpr spos
    -- q₁ = (q + x y) / (2 y) < x,  q₂ = 2 q y / (q + x y) < y,  q₁ q₂ = q.
    refine ⟨(q + x * y) * (y⁻¹ * (1/2)), 2 * q * y * (q + x * y)⁻¹, ?_, ?_, ?_, ?_, ?_⟩
    · exact Rat.mul_nonneg (Rat.le_of_lt spos) (Rat.mul_nonneg (Rat.le_of_lt yip) (by decide +kernel))
    · exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) hq) y0)
        (Rat.le_of_lt sip)
    · refine (gate_cut C1 _).mpr ⟨U1, i1, ?_⟩
      rw [← ex]
      have k : (q + x * y) * (y⁻¹ * (1/2)) = x - (x * y - q) * (y⁻¹ * (1/2)) := by
        generalize y⁻¹ = t at yi
        grind
      rw [k]
      have := Rat.mul_pos (show 0 < x * y - q by grind)
        (Rat.mul_pos yip (show (0 : Rat) < 1/2 by decide +kernel))
      grind
    · refine (gate_cut C2 _).mpr ⟨U2, i2, ?_⟩
      rw [← ey]
      have k : 2 * q * y * (q + x * y)⁻¹ = y - y * (x * y - q) * (q + x * y)⁻¹ := by
        generalize (q + x * y)⁻¹ = t at si
        grind
      rw [k]
      have := Rat.mul_pos (Rat.mul_pos ypos (show 0 < x * y - q by grind)) sip
      grind
    · have k : (q + x * y) * (y⁻¹ * (1/2)) * (2 * q * y * (q + x * y)⁻¹) = q := by
        generalize y⁻¹ = t at yi
        generalize (q + x * y)⁻¹ = u at si
        grind
      rw [k]
      exact Rat.le_refl
  · rintro ⟨q1, q2, h1, h2, b1, b2, le⟩
    obtain ⟨U1, U2, i1, i2, _, h⟩ := product_lower C1 C2 q1 q2 h1 h2 b1 b2
    exact ⟨U1, U2, i1, i2, by grind⟩

/-! Il certificato razionale di un blocco due per due. -/

theorem both_total (f : Bool × Bool → Gauss) :
    total both f = f (false, false) + (f (false, true) + (f (true, false) + (f (true, true) + 0))) :=
  rfl

theorem both_sum (f : Bool × Bool → Rat) :
    sum both f = f (false, false) + (f (false, true) + (f (true, false) + (f (true, true) + 0))) :=
  rfl

theorem bits_norm (v : Vec Bool) : norm bits v = normSq (v false) + (normSq (v true) + 0) := rfl

/-- `|b⟩`. -/
def ket (b : Bool) : Vec Bool := fun x => if x = b then 1 else 0

/-- I pesi del certificato: `1` sulle colonne del blocco, `δ` sui vettori
di base. -/
def cutW (δ : Rat) (k : Bool × Bool) : Rat := if k.1 then δ else 1

/-- I vettori di sinistra: le colonne del blocco e i vettori di base. -/
def cutA (C : Op) (k : Bool × Bool) : Vec Bool := if k.1 then ket k.2 else fun r => C r k.2

/-- I vettori di destra, per una matrice `A` qualunque: `e_j − δ A e_j` e
`A C† e_j`. -/
def cutB (C A : Op) (δ : Rat) (k : Bool × Bool) : Vec Bool :=
  if k.1 then fun c => A c false * (C k.2 false).conj + A c true * (C k.2 true).conj
  else fun c => ket k.2 c - real δ * A c k.2

/-- Il certificato ricompone il blocco, per ogni `A` e ogni `δ`. -/
theorem cut_bil (C A : Op) (δ : Rat) (r c : Bool) :
    C r c = bil both (cutW δ) (cutA C) (cutB C A δ) r c := by
  unfold bil
  rw [both_total]
  cases r <;> cases c <;> simp [cutW, cutA, cutB, ket, real, Gauss.conj] <;>
    (ext <;> simp <;> grind)

/-- Il costo di sinistra è `F + 2δ`. -/
theorem cut_cost_left (C : Op) (δ : Rat) :
    cost bits both (cutW δ) (cutA C) = ChannelOptimum.frob C + 2 * δ := by
  unfold cost
  rw [both_sum]
  simp [bits_norm, cutW, cutA, ket, ChannelOptimum.frob, normSq]
  grind

/-- `C†C + δ`, per elementi: la diagonale e l'elemento fuori diagonale. -/
def gramP (C : Op) (δ : Rat) : Rat := normSq (C false false) + normSq (C true false) + δ

def gramQ (C : Op) (δ : Rat) : Rat := normSq (C false true) + normSq (C true true) + δ

def gramZ (C : Op) : Gauss :=
  (C false false).conj * C false true + (C true false).conj * C true true

/-- `κ = det(C†C + δ) = D + δF + δ²`. -/
def kappa (C : Op) (δ : Rat) : Rat := gramP C δ * gramQ C δ - normSq (gramZ C)

theorem kappa_eq (C : Op) (δ : Rat) :
    kappa C δ = ChannelOptimum.detSq C + δ * ChannelOptimum.frob C + δ * δ := by
  unfold kappa gramP gramQ gramZ ChannelOptimum.detSq ChannelOptimum.frob
  generalize C false false = c00, C false true = c01, C true false = c10, C true true = c11
  simp only [normSq, Gauss.conj, Gauss.re_add, Gauss.im_add, Gauss.re_sub, Gauss.im_sub,
    Gauss.re_mul, Gauss.im_mul]
  grind

/-- `u · adj(C†C + δ)`: con `u = 1/κ` è l'inversa di `C†C + δ`. -/
def inverse (C : Op) (δ u : Rat) : Op := fun r c =>
  if r then (if c then real (u * gramP C δ) else real (-u) * (gramZ C).conj)
  else (if c then real (-u) * gramZ C else real (u * gramQ C δ))

private theorem row_gram (a1 a2 c00 c01 c10 c11 : Gauss) :
    normSq (a1 * c00.conj + a2 * c01.conj) + normSq (a1 * c10.conj + a2 * c11.conj) =
      normSq a1 * (normSq c00 + normSq c10) + normSq a2 * (normSq c01 + normSq c11) +
        2 * (a1 * a2.conj * (c00.conj * c01 + c10.conj * c11)).re := by
  simp only [normSq, Gauss.conj, Gauss.re_add, Gauss.im_add, Gauss.re_mul, Gauss.im_mul]
  grind

/-- Il costo di destra con `A = u · adj(C†C + δ)` e `u κ = 1`:
`2 − δ u (F + 2δ)`. -/
theorem cut_cost_right (C : Op) (δ u : Rat) (hu : u * kappa C δ = 1) :
    cost bits both (cutW δ) (cutB C (inverse C δ u) δ) =
      2 - δ * u * (gramP C δ + gramQ C δ) := by
  have r1 := row_gram (inverse C δ u false false) (inverse C δ u false true)
    (C false false) (C false true) (C true false) (C true true)
  have r2 := row_gram (inverse C δ u true false) (inverse C δ u true true)
    (C false false) (C false true) (C true false) (C true true)
  have m11 : normSq (C false false) + normSq (C true false) = gramP C δ - δ := by
    unfold gramP
    grind
  have m22 : normSq (C false true) + normSq (C true true) = gramQ C δ - δ := by
    unfold gramQ
    grind
  have mz : (C false false).conj * C false true + (C true false).conj * C true true =
      gramZ C := rfl
  rw [m11, m22, mz] at r1 r2
  have e : cost bits both (cutW δ) (cutB C (inverse C δ u) δ) =
      normSq (1 - real δ * inverse C δ u false false) +
        normSq (0 - real δ * inverse C δ u true false) +
        (normSq (0 - real δ * inverse C δ u false true) +
          normSq (1 - real δ * inverse C δ u true true)) +
        δ * ((normSq (inverse C δ u false false * (C false false).conj +
              inverse C δ u false true * (C false true).conj) +
            normSq (inverse C δ u false false * (C true false).conj +
              inverse C δ u false true * (C true true).conj)) +
          (normSq (inverse C δ u true false * (C false false).conj +
              inverse C δ u true true * (C false true).conj) +
            normSq (inverse C δ u true false * (C true false).conj +
              inverse C δ u true true * (C true true).conj))) := by
    unfold cost
    rw [both_sum]
    simp only [bits_norm, cutW, cutB, ket]
    simp
    grind
  rw [e, r1, r2]
  unfold kappa at hu
  have i00 : inverse C δ u false false = real (u * gramQ C δ) := rfl
  have i01 : inverse C δ u false true = real (-u) * gramZ C := rfl
  have i10 : inverse C δ u true false = real (-u) * (gramZ C).conj := rfl
  have i11 : inverse C δ u true true = real (u * gramP C δ) := rfl
  rw [i00, i01, i10, i11]
  generalize gramP C δ = p at hu ⊢
  generalize gramQ C δ = q at hu ⊢
  generalize gramZ C = z at hu ⊢
  obtain ⟨x, y⟩ := z
  simp only [normSq, real, Gauss.conj, Gauss.re_sub, Gauss.im_sub,
    Gauss.re_mul, Gauss.im_mul, Gauss.re_one, Gauss.im_one, Gauss.re_zero, Gauss.im_zero] at hu ⊢
  have h2 : u * u * (p * q - (x * x + y * y)) = u := by
    have : u * (u * (p * q - (x * x + y * y))) = u * 1 := by rw [hu]
    grind
  grind

theorem cost_nonneg (xs : List ι) (s : List α) (w : α → Rat) (a : α → Vec ι)
    (hw : ∀ p ∈ s, 0 ≤ w p) : 0 ≤ cost xs s w a :=
  sum_nonneg _ _ fun p hp => Rat.mul_nonneg (hw p hp) (norm_nonneg xs _)

theorem cut_weights (δ : Rat) (hδ : 0 ≤ δ) : ∀ k ∈ both, 0 ≤ cutW δ k := by
  intro k _
  unfold cutW
  split
  · exact hδ
  · decide +kernel

/-- **Il certificato del taglio.** Per `δ > 0` con `D ≤ δ²` il costo di
destra è al più `1`: il blocco ha un certificato razionale di costo al più
`F + 2δ`. A `δ = √D` sarebbe il taglio; qui `δ` è razionale. -/
theorem cut_cost (C : Op) (δ : Rat) (hδ : 0 < δ) (hD : ChannelOptimum.detSq C ≤ δ * δ) :
    cost bits both (cutW δ) (cutB C (inverse C δ (kappa C δ)⁻¹) δ) ≤ 1 := by
  have ke := kappa_eq C δ
  have D0 : 0 ≤ ChannelOptimum.detSq C := normSq_nonneg _
  have F0 : 0 ≤ ChannelOptimum.frob C := by
    unfold ChannelOptimum.frob
    have a := normSq_nonneg (C false false)
    have b := normSq_nonneg (C false true)
    have c := normSq_nonneg (C true false)
    have d := normSq_nonneg (C true true)
    grind
  have dd : 0 < δ * δ := Rat.mul_pos hδ hδ
  have kpos : 0 < kappa C δ := by
    have := Rat.mul_nonneg (Rat.le_of_lt hδ) F0
    grind
  have hu : (kappa C δ)⁻¹ * kappa C δ = 1 := Rat.inv_mul_cancel _ (by grind)
  have upos : 0 < (kappa C δ)⁻¹ := Rat.inv_pos.mpr kpos
  rw [cut_cost_right C δ _ hu]
  have pq : gramP C δ + gramQ C δ = ChannelOptimum.frob C + 2 * δ := by
    unfold gramP gramQ ChannelOptimum.frob
    grind
  rw [pq]
  -- κ ≤ δ (F + 2δ), quindi 1 = u κ ≤ u δ (F + 2δ).
  have le : kappa C δ ≤ δ * (ChannelOptimum.frob C + 2 * δ) := by grind
  have m := Rat.mul_le_mul_of_nonneg_left le (Rat.le_of_lt upos)
  generalize (kappa C δ)⁻¹ = u at hu m ⊢
  grind

/-- **Il certificato del taglio, nei due versi.** Per `δ > 0` il costo di
destra è al più `1` esattamente quando `D ≤ δ²`. -/
theorem cut_cost_iff (C : Op) (δ : Rat) (hδ : 0 < δ) :
    cost bits both (cutW δ) (cutB C (inverse C δ (kappa C δ)⁻¹) δ) ≤ 1 ↔
      ChannelOptimum.detSq C ≤ δ * δ := by
  refine ⟨fun h => ?_, cut_cost C δ hδ⟩
  have ke := kappa_eq C δ
  have D0 : 0 ≤ ChannelOptimum.detSq C := normSq_nonneg _
  have F0 : 0 ≤ ChannelOptimum.frob C := by
    unfold ChannelOptimum.frob
    have a := normSq_nonneg (C false false)
    have b := normSq_nonneg (C false true)
    have c := normSq_nonneg (C true false)
    have d := normSq_nonneg (C true true)
    grind
  have dd : 0 < δ * δ := Rat.mul_pos hδ hδ
  have kpos : 0 < kappa C δ := by
    have := Rat.mul_nonneg (Rat.le_of_lt hδ) F0
    grind
  have hu : (kappa C δ)⁻¹ * kappa C δ = 1 := Rat.inv_mul_cancel _ (by grind)
  rw [cut_cost_right C δ _ hu] at h
  have pq : gramP C δ + gramQ C δ = ChannelOptimum.frob C + 2 * δ := by
    unfold gramP gramQ ChannelOptimum.frob
    grind
  rw [pq] at h
  -- 1 ≤ u δ (F + 2δ), quindi κ ≤ δ (F + 2δ).
  generalize (kappa C δ)⁻¹ = u at hu h
  have m := Rat.mul_le_mul_of_nonneg_left
    (show 1 ≤ u * (δ * (ChannelOptimum.frob C + 2 * δ)) by grind) (Rat.le_of_lt kpos)
  have e : kappa C δ * (u * (δ * (ChannelOptimum.frob C + 2 * δ))) =
      δ * (ChannelOptimum.frob C + 2 * δ) := by grind
  rw [e, Rat.mul_one] at m
  clear hu h pq e
  grind

/-- Taglio superiore largo di `F + 2√D`, senza radici: `t` sta sul taglio
o sopra. -/
def Above (C : Op) (t : Rat) : Prop :=
  ChannelOptimum.frob C ≤ t ∧
    4 * ChannelOptimum.detSq C ≤ (t - ChannelOptimum.frob C) * (t - ChannelOptimum.frob C)

private theorem frob_nonneg (C : Op) : 0 ≤ ChannelOptimum.frob C := by
  unfold ChannelOptimum.frob
  have a := normSq_nonneg (C false false)
  have b := normSq_nonneg (C false true)
  have c := normSq_nonneg (C true false)
  have d := normSq_nonneg (C true true)
  grind

/-- Due blocchi, con `δᵢ > 0` e `Dᵢ ≤ δᵢ²`: ogni porta isometrica sulla
coppia ha `V² ≤ (F₁ + 2δ₁)(F₂ + 2δ₂)`. -/
theorem product_above (C1 C2 : Op) (δ1 δ2 : Rat) (h1 : 0 < δ1) (h2 : 0 < δ2)
    (d1 : ChannelOptimum.detSq C1 ≤ δ1 * δ1) (d2 : ChannelOptimum.detSq C2 ≤ δ2 * δ2)
    (W : Mat (Bool × Bool)) (hW : Isometry both W) :
    value2 W (kron C1 C2) ≤
      (ChannelOptimum.frob C1 + 2 * δ1) * (ChannelOptimum.frob C2 + 2 * δ2) := by
  have w1 := cut_weights δ1 (Rat.le_of_lt h1)
  have w2 := cut_weights δ2 (Rat.le_of_lt h2)
  have h := tensor_certificate bits bits W hW C1 C2 both both (cutW δ1) (cutW δ2) (cutA C1)
    (cutB C1 (inverse C1 δ1 (kappa C1 δ1)⁻¹) δ1) (cutA C2)
    (cutB C2 (inverse C2 δ2 (kappa C2 δ2)⁻¹) δ2) w1 w2
    (fun r _ c _ => cut_bil C1 _ δ1 r c) (fun r _ c _ => cut_bil C2 _ δ2 r c)
  rw [cut_cost_left, cut_cost_left] at h
  have b1 := cut_cost C1 δ1 h1 d1
  have b2 := cut_cost C2 δ2 h2 d2
  have n1 := cost_nonneg bits both (cutW δ1) (cutB C1 (inverse C1 δ1 (kappa C1 δ1)⁻¹) δ1) w1
  have n2 := cost_nonneg bits both (cutW δ2) (cutB C2 (inverse C2 δ2 (kappa C2 δ2)⁻¹) δ2) w2
  have f1 := frob_nonneg C1
  have f2 := frob_nonneg C2
  generalize cost bits both (cutW δ1) (cutB C1 (inverse C1 δ1 (kappa C1 δ1)⁻¹) δ1) = x at h b1 n1
  generalize cost bits both (cutW δ2) (cutB C2 (inverse C2 δ2 (kappa C2 δ2)⁻¹) δ2) = y at h b2 n2
  have t0 : 0 ≤ (ChannelOptimum.frob C1 + 2 * δ1) * (ChannelOptimum.frob C2 + 2 * δ2) :=
    Rat.mul_nonneg (by grind) (by grind)
  have xy : x * y ≤ 1 := by
    have a := Rat.mul_le_mul_of_nonneg_left b2 n1
    grind
  have m := Rat.mul_le_mul_of_nonneg_left xy t0
  show normSq (gain (pairs bits bits) W (kron C1 C2)) ≤ _
  grind

/-- **Sopra il prodotto dei tagli.** Per due blocchi indipendenti e due
razionali `t₁`, `t₂` sui due tagli o sopra, ogni porta isometrica sulla
coppia, anche non prodotto, ha `V² ≤ t₁ t₂`. -/
theorem product_upper (C1 C2 : Op) (t1 t2 : Rat) (a1 : Above C1 t1) (a2 : Above C2 t2)
    (W : Mat (Bool × Bool)) (hW : Isometry both W) : value2 W (kron C1 C2) ≤ t1 * t2 := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨x, ex⟩ : ∃ x : Rat, x = value2 W (kron C1 C2) := ⟨_, rfl⟩
  rw [← ex] at hn
  have f1 := frob_nonneg C1
  have f2 := frob_nonneg C2
  have D1 : 0 ≤ ChannelOptimum.detSq C1 := normSq_nonneg _
  have D2 : 0 ≤ ChannelOptimum.detSq C2 := normSq_nonneg _
  obtain ⟨l1, s1⟩ := a1
  obtain ⟨l2, s2⟩ := a2
  -- Lo scarto e un passo ε con 2ε(t₁ + t₂ + 2) < scarto, ε < 1.
  have gpos : 0 < x - t1 * t2 := by grind
  have dpos : 0 < 4 * (t1 + t2 + 2) + (x - t1 * t2) := by grind
  have di : (4 * (t1 + t2 + 2) + (x - t1 * t2))⁻¹ * (4 * (t1 + t2 + 2) + (x - t1 * t2)) = 1 :=
    Rat.inv_mul_cancel _ (by grind)
  have ipos : 0 < (4 * (t1 + t2 + 2) + (x - t1 * t2))⁻¹ := Rat.inv_pos.mpr dpos
  obtain ⟨ε, eε⟩ : ∃ ε : Rat, ε = (x - t1 * t2) * (4 * (t1 + t2 + 2) + (x - t1 * t2))⁻¹ :=
    ⟨_, rfl⟩
  have εpos : 0 < ε := eε ▸ Rat.mul_pos gpos ipos
  have εd : ε * (4 * (t1 + t2 + 2) + (x - t1 * t2)) = x - t1 * t2 := by
    rw [eε]
    generalize (4 * (t1 + t2 + 2) + (x - t1 * t2))⁻¹ = u at di
    grind
  have ε1 : ε < 1 := by
    apply Classical.byContradiction
    intro h
    have := Rat.mul_le_mul_of_nonneg_right (show 1 ≤ ε by grind) (Rat.le_of_lt dpos)
    grind
  have small : 2 * ε * (t1 + t2 + 2) < x - t1 * t2 := by
    have := Rat.mul_pos εpos (show 0 < 2 * (t1 + t2 + 2) + (x - t1 * t2) by grind)
    grind
  have sq : ε * ε < ε := by
    have := Rat.mul_pos εpos (show 0 < 1 - ε by grind)
    grind
  have up := product_above C1 C2 ((t1 - ChannelOptimum.frob C1) * (1/2) + ε)
    ((t2 - ChannelOptimum.frob C2) * (1/2) + ε) (by grind) (by grind)
    (by
      have := Rat.mul_nonneg (show 0 ≤ t1 - ChannelOptimum.frob C1 by grind) (Rat.le_of_lt εpos)
      have := Rat.mul_pos εpos εpos
      grind)
    (by
      have := Rat.mul_nonneg (show 0 ≤ t2 - ChannelOptimum.frob C2 by grind) (Rat.le_of_lt εpos)
      have := Rat.mul_pos εpos εpos
      grind) W hW
  rw [← ex] at up
  have ee : (ChannelOptimum.frob C1 + 2 * ((t1 - ChannelOptimum.frob C1) * (1/2) + ε)) *
      (ChannelOptimum.frob C2 + 2 * ((t2 - ChannelOptimum.frob C2) * (1/2) + ε)) =
      t1 * t2 + 2 * ε * (t1 + t2) + 4 * (ε * ε) := by grind
  rw [ee] at up
  grind

/-- **Il massimo su due registri.** Se per ciascun blocco `Dᵢ = δᵢ²` e
`Fᵢ + 2δᵢ` è somma di due quadrati razionali, il massimo su tutte le porte
isometriche della coppia è `(F₁ + 2δ₁)(F₂ + 2δ₂)`, e una porta prodotto
razionale lo raggiunge. -/
theorem product_maximum (C1 C2 : Op) (δ1 δ2 : Rat) (c1 c2 : Gauss) (p1 : 0 ≤ δ1) (p2 : 0 ≤ δ2)
    (e1 : δ1 * δ1 = ChannelOptimum.detSq C1) (e2 : δ2 * δ2 = ChannelOptimum.detSq C2)
    (n1 : normSq c1 = ChannelOptimum.frob C1 + 2 * δ1)
    (n2 : normSq c2 = ChannelOptimum.frob C2 + 2 * δ2) :
    (∃ U1 U2 : Op, Isometry both (kron U1 U2) ∧ value2 (kron U1 U2) (kron C1 C2) =
        (ChannelOptimum.frob C1 + 2 * δ1) * (ChannelOptimum.frob C2 + 2 * δ2)) ∧
      ∀ W : Mat (Bool × Bool), Isometry both W → value2 W (kron C1 C2) ≤
        (ChannelOptimum.frob C1 + 2 * δ1) * (ChannelOptimum.frob C2 + 2 * δ2) := by
  obtain ⟨⟨U1, i1, v1⟩, _⟩ := ChannelOptimum.gate_maximum C1 δ1 c1 p1 e1 n1
  obtain ⟨⟨U2, i2, v2⟩, _⟩ := ChannelOptimum.gate_maximum C2 δ2 c2 p2 e2 n2
  refine ⟨⟨U1, U2, kron_isometry bits bits U1 U2 i1 i2, ?_⟩, fun W hW => ?_⟩
  · rw [product_value, v1, v2]
  · exact product_upper C1 C2 _ _ ⟨by grind, by grind⟩ ⟨by grind, by grind⟩ W hW

/-! Esempi. -/

theorem pauli_x_dag : dag pauliX = pauliX := by
  funext r c
  cases r <;> cases c <;> decide +kernel

/-- Il blocco della copia dopo un bit flip `1/5` è `P X`, con
`P = diag(4/5, 1/5)`. -/
def flipP : Mat Bool := spread [(4/5, ket false), (1/5, ket true)]

/-- Il blocco della copia dopo un depolarizzante `1/4` è `P X`, con
`P = diag(3/4, 0)`. -/
def depolP : Mat Bool := spread [(3/4, ket false)]

private theorem flipP_positive : Positive bits flipP :=
  spread_positive bits _ fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · decide +kernel
    · rcases List.mem_singleton.mp hp with rfl
      decide +kernel

private theorem depolP_positive : Positive bits depolP :=
  spread_positive bits _ fun p hp => by
    rcases List.mem_singleton.mp hp with rfl
    decide +kernel

/-- **Bit flip su un registro, depolarizzante sull'altro.** Su tutte le
porte isometriche della coppia, anche non prodotto, `V² ≤ 9/16`, e
`X ⊗ X` lo raggiunge: il massimo è un massimo. -/
theorem mixed_pair :
    (∀ W : Mat (Bool × Bool), Isometry both W →
      value2 W (kron (bitFlip (1/5) cross) (depolarize (1/4) cross)) ≤ 9/16) ∧
    Isometry both (kron pauliX pauliX) ∧
    value2 (kron pauliX pauliX) (kron (bitFlip (1/5) cross) (depolarize (1/4) cross)) = 9/16 := by
  refine ⟨fun W hW => ?_, kron_isometry bits bits _ _ pauli_x_isometry pauli_x_isometry, ?_⟩
  · have h := product_polar bits bits_nodup bits bits_nodup (bitFlip (1/5) cross) flipP pauliX
      (depolarize (1/4) cross) depolP pauliX
      (fun r _ c _ => by cases r <;> cases c <;> decide +kernel) flipP_positive
      (by rw [pauli_x_dag]; exact pauli_x_isometry)
      (fun r _ c _ => by cases r <;> cases c <;> decide +kernel)
      (fun r _ c _ => by cases r <;> cases c <;> decide +kernel) depolP_positive
      (by rw [pauli_x_dag]; exact pauli_x_isometry)
      (fun r _ c _ => by cases r <;> cases c <;> decide +kernel) W hW
    have t : ((tr bits flipP).re * (tr bits depolP).re) *
        ((tr bits flipP).re * (tr bits depolP).re) = 9/16 := by decide +kernel
    rw [t] at h
    exact h
  · rw [product_value]
    decide +kernel

/-- Flip di fase correlato: con probabilità `p` agisce `Z ⊗ Z`. -/
def twinKraus (p : Rat) : Kraus (Bool × Bool) :=
  [(1 - p, one), (p, fun r c => if r = c then (if r.1 = r.2 then 1 else -1) else 0)]

/-- `|b₁ b₂⟩`. -/
def ket2 (b : Bool × Bool) : Vec (Bool × Bool) := fun x => if x = b then 1 else 0

/-- Il blocco fra `|00⟩` e `|01⟩` dopo il flip di fase correlato `1/5`. -/
def twinBlock : Mat (Bool × Bool) :=
  apply both (twinKraus (1/5)) (outer (ket2 (false, false)) (ket2 (false, true)))

/-- **Due registri di un qubit.** Dopo due canali indipendenti, il blocco
fra `|00⟩` e `|11⟩` è `C₁ ⊗ C₂`, con `Cᵢ` il blocco del canale `i` fra
`|0⟩` e `|1⟩`: quello a cui si applicano `product_lower`, `product_upper`
e `product_maximum`. -/
theorem independent_qubits (ks1 ks2 : Kraus Bool) :
    apply both (kronKraus ks1 ks2) (outer (ket2 (false, false)) (ket2 (true, true))) =
      kron (apply bits ks1 cross) (apply bits ks2 cross) := by
  have k : ∀ a b : Bool, ket2 (a, b) = fun x => ket a x.1 * ket b x.2 := by
    intro a b
    funext x
    obtain ⟨x1, x2⟩ := x
    cases a <;> cases b <;> cases x1 <;> cases x2 <;> decide +kernel
  have c : outer (ket false) (ket true) = cross := by
    funext r c
    cases r <;> cases c <;> decide +kernel
  rw [k, k]
  show apply (pairs bits bits) _ _ = _
  rw [independent_block, c]

/-- Il limite superiore enunciato sui canali: per due canali indipendenti di
un qubit, nessuna porta isometrica sulla coppia supera il prodotto di due
razionali sopra i tagli dei due blocchi. -/
theorem independent_upper (ks1 ks2 : Kraus Bool) (t1 t2 : Rat)
    (a1 : Above (apply bits ks1 cross) t1) (a2 : Above (apply bits ks2 cross) t2)
    (W : Mat (Bool × Bool)) (hW : Isometry both W) :
    value2 W (apply both (kronKraus ks1 ks2)
      (outer (ket2 (false, false)) (ket2 (true, true)))) ≤ t1 * t2 := by
  rw [independent_qubits]
  exact product_upper _ _ t1 t2 a1 a2 W hW

/-- `1 ⊗ X`. -/
def flipSecond : Mat (Bool × Bool) := kron one pauliX

theorem twin_complete : Complete both (twinKraus (1/5)) := by
  intro r _ c _
  obtain ⟨r1, r2⟩ := r
  obtain ⟨c1, c2⟩ := c
  cases r1 <;> cases r2 <;> cases c1 <;> cases c2 <;> decide +kernel

private theorem one_isometry : Isometry bits (one : Mat Bool) :=
  isometry_of_complete bits bits_nodup one fun r _ c _ => by
    cases r <;> cases c <;> decide +kernel

private theorem flip_second_isometry : Isometry both flipSecond :=
  kron_isometry bits bits _ _ one_isometry pauli_x_isometry

private theorem flip_second_dag : dag flipSecond = flipSecond := by
  funext r c
  obtain ⟨r1, r2⟩ := r
  obtain ⟨c1, c2⟩ := c
  cases r1 <;> cases r2 <;> cases c1 <;> cases c2 <;> decide +kernel

/-- **Un canale correlato.** Dopo il flip di fase correlato `1/5`, fra due
parole che differiscono in un bit, ogni porta isometrica sulla coppia ha
`V² ≤ 9/25`, e `1 ⊗ X` lo raggiunge. Il canale è completo e non è un
prodotto di canali sui due registri. -/
theorem twin_phase :
    Complete both (twinKraus (1/5)) ∧
    (∀ W : Mat (Bool × Bool), Isometry both W → value2 W twinBlock ≤ 9/25) ∧
    Isometry both flipSecond ∧ value2 flipSecond twinBlock = 9/25 := by
  refine ⟨twin_complete, fun W hW => ?_, flip_second_isometry, by decide +kernel⟩
  have nd : both.Nodup := by decide
  have pos : Positive both (spread [((3/5 : Rat), ket2 (false, false))]) :=
    spread_positive both _ fun p hp => by
      rcases List.mem_singleton.mp hp with rfl
      decide +kernel
  have h := polar_upper both nd twinBlock (spread [((3/5 : Rat), ket2 (false, false))])
    flipSecond
    (fun r _ c _ => by
      obtain ⟨r1, r2⟩ := r
      obtain ⟨c1, c2⟩ := c
      cases r1 <;> cases r2 <;> cases c1 <;> cases c2 <;> decide +kernel)
    pos (by rw [flip_second_dag]; exact flip_second_isometry)
    (fun r _ c _ => by
      obtain ⟨r1, r2⟩ := r
      obtain ⟨c1, c2⟩ := c
      cases r1 <;> cases r2 <;> cases c1 <;> cases c2 <;> decide +kernel) W hW
  have t : (tr both (spread [((3/5 : Rat), ket2 (false, false))])).re *
      (tr both (spread [((3/5 : Rat), ket2 (false, false))])).re = 9/25 := by decide +kernel
  rw [t] at h
  exact h

/-- **I due limiti attorno al valore.** La non raggiungibilità non è
enunciata. Due canali `kicked` indipendenti. Ogni
prodotto `q₁ q₂` con `qᵢ` sotto `3/8 + √2/4` è superato da una porta
prodotto razionale, e nessuna porta isometrica sulla coppia, anche non
prodotto, supera `t₁ t₂` con `tᵢ` sopra `3/8 + √2/4`. L'estremo superiore
su tutte le porte è `(3/8 + √2/4)²`. -/
theorem kicked_pair :
    (∀ q1 q2 : Rat, 0 ≤ q1 → 0 ≤ q2 → (q1 < 3/8 ∨ (q1 - 3/8) * (q1 - 3/8) < 1/8) →
      (q2 < 3/8 ∨ (q2 - 3/8) * (q2 - 3/8) < 1/8) →
      ∃ U1 U2 : Op, Isometry both (kron U1 U2) ∧
        q1 * q2 < value2 (kron U1 U2) (kron kickedBlock kickedBlock)) ∧
    ∀ t1 t2 : Rat, 3/8 ≤ t1 → 1/8 ≤ (t1 - 3/8) * (t1 - 3/8) → 3/8 ≤ t2 →
      1/8 ≤ (t2 - 3/8) * (t2 - 3/8) → ∀ W : Mat (Bool × Bool), Isometry both W →
        value2 W (kron kickedBlock kickedBlock) ≤ t1 * t2 := by
  have inv := ChannelOptimum.kicked_invariants
  refine ⟨fun q1 q2 h1 h2 b1 b2 => ?_, fun t1 t2 l1 s1 l2 s2 W hW => ?_⟩
  · obtain ⟨U1, i1, v1⟩ := (ChannelOptimum.kicked_cut q1).mp b1
    obtain ⟨U2, i2, v2⟩ := (ChannelOptimum.kicked_cut q2).mp b2
    refine ⟨U1, U2, kron_isometry bits bits U1 U2 i1 i2, ?_⟩
    rw [product_value]
    have a := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt v2) h1
    have b := Rat.mul_lt_mul_of_pos_right v1 (show 0 < value U2 kickedBlock by grind)
    grind
  · refine product_upper kickedBlock kickedBlock t1 t2 ⟨?_, ?_⟩ ⟨?_, ?_⟩ W hW <;>
      rw [inv.1] <;> try rw [inv.2]
    all_goals grind

/-- La matrice polare del blocco dopo `halved`: `W†W = 3/4`. -/
def halvedPolar : Op := fun r c =>
  if r then (if c then ⟨-1/4, 1/4⟩ else ⟨3/4, 1/4⟩)
  else (if c then ⟨-1/4, -3/4⟩ else ⟨1/4, -1/4⟩)

/-- `(4/3) W ⊗ W`: razionale, isometrica, prodotto di due porte locali
`W/√(3/4)` che razionali non sono. -/
def halvedGate : Mat (Bool × Bool) :=
  fun r c => real (4/3) * (halvedPolar r.1 c.1 * halvedPolar r.2 c.2)

theorem halved_gate_isometry : Isometry both halvedGate :=
  isometry_of_complete both (by decide) halvedGate fun r _ c _ => by
    obtain ⟨r1, r2⟩ := r
    obtain ⟨c1, c2⟩ := c
    cases r1 <;> cases r2 <;> cases c1 <;> cases c2 <;> decide +kernel

/-- **Un massimo che su un registro non c'è.** Due canali `halved`
indipendenti. Ogni porta isometrica sulla coppia ha `V² ≤ 9/16`; la porta
razionale `halvedGate` lo raggiunge; nessun prodotto di porte razionali
locali lo raggiunge, perché su un registro `3/4` non è raggiunto
(`Universe.ChannelOptimum.halved_strict`). -/
theorem halved_pair :
    (∀ W : Mat (Bool × Bool), Isometry both W →
      value2 W (kron halvedBlock halvedBlock) ≤ 9/16) ∧
    Isometry both halvedGate ∧ value2 halvedGate (kron halvedBlock halvedBlock) = 9/16 ∧
    ∀ U1 U2 : Op, Isometry bits U1 → Isometry bits U2 →
      value2 (kron U1 U2) (kron halvedBlock halvedBlock) < 9/16 := by
  have inv := ChannelOptimum.halved_invariants
  refine ⟨fun W hW => ?_, halved_gate_isometry, by decide +kernel, fun U1 U2 i1 i2 => ?_⟩
  · have h := product_upper halvedBlock halvedBlock (3/4) (3/4)
      ⟨by rw [inv.1]; decide +kernel, by rw [inv.1, inv.2]; decide +kernel⟩
      ⟨by rw [inv.1]; decide +kernel, by rw [inv.1, inv.2]; decide +kernel⟩ W hW
    have e : (3/4 : Rat) * (3/4) = 9/16 := by decide +kernel
    rwa [e] at h
  · rw [product_value]
    have s1 := ChannelOptimum.halved_strict U1 i1
    have s2 := ChannelOptimum.halved_strict U2 i2
    have x0 : 0 ≤ value U1 halvedBlock := normSq_nonneg _
    have a := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt s2) x0
    grind

end Universe.ProductOptimum
