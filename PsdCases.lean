/-
Stampa i casi di `psd-cases.txt`: matrici razionali di Gauss di dimensione
da 0 a 5, generate da una ricorrenza lineare fissa, ciascuna con il verdetto
di `Universe.PsdDecision.psd`, di `Universe.PsdShrink.shrink` e di
`Universe.PrincipalMinors.minorsB`, e con il determinante
`Universe.PrincipalMinors.minor` su tutti gli indici.
Riga: `n | re im re im ... | psd shrink minors | det.re det.im`.
-/
import Universe.PrincipalMinors
import Universe.PsdShrink

open Universe.Ring Universe.PsdDecision Universe.PsdShrink Universe.PrincipalMinors
open Universe.VisibilityBounds (Matrix)

abbrev Table := Array (Array Gauss)

def entry (t : Table) (i j : Nat) : Gauss := (t.getD i #[]).getD j 0

def toMatrix (n : Nat) (t : Table) : Matrix n := fun i j => entry t i.val j.val

def table (n : Nat) (f : Nat → Nat → Gauss) : Table :=
  Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n => f i.val j.val

/-- Un intero fra -3 e 3, dalla ricorrenza `s ↦ 1103515245 s + 12345 mod 2^31`. -/
def draw : StateM Nat Int := do
  modify fun s => (s * 1103515245 + 12345) % 2147483648
  return Int.ofNat ((← get) / 65536 % 7) - 3

def drawGauss : StateM Nat Gauss := do
  let a ← draw
  let b ← draw
  return ⟨a, b⟩

def drawTable (rows cols : Nat) : StateM Nat Table := do
  let mut t : Table := #[]
  for _ in [0:rows] do
    let mut row : Array Gauss := #[]
    for _ in [0:cols] do
      row := row.push (← drawGauss)
    t := t.push row
  return t

def scale (q : Rat) (t : Table) : Table := t.map fun row => row.map fun z => ⟨q, 0⟩ * z

/-- Hermitiana con diagonale spostata di `shift`. -/
def hermitian (n : Nat) (shift : Rat) : StateM Nat Table := do
  let u ← drawTable n n
  return table n fun i j =>
    if i = j then ⟨(entry u i i).re + shift, 0⟩
    else if i < j then entry u i j
    else (entry u j i).conj

/-- Matrice di Gram `B† B` con `B` di `r` righe: positiva, di rango al più `r`. -/
def gram (n r : Nat) : StateM Nat Table := do
  let b ← drawTable r n
  return table n fun i j =>
    (List.range r).foldl (fun a k => a + (entry b k i).conj * entry b k j) 0

def bump (n : Nat) (t : Table) (p q : Nat) (z : Gauss) : Table :=
  table n fun i j => if i = p ∧ j = q then entry t i j + z else entry t i j

def clear (n : Nat) (t : Table) (p : Nat) : Table :=
  table n fun i j => if i = p ∨ j = p then 0 else entry t i j

def cases (n : Nat) : StateM Nat (List Table) := do
  let mut out : List Table := []
  for c in [0:16] do
    let h ← hermitian n (Int.ofNat (2 * (c % 4)))
    out := scale (1 / (1 + Int.ofNat (c % 3))) h :: out
  for c in [0:16] do
    let g ← gram n (c % (n + 1))
    out := scale (1 / (1 + Int.ofNat (c % 5))) g :: out
  for c in [0:16] do
    let g ← gram n (c % (n + 1))
    let eps : Rat := if c % 4 = 0 then -1 / 7 else if c % 4 = 1 then 1 / 7
      else if c % 4 = 2 then -1 / 1000000007 else 1 / 1000000007
    out := bump n g (c % n) (c % n) ⟨eps, 0⟩ :: out
  for c in [0:8] do
    let g ← gram n n
    let p := c % n
    let z := clear n g p
    let q := (p + 1 + c / n) % n
    out := (if c % 2 = 0 ∨ p = q then z
      else bump n (bump n z p q Gauss.i) q p (-Gauss.i)) :: out
  for c in [0:4] do
    let g ← gram n n
    out := bump n g (c % n) ((c + 1) % n) ⟨1, 1⟩ :: out
  return out.reverse

def bit (b : Bool) : String := if b then "1" else "0"

def line (n : Nat) (t : Table) : String :=
  let A := toMatrix n t
  let entries := String.intercalate " " <|
    (List.range n).flatMap fun i => (List.range n).flatMap fun j =>
      [toString (entry t i j).re, toString (entry t i j).im]
  let d := minor A (List.finRange n)
  s!"{n} | {entries} | {bit (psd A)} {bit (shrink n A)} {bit (minorsB A)} | {d.re} {d.im}"

def main : IO Unit := do
  IO.println (line 0 #[])
  let mut seed := 20261225
  for n in [1:6] do
    let (ts, s) := (cases n).run seed
    seed := s
    for t in ts do
      IO.println (line n t)
