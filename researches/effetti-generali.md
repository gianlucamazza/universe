# Effetti non diagonali: quattro calibrazioni

Estendiamo [il caso diagonale](born.md) agli effetti razionali qualsiasi di un qubit. È la tappa 3 di `plans/universe-2.md`.

## La domanda

Un effetto è una matrice hermitiana

```
E = [[p, c], [conj c, q]],   p, q ∈ ℚ,   c = re + i·im ∈ ℚ(i),
```

con `0 ≤ E ≤ I`. Per una matrice 2×2 questo equivale a

```
0 ≤ p ≤ 1,   0 ≤ q ≤ 1,   |c|² ≤ p q,   |c|² ≤ (1 − p)(1 − q).
```

Una risposta è una funzione `f` dagli effetti ai razionali. Si chiede solo l'additività: `f(E + F) = f(E) + f(F)` quando `E`, `F` ed `E + F` sono effetti. Sugli effetti diagonali basta calibrare `I` e un proiettore. Quali dati restano liberi fuori dalla diagonale?

## Il risultato

Servono quattro valori, e bastano. Le calibrazioni sono `I`, `Π₀ = diag(1, 0)`, `(I + X)/2` e `(I + Y)/2`. Per ogni effetto

```
f(E) = p f(Π₀) + q (f(I) − f(Π₀))
     + re (2 f((I+X)/2) − f(I)) − im (2 f((I+Y)/2) − f(I)).
```

Il segno meno viene dalla convenzione: `(I + Y)/2` ha fuori diagonale `−i/2`. Due risposte additive che coincidono sui quattro effetti coincidono ovunque. Non si usano positività, normalizzazione o continuità.

Con `f(I) = 1` la formula diventa la regola della traccia. Posto

```
x = 2 f((I+X)/2) − 1,   y = 2 f((I+Y)/2) − 1,   z = 2 f(Π₀) − 1,
```

si ha `f(E) = Tr(ρ E)` con `ρ = (I + x X + y Y + z Z)/2`, cioè

```
f(E) = (p + q + z (p − q))/2 + x re − y im.
```

La positività vincola i dati. Se `f ≥ 0` sugli effetti e `f(I) = 1`, allora `x² + y² + z² ≤ 1`. Viceversa ogni vettore razionale nella palla dà una risposta additiva, normalizzata e non negativa. I dati liberi sono quindi esattamente i punti razionali della palla di Bloch: tre parametri.

Tre calibrazioni non bastano. Le risposte con vettori `(0, 0, 0)` e `(0, 1, 0)` sono additive, normalizzate e non negative. Coincidono su `I`, `Π₀` e `(I + X)/2`. Su `(I + Y)/2` valgono `1/2` e `1`.

![Quattro calibrazioni fissano la risposta; i dati liberi sono i punti della palla di Bloch](../papers/figures/calibrazioni.svg)

## Idea della prova

**Omogeneità.** Per un effetto `A` e `0 ≤ s ≤ 1` razionale, `s A` è un effetto. La funzione `s ↦ f(s A)` è additiva sull'intervallo. Il lemma del caso diagonale dà `f(s A) = s f(A)`: si sommano copie di `A/d`, dove `d` è il denominatore di `s`. È algebra, perché gli scalari sono razionali.

**Staccare `X`.** Sia `D` l'effetto `E` con la parte reale di `c` azzerata. Se `re ≥ 0` vale

```
E/4 + (re/4) I = D/4 + (re/2) (I + X)/2.
```

I quattro addendi e la somma sono effetti. L'additività sui due lati e l'omogeneità danno `f(E) = f(D) + re (2 f((I+X)/2) − f(I))`. Se `re ≤ 0` si spostano i due termini di calibrazione sul lato opposto, con `−re`.

**Staccare `Y`.** La rotazione `(re, im) ↦ (im, −re)` conserva effetti e somme e porta `(I + X)/2` in `(I + Y)/2`. Il passo precedente, applicato a `f` composta con la rotazione, toglie la parte immaginaria. Resta un effetto diagonale, e lì vale il teorema già dimostrato.

**Palla di Bloch.** Sia `r² = x² + y² + z²` e `t = 2/(1 + r²)`. La matrice `(I − t (x X + y Y + z Z))/2` è un effetto per ogni vettore razionale, perché `t² r² ≤ 1`. La risposta vale `(1 − r²)/(2 (1 + r²))`. È non negativa solo se `r² ≤ 1`. Non serve normalizzare il vettore, quindi non servono radici. Il viceversa è la disuguaglianza di Cauchy–Schwarz, scritta con l'identità di Lagrange.

## Evidenza e limiti

Il modulo Lean è [`Universe/EffectsGeneral.lean`](../Universe/EffectsGeneral.lean). Dipende solo da `propext`, `Classical.choice` e `Quot.sound`.

- `Universe.EffectsGeneral.Valid` è la condizione `0 ≤ E ≤ I`. `Universe.EffectsGeneral.valid_iff_normSq` la riscrive con il modulo quadro di `ℚ(i)`.
- `Universe.EffectsGeneral.smul_valid` e `Universe.EffectsGeneral.homogeneous` sono l'omogeneità razionale.
- `Universe.EffectsGeneral.restrict_diagonal` e `Universe.EffectsGeneral.diagonal` riportano gli effetti diagonali a `Universe.Effects.diagonal`.
- `Universe.EffectsGeneral.peel` stacca la parte lungo `X`.
- `Universe.EffectsGeneral.linear` è la formula con quattro calibrazioni. `Universe.EffectsGeneral.unique` è l'unicità.
- `Universe.EffectsGeneral.born` è la forma `Tr(ρ E)` per una risposta normalizzata. `Universe.EffectsGeneral.response` è quella traccia, con `Universe.EffectsGeneral.response_additive`, `Universe.EffectsGeneral.response_unit` e `Universe.EffectsGeneral.response_calibrations`.
- `Universe.EffectsGeneral.bloch_ball` ricava `x² + y² + z² ≤ 1` dalla positività. `Universe.EffectsGeneral.response_nonneg` è il viceversa. `Universe.EffectsGeneral.state_iff` li unisce.
- `Universe.EffectsGeneral.realized` dice che ogni punto razionale della palla è realizzato. `Universe.EffectsGeneral.three_not_enough` è la coppia che differisce su `(I + Y)/2`.

Il controesempio diagonale `Universe.Effects.nonunique` resta com'era. È il caso `z = 1` contro `z = −1`.

Il codice Python è [`universe/effects_general.py`](../universe/effects_general.py), con le prove in [`tests/test_effects_general.py`](../tests/test_effects_general.py). I test enumerano gli effetti con coordinate multiple di `1/4`, anche con fuori diagonale negativo o immaginario. Controllano l'additività su tutte le coppie ammesse, la ricostruzione dalle quattro calibrazioni e il bordo della palla. Sono controlli su un insieme finito. Il teorema è quello di Lean.

Limiti:

- Vale per un qubit. Il qutrit, con nove calibrazioni, è in [effetti-qutrit.md](effetti-qutrit.md); la dimensione generale resta aperta.
- Effetti e risposte sono razionali. Uno stato con vettore di Bloch irrazionale non è una risposta di questo tipo. Sugli effetti reali l'additività da sola non basta: lì serve la positività, o la continuità.
- Il teorema non dice quale stato usare. Le calibrazioni restano ipotesi. Per lo stato campione `α = 3/5`, `β = −4i/5` il vettore è `(0, −24/25, −7/25)`, ma il legame fra lo stato e la risposta non è derivato.
- La condizione `0 ≤ E ≤ I` è scritta con i determinanti. L'equivalenza con la positività dell'operatore non è formalizzata.

## Che cosa è noto

Il risultato non è nuovo. È il passo razionale della prova di Busch (2003) del teorema di Gleason per gli effetti, qui nel caso del qubit: l'additività sugli effetti dà la linearità sui coefficienti razionali. Busch usa poi la positività per passare ai reali. Caves, Fuchs, Manne e Renes (2004) danno una derivazione elementare sulle POVM. Il contributo di questa nota è la verifica formale, senza Mathlib, su `ℚ(i)`, e la forma esplicita dei dati di calibrazione.

## Fonti

- P. Busch, «Quantum states and generalized observables: a simple proof of Gleason's theorem», _Phys. Rev. Lett._ 91, 120403 (2003), arXiv:quant-ph/9909073.
- C. M. Caves, C. A. Fuchs, K. K. Manne, J. M. Renes, «Gleason-type derivations of the quantum probability rule for generalized measurements», _Found. Phys._ 34, 193 (2004).
- A. M. Gleason, «Measures on the closed subspaces of a Hilbert space», _J. Math. Mech._ 6, 885 (1957).
