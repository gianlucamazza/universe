# Effetti del qutrit: nove calibrazioni

Estendiamo [il caso del qubit](effetti-generali.md) alla dimensione tre. È la voce «dimensioni maggiori» della fase 3 di `plans/scientific-roadmap.md`.

## La domanda

Una matrice hermitiana 3×3 su `ℚ(i)` ha nove coordinate razionali:

```
E = [[d0,       c01,      c02],
     [conj c01, d1,       c12],
     [conj c02, conj c12, d2 ]],   dk ∈ ℚ,   ckl = rkl + i·ikl ∈ ℚ(i).
```

Un effetto soddisfa `0 ≤ ⟨v, E v⟩ ≤ ⟨v, v⟩` per ogni vettore `v` di `ℚ(i)³`. Una risposta è una funzione `f` dagli effetti ai razionali. Si chiede solo l'additività: `f(E + F) = f(E) + f(F)` quando `E`, `F` ed `E + F` sono effetti. È la stessa ipotesi del qubit. Per il qubit bastano quattro calibrazioni. Quante ne servono qui, e quali dati restano liberi?

## Il risultato

Servono nove valori, e bastano. Le calibrazioni sono

- `I`, `Π₀ = diag(1, 0, 0)`, `Π₁ = diag(0, 1, 0)`;
- per ogni coppia `k < l`, il proiettore `Xkl` su `(e_k + e_l)/√2` e il proiettore `Ykl` su `(e_k + i e_l)/√2`.

`Xkl` ha `1/2` nelle posizioni `(k, k)`, `(l, l)`, `(k, l)`. `Ykl` ha `−i/2` in `(k, l)`, come `(I + Y)/2` nel qubit. Per ogni effetto

```
f(E) = d0 f(Π₀) + d1 f(Π₁) + d2 (f(I) − f(Π₀) − f(Π₁))
     + r01 (2 f(X01) − f(Π₀) − f(Π₁)) − i01 (2 f(Y01) − f(Π₀) − f(Π₁))
     + r02 (2 f(X02) − f(I) + f(Π₁))  − i02 (2 f(Y02) − f(I) + f(Π₁))
     + r12 (2 f(X12) − f(I) + f(Π₀))  − i12 (2 f(Y12) − f(I) + f(Π₀)).
```

Due risposte additive che coincidono sui nove effetti coincidono ovunque. Non si usano positività, normalizzazione o continuità.

La formula è la regola della traccia, `f(E) = Tr(ρ E)`, con `ρ` hermitiana letta dalle calibrazioni:

```
ρ00 = f(Π₀),   ρ11 = f(Π₁),   ρ22 = f(I) − f(Π₀) − f(Π₁),
ρ01 = f(X01) − (ρ00 + ρ11)/2 + i ((ρ00 + ρ11)/2 − f(Y01)),
ρ02 = f(X02) − (ρ00 + ρ22)/2 + i ((ρ00 + ρ22)/2 − f(Y02)),
ρ12 = f(X12) − (ρ11 + ρ22)/2 + i ((ρ11 + ρ22)/2 − f(Y12)).
```

La traccia di `ρ` è `f(I)`. Qui `ρ` è una matrice hermitiana qualsiasi: non è ancora uno stato. Viceversa ogni `ρ` razionale dà una risposta additiva, e le sue calibrazioni restituiscono `ρ`. I nove valori sono quindi liberi.

La positività vincola i dati. La risposta `Tr(ρ ·)` è non negativa su ogni effetto se e solo se i sette minori principali di `ρ` sono non negativi:

```
ρ00 ≥ 0,   ρ11 ≥ 0,   ρ22 ≥ 0,
|ρ01|² ≤ ρ00 ρ11,   |ρ02|² ≤ ρ00 ρ22,   |ρ12|² ≤ ρ11 ρ22,
det ρ ≥ 0.
```

Sono disuguaglianze polinomiali di grado al più tre. Non servono radici né autovalori. Le due direzioni sono dimostrate: i minori non negativi equivalgono a `⟨v, ρ v⟩ ≥ 0` su ogni vettore razionale. Con `f(I) = 1` i dati liberi sono otto parametri razionali in questa regione.

Otto calibrazioni non bastano. Sia `ρ = I/3` e sia `ρ'` uguale a `I/3` più `i/3` nella posizione `(1, 2)`. Le due risposte sono additive, normalizzate e non negative. Coincidono su `I`, `Π₀`, `Π₁`, `X01`, `Y01`, `X02`, `Y02`, `X12`. Su `Y12` valgono `1/3` e `0`.

### Numeri esatti

Lo stato puro del vettore `(1, 2i, 2)/3` ha

```
ρ = (1/9) [[1, −2i, 2], [2i, 4, 4i], [2, −4i, 4]].
```

Le sue nove calibrazioni, nell'ordine `I`, `Π₀`, `Π₁`, `X01`, `Y01`, `X02`, `Y02`, `X12`, `Y12`, sono

```
1,  1/9,  4/9,  5/18,  1/2,  1/2,  5/18,  4/9,  0.
```

Ogni risposta additiva con questi nove valori vale `13/81` sull'effetto con tutte le nove coordinate reali uguali a `1/9`, cioè `|w⟩⟨w|` con `w = (1, 1, 1)/3`. Infatti `|⟨v, w⟩|² = |3 + 2i|²/81`.

## Differenze dal qubit

Il conteggio è lo stesso: `d²` calibrazioni, quattro per `d = 2` e nove per `d = 3`. Il meccanismo è lo stesso. Cambiano due cose.

- La regione di positività non è una palla. Per il qubit è una sola disuguaglianza quadratica, `x² + y² + z² ≤ 1`. Per il qutrit sono sette disuguaglianze, e il determinante è cubico.
- L'azzeramento di una coordinata fuori diagonale non conserva gli effetti. La matrice con tutti gli elementi uguali a `1/3` è un effetto. Se si azzera l'elemento `(0, 1)` il determinante diventa `−1/27`. La prova del qubit, che stacca una coordinata alla volta, non si trasporta. Serve una decomposizione unica con pesi non negativi.

Il qubit è il blocco `{0, 1}` del qutrit. La condizione con i determinanti usata nella nota sul qubit coincide con la positività dell'operatore sui vettori razionali. Questo chiude un limite dichiarato in quella nota.

## Idea della prova

**Combinazioni.** Siano `c₁, …, cₙ` pesi razionali non negativi di somma al più uno, ed `E₁, …, Eₙ` effetti. Allora `Σ cⱼ Eⱼ` è un effetto, e così ogni somma parziale. L'additività e l'omogeneità razionale, che viene dal lemma del caso diagonale, danno `f(Σ cⱼ Eⱼ) = Σ cⱼ f(Eⱼ)`.

**Complementi.** Per un effetto `B` vale `f(I − B) = f(I) − f(B)`. Per `−1 ≤ s ≤ 1` si ha

```
s (2B − I) + I = (1 + s) B + (1 − s) (I − B),
```

con due pesi non negativi. Non serve distinguere il segno di `s`.

**Decomposizione.** Le coordinate fuori diagonale di un effetto stanno in `[−1/2, 1/2]`. La parte reale `rkl` moltiplica `2 Xkl − I + Πm`, dove `m` è il terzo indice. Sommando si ottiene

```
E + 7 I = Σk ek Πk + Σj ((1 + sj) Bj + (1 − sj) (I − Bj)),
```

dove `Bj` percorre i sei proiettori, `sj` è `rkl` oppure `−ikl`, ed `ek = dk + 1 + rlm − ilm`, con `(l, m)` la coppia opposta a `k`. Tutti i pesi sono non negativi. Dividendo per 32 i pesi sommano al più a uno sui due lati. Il passo precedente dà la formula.

**Positività, verso facile.** Per ogni vettore razionale `v`, la matrice `|v⟩⟨v|/(1 + ⟨v, v⟩)` è un effetto, per Cauchy–Schwarz scritta con l'identità di Lagrange. Non si normalizza `v`, quindi non servono radici. La risposta su di essa è `⟨v, ρ v⟩/(1 + ⟨v, v⟩)`.

**Minori.** Se `ρ00 > 0`, allora `ρ00 ⟨v, ρ v⟩` è un modulo quadro più la forma 2×2 del complemento di Schur `S`. Il determinante di `S` è `ρ00 det ρ`. Se `ρ00 = 0`, i minori di ordine due azzerano la prima riga. In entrambi i casi si ricade nella forma 2×2, dove il criterio è elementare.

**Traccia di due matrici positive.** Se `ρ00 > 0` si ha `ρ00 ρ = |w⟩⟨w| + S`, con `w` la prima colonna di `ρ`. Quindi `ρ00 Tr(ρ E) = ⟨w, E w⟩ + Tr(S E)`. L'ultimo termine è una traccia 2×2, non negativa per Cauchy–Schwarz e per la disuguaglianza fra media aritmetica e geometrica, senza radici.

## Evidenza e limiti

Il modulo Lean è [`Universe/EffectsQutrit.lean`](../Universe/EffectsQutrit.lean). Dipende solo da `propext`, `Classical.choice` e `Quot.sound`.

- `Universe.EffectsQutrit.Herm` e `Universe.EffectsQutrit.Vec` sono le nove e le sei coordinate. `Universe.EffectsQutrit.quad` è `⟨v, E v⟩` e `Universe.EffectsQutrit.norm` è `⟨v, v⟩`. `Universe.EffectsQutrit.Valid` è `0 ≤ E ≤ I` sui vettori razionali. `Universe.EffectsQutrit.Additive` è l'ipotesi.
- `Universe.EffectsQutrit.smul_valid` e `Universe.EffectsQutrit.homogeneous` sono l'omogeneità razionale. `Universe.EffectsQutrit.compl_valid` e `Universe.EffectsQutrit.compl_value` trattano il complemento.
- `Universe.EffectsQutrit.comb_valid` e `Universe.EffectsQutrit.comb_value` sono il passo sulle combinazioni. `Universe.EffectsQutrit.bounds` limita le coordinate di un effetto.
- `Universe.EffectsQutrit.linear` è la formula con nove calibrazioni. `Universe.EffectsQutrit.unique` è l'unicità.
- `Universe.EffectsQutrit.born` è la forma `Tr(ρ E)`. `Universe.EffectsQutrit.tr` è la traccia e `Universe.EffectsQutrit.density` è `ρ`. `Universe.EffectsQutrit.density_trace` dà la traccia di `ρ`. `Universe.EffectsQutrit.tr_additive` e `Universe.EffectsQutrit.density_tr` dicono che i nove valori sono liberi.
- `Universe.EffectsQutrit.proj` è `|v⟩⟨v|`. `Universe.EffectsQutrit.tr_proj`, `Universe.EffectsQutrit.quad_proj`, `Universe.EffectsQutrit.cauchy` e `Universe.EffectsQutrit.ray_valid` servono al verso facile.
- `Universe.EffectsQutrit.Pos` sono i sette minori, con `Universe.EffectsQutrit.det`. `Universe.EffectsQutrit.psd_pos` e `Universe.EffectsQutrit.pos_psd` sono le due direzioni. `Universe.EffectsQutrit.psd_iff` le unisce. `Universe.EffectsQutrit.valid_iff` riscrive gli effetti con i minori di `E` e di `I − E`.
- `Universe.EffectsQutrit.form_minors`, `Universe.EffectsQutrit.form_nonneg` e `Universe.EffectsQutrit.form_trace` sono il caso 2×2. `Universe.EffectsQutrit.tr_nonneg` è la traccia di due matrici positive.
- `Universe.EffectsQutrit.state_iff` è il criterio di positività della risposta. `Universe.EffectsQutrit.density_pos` lo applica a una risposta additiva e non negativa. `Universe.EffectsQutrit.realized` dice che ogni `ρ` ammessa di traccia uno è realizzata.
- `Universe.EffectsQutrit.eight_not_enough` è la coppia che differisce su `Y12`.
- `Universe.EffectsQutrit.sample_proj`, `Universe.EffectsQutrit.sample_calibrations` e `Universe.EffectsQutrit.reference_point` sono i numeri esatti. `Universe.EffectsQutrit.flat_valid` dice che l'effetto di prova è un effetto.
- `Universe.EffectsQutrit.embed_valid` e `Universe.EffectsQutrit.restrict_qubit` legano il blocco `{0, 1}` a `Universe.EffectsGeneral.Valid` e a `Universe.EffectsGeneral.Additive`.

Il codice Python è [`universe/effects_qutrit.py`](../universe/effects_qutrit.py), con le prove in [`tests/test_effects_qutrit.py`](../tests/test_effects_qutrit.py). I test ricostruiscono `ρ` dalle nove calibrazioni su stati razionali casuali. Controllano la forma della traccia su effetti casuali e con nove valori arbitrari. Confrontano il criterio dei minori con i coefficienti del polinomio caratteristico e con un vettore testimone esplicito. Sono controlli su campioni finiti. Il teorema è quello di Lean.

Limiti:

- Vale per `d = 3`. La dimensione qualsiasi, con `d²` calibrazioni ma senza criterio dei minori, è in [effetti-dimensione.md](effetti-dimensione.md). L'argomento delle combinazioni non dipende da `d`, e suggerisce `d²` calibrazioni. Il criterio dei minori è scritto a mano per `d = 3`.
- `Universe.EffectsQutrit.eight_not_enough` toglie una calibrazione, `Y12`. Per le altre otto la coppia analoga è controllata solo in Python.
- Effetti, vettori e risposte sono razionali. Una `ρ` con elementi irrazionali non è una risposta di questo tipo. Sugli effetti reali l'additività da sola non basta: lì serve la positività, o la continuità.
- La positività è verificata sui vettori di `ℚ(i)³`. L'equivalenza con la positività su `ℂ³` è classica, ma non è formalizzata.
- Il teorema non dice quale `ρ` usare. Le calibrazioni restano ipotesi. Il legame fra lo stato e la risposta non è derivato.

## Che cosa è noto

Il risultato non è nuovo. Gleason (1957) parte dai soli proiettori, e il suo teorema vale per `d ≥ 3` ma non per il qubit. Busch (2003) parte da tutti gli effetti, e allora la dimensione non conta: vale anche per `d = 2`. Qui l'ipotesi è quella di Busch, quindi fra qubit e qutrit non cambia la natura del risultato. Cambia solo il conteggio.

Questa nota è l'analogo razionale, senza continuità, del teorema di Busch. Busch chiede valori in `[0, 1]`, normalizzazione e additività numerabile. Dall'additività ricava l'omogeneità razionale. Usa poi la positività per passare ai coefficienti reali. Sugli effetti razionali quel secondo passo non serve. Per questo cadono positività e normalizzazione, e basta l'additività finita. Il prezzo è che `ρ` è solo hermitiana, e che nulla è detto sugli effetti irrazionali.

Sui soli proiettori la razionalità non aiuta. Meyer (1999) mostra che i punti razionali della sfera unitaria di `ℝ³` ammettono una colorazione 0/1 con un solo 1 in ogni terna ortogonale. Non è della forma `Tr(ρ ·)`. L'ipotesi sugli effetti è quindi essenziale. Questo fatto è citato, non formalizzato.

Il contributo della nota è la verifica formale, senza Mathlib, su `ℚ(i)`: la forma esplicita delle nove calibrazioni e il criterio dei sette minori senza radici.

## Che cosa resta aperto

- Un criterio con i minori in dimensione `d` qualsiasi. Le `d²` calibrazioni e il criterio di stato con la forma quadratica, `Universe.EffectsState.normalized_state_iff`, sono in [effetti-dimensione.md](effetti-dimensione.md).
- La derivazione delle calibrazioni dallo stato.
- Il passaggio dagli effetti razionali a quelli reali, che richiede un'ipotesi in più.

## Fonti

- P. Busch, «Quantum states and generalized observables: a simple proof of Gleason's theorem», _Phys. Rev. Lett._ 91, 120403 (2003), arXiv:quant-ph/9909073.
- C. M. Caves, C. A. Fuchs, K. K. Manne, J. M. Renes, «Gleason-type derivations of the quantum probability rule for generalized measurements», _Found. Phys._ 34, 193 (2004).
- A. M. Gleason, «Measures on the closed subspaces of a Hilbert space», _J. Math. Mech._ 6, 885 (1957).
- D. A. Meyer, «Finite precision measurement nullifies the Kochen–Specker theorem», _Phys. Rev. Lett._ 83, 3751 (1999), arXiv:quant-ph/9905080.
