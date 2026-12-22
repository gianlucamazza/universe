# Effetti in dimensione qualsiasi: n² calibrazioni

Estendiamo [il caso del qutrit](effetti-qutrit.md) a ogni dimensione `n`. È la voce «dimensione generale» della fase 3 di `plans/scientific-roadmap.md`.

## La domanda

Una matrice `n × n` su `ℚ(i)` è hermitiana se `E(l, k)` è il coniugato di `E(k, l)`. Ha `n²` coordinate razionali: `n` sulla diagonale e, per ogni coppia `k < l`, parte reale e immaginaria di `E(k, l)`. Un effetto è una matrice hermitiana con `0 ≤ ⟨v, E v⟩ ≤ ⟨v, v⟩` per ogni vettore `v` di `ℚ(i)ⁿ`. Una risposta è una funzione `f` dagli effetti ai razionali. Si chiede solo l'additività: `f(E + F) = f(E) + f(F)` quando `E`, `F` ed `E + F` sono effetti. È la stessa ipotesi del qubit e del qutrit.

Per il qubit bastano quattro calibrazioni, per il qutrit nove. Il conteggio `n²` vale in ogni dimensione? E quali dati restano liberi?

## Il risultato

Sì. Le calibrazioni sono `n²`, una per ogni posizione `(k, l)` della griglia `n × n`:

- sulla diagonale, il proiettore `Πk` sul vettore di base `e_k`;
- sopra la diagonale, per `k < l`, il proiettore `Xkl` su `(e_k + e_l)/√2`;
- sotto la diagonale, nella posizione `(l, k)`, il proiettore `Ykl` su `(e_k + i e_l)/√2`.

`Xkl` ha `1/2` nelle posizioni `(k, k)`, `(l, l)`, `(k, l)`, `(l, k)`. `Ykl` ha `1/2` sulla diagonale e `−i/2` in `(k, l)`, come nel qutrit.

Due risposte additive che coincidono sulle `n²` calibrazioni coincidono su ogni effetto. Non si usano positività, normalizzazione o continuità.

La risposta è la regola della traccia, `f(E) = Re Tr(ρ E)`, con `ρ` hermitiana letta dalle calibrazioni. Posto `m = (f(Πk) + f(Πl))/2`, per `k < l`:

```
ρ(k, k) = f(Πk),
ρ(k, l) = f(Xkl) − m + i (m − f(Ykl)),
ρ(l, k) = conj ρ(k, l).
```

Per `ρ` ed `E` hermitiane la traccia è già reale: la parte reale serve solo a scrivere la definizione senza ipotesi. Qui `ρ` è una matrice hermitiana qualsiasi, non ancora uno stato.

L'identità non è una calibrazione in più: `f(I) = Σk f(Πk)`, che è la traccia di `ρ`. Il qutrit usava `I`, `Π₀`, `Π₁` al posto di `Π₀`, `Π₁`, `Π₂`. Le due scelte portano la stessa informazione.

Gli `n²` valori sono liberi. Ogni scelta di `n²` razionali è realizzata da una risposta additiva, e le calibrazioni di `Re Tr(ρ ·)` restituiscono `ρ`. Risposte additive sugli effetti e matrici hermitiane razionali si corrispondono.

Nessuna calibrazione è superflua. Per ogni posizione `(a, b)` della griglia esistono due risposte additive che coincidono sulle altre `n² − 1` calibrazioni e differiscono su quella. Nel qutrit questo era dimostrato per una sola delle nove.

La positività è ora caratterizzata in entrambe le direzioni. Se la risposta
è non negativa su ogni effetto allora la forma quadratica della matrice
ricostruita è non negativa su tutti i vettori razionali. Viceversa una
matrice hermitiana razionale con forma quadratica non negativa dà una
risposta non negativa su ogni effetto. Con traccia uno, i valori sono fra
zero e uno. La dimostrazione di Schur è in [EffectsState.lean](../Universe/EffectsState.lean):
elimina un pivot positivo senza radici e mostra che un pivot nullo annulla
la corrispondente colonna. Il residuo resta positivo, quindi per induzione
sulle colonne attive la traccia del prodotto di due matrici positive è
non negativa. Incluse le matrici singolari.

Se la normalizzazione è già nota non servono tutte le n² calibrazioni:
una qualsiasi diagonale mancante si ricava dalla somma delle altre.
`Universe.EffectsState.normalized_unique_cal` dimostra l'unicità sugli effetti
dalle n² − 1 calibrazioni rimanenti e dalla normalizzazione.
Questo non contraddice `fewer_not_enough`, che riguarda risposte additive arbitrarie.

## Differenze dal qutrit

- La prova del qutrit limita le coordinate di un effetto in `[−1/2, 1/2]` e sceglie pesi fissi, con il divisore 32. In dimensione `n` i limiti servirebbero per ogni coppia, e il divisore crescerebbe con `n`. Qui non si limita nulla: i pesi negativi passano dall'altro lato dell'uguaglianza e si divide per la somma dei pesi, che dipende da `E`.
- Non servono i complementi `I − B`. Compaiono solo le calibrazioni.
- Il criterio specifico dei sette minori resta quello del qutrit. In dimensione generale si dimostra la positività tramite l’eliminazione di Schur; non è formalizzata l’equivalenza con tutti i minori principali né la correttezza dell’algoritmo Python.
- Le due risposte che differiscono su una calibrazione sono solo additive. Nel qutrit erano anche normalizzate e non negative.

Per `n = 3` il risultato del qutrit si ritrova. Le nove coordinate si immergono nelle matrici 3×3, gli effetti corrispondono agli effetti, e le nove calibrazioni del qutrit sono `I` più otto delle nove della griglia. Da qui l'unicità del qutrit è ridimostrata a partire da quella generale. Il qubit è il blocco `{0, 1}` del qutrit, come nella nota precedente.

## Idea della prova

**Combinazioni.** Siano `c₁, …, cₘ` pesi razionali non negativi, `E₁, …, Eₘ` effetti, e `u ≥ 0` con `u Σ cⱼ ≤ 1`. Allora `u Σ cⱼ Eⱼ` è un effetto, e così ogni somma parziale. L'additività e l'omogeneità razionale, che viene dal lemma del caso diagonale, danno `f(u Σ cⱼ Eⱼ) = u Σ cⱼ f(Eⱼ)`.

**Segni.** Sia `E` un effetto scritto come `Σ cⱼ Eⱼ` con pesi di segno qualsiasi. Si scrive `cⱼ = cⱼ⁺ − cⱼ⁻` con le due parti non negative. Allora

```
E + Σ cⱼ⁻ Eⱼ = Σ cⱼ⁺ Eⱼ.
```

I due lati hanno pesi non negativi. Sia `t` uno più la somma di tutti i pesi dei due lati. Dividendo per `t` il passo precedente vale su entrambi, e i due valori coincidono perché le matrici coincidono. Si semplifica `1/t` e resta `f(E) = Σ cⱼ f(Eⱼ)`. Non serve alcun limite sui pesi.

**Decomposizione.** Sia `S` la matrice con `1` in `(k, l)` e `(l, k)`, e `T` quella con `i` in `(k, l)` e `−i` in `(l, k)`. Allora `S = 2 Xkl − Πk − Πl` e `T = −(2 Ykl − Πk − Πl)`. Con `E(k, l) = r + i s` il blocco fuori diagonale della coppia è `r S + s T`, cioè

```
2 r Xkl − 2 s Ykl + (s − r) (Πk + Πl).
```

Sommando sulle posizioni `(k, l)` della griglia, ogni coppia compare due volte e porta metà del blocco. La somma è `E`. L'identità si verifica elemento per elemento, con somme su `Fin n` che hanno un solo termine non nullo.

**Traccia.** Il contributo della posizione `(k, l)` alla somma dei valori è `Re(ρ(k, l) E(l, k))`. La somma sulla griglia è `Re Tr(ρ E)`.

**Calibrazioni come effetti.** Per ogni vettore razionale `w` e ogni `c ≥ 0` con `c ⟨w, w⟩ ≤ 1`, la matrice `c |w⟩⟨w|` è un effetto, per Cauchy–Schwarz. Le calibrazioni sono di questa forma, con `w = e_k`, `e_k + e_l`, `e_k + i e_l` e `c = 1` oppure `1/2`. Non si normalizza `w`, quindi non servono radici.

**Positività, verso facile.** Con `c = 1/(1 + ⟨v, v⟩)` la risposta sull'effetto `c |v⟩⟨v|` è `c ⟨v, ρ v⟩`.

## Evidenza e limiti

Il modulo Lean è [`Universe/EffectsDimension.lean`](../Universe/EffectsDimension.lean). Non usa Mathlib e dipende solo da `propext`, `Classical.choice` e `Quot.sound`.

- Le matrici sono `Universe.VisibilityBounds.Matrix`, cioè funzioni `Fin n → Fin n → Gauss`. Le somme sono `Universe.Recoverability.total` e `Universe.JointReaders.sum`. `Universe.EffectsDimension.total_flatMap`, `Universe.EffectsDimension.sum_flatMap`, `Universe.EffectsDimension.re_total`, `Universe.EffectsDimension.pick` e `Universe.EffectsDimension.pick2` sono i lemmi sulle somme che mancavano.
- `Universe.EffectsDimension.Herm` è l'hermiticità. `Universe.EffectsDimension.quad` è `Re ⟨v, E v⟩` e `Universe.EffectsDimension.norm` è `⟨v, v⟩`. `Universe.EffectsDimension.Valid` è la definizione di effetto. `Universe.EffectsDimension.Additive` è l'ipotesi.
- `Universe.EffectsDimension.smul_valid` e `Universe.EffectsDimension.homogeneous` sono l'omogeneità razionale. `Universe.EffectsDimension.comb_bound`, `Universe.EffectsDimension.scaled_valid` e `Universe.EffectsDimension.scaled_value` sono il passo sulle combinazioni.
- `Universe.EffectsDimension.signed_value` è il passo sui segni, con `Universe.EffectsDimension.pos` e `Universe.EffectsDimension.neg`.
- `Universe.EffectsDimension.proj` è `|w⟩⟨w|`. `Universe.EffectsDimension.quad_proj` e `Universe.EffectsDimension.ray_valid` usano `Universe.JointReaders.cauchy`.
- `Universe.EffectsDimension.P`, `Universe.EffectsDimension.X` e `Universe.EffectsDimension.Y` sono le calibrazioni, con `Universe.EffectsDimension.P_valid`, `Universe.EffectsDimension.X_valid` e `Universe.EffectsDimension.Y_valid`. `Universe.EffectsDimension.cal` è la griglia e `Universe.EffectsDimension.cal_valid` dice che contiene solo effetti.
- `Universe.EffectsDimension.off`, `Universe.EffectsDimension.piece` e `Universe.EffectsDimension.parts` sono la decomposizione. `Universe.EffectsDimension.comb_off`, `Universe.EffectsDimension.comb_piece` e `Universe.EffectsDimension.comb_parts` la verificano. `Universe.EffectsDimension.linear` è la somma dei valori.
- `Universe.EffectsDimension.tr` è `Re Tr(ρ E)`. `Universe.EffectsDimension.build` e `Universe.EffectsDimension.density` sono `ρ`, hermitiana per `Universe.EffectsDimension.herm_density`. `Universe.EffectsDimension.born` è la regola della traccia.
- `Universe.EffectsDimension.unique` è l'unicità con le ipotesi su `Πk`, `Xkl`, `Ykl`. `Universe.EffectsDimension.unique_cal` la riscrive sulla griglia.
- `Universe.EffectsDimension.tr_additive`, `Universe.EffectsDimension.tr_build`, `Universe.EffectsDimension.free` e `Universe.EffectsDimension.free_cal` dicono che i valori sono liberi. `Universe.EffectsDimension.density_tr` dice che le calibrazioni restituiscono `ρ`. `Universe.EffectsDimension.tr_P`, `Universe.EffectsDimension.tr_X` e `Universe.EffectsDimension.tr_Y` sono le calibrazioni di una `ρ` qualsiasi.
- `Universe.EffectsDimension.fewer_not_enough` toglie una calibrazione qualsiasi.
- `Universe.EffectsDimension.one_valid`, `Universe.EffectsDimension.tr_one` e `Universe.EffectsDimension.born_one` trattano l'identità.
- `Universe.EffectsDimension.tr_proj`, `Universe.EffectsDimension.psd_of_nonneg` e `Universe.EffectsDimension.density_psd` sono il verso facile della positività.
- `Universe.EffectsDimension.embed`, `Universe.EffectsDimension.embed_valid`, `Universe.EffectsDimension.embed_calibrations` e `Universe.EffectsDimension.restrict_qutrit` legano `n = 3` a `Universe.EffectsQutrit.Valid` e a `Universe.EffectsQutrit.Additive`. `Universe.EffectsDimension.extend_qutrit` va nel verso opposto. `Universe.EffectsDimension.qutrit_unique` ridimostra `Universe.EffectsQutrit.unique` a partire da `Universe.EffectsDimension.unique`.

Il codice Python è [`universe/effects_dimension.py`](../universe/effects_dimension.py), con le prove in [`tests/test_effects_dimension.py`](../tests/test_effects_dimension.py). Per `n` da 2 a 5 i test contano le calibrazioni, ricostruiscono `ρ` da matrici hermitiane casuali, verificano la decomposizione e confrontano due strade indipendenti, la decomposizione e la traccia, su effetti casuali con `n²` valori arbitrari. Per ogni posizione della griglia costruiscono la coppia che differisce solo lì. Per `n = 3` confrontano `ρ`, traccia e forma quadratica con il modulo del qutrit. Sono controlli su campioni finiti. Il teorema è quello di Lean.

Limiti:

- Il converso della positività è formalizzato in `Universe.EffectsState.psd_response_iff`; la correttezza dell'algoritmo Python per eliminazione non è formalizzata.
- Non c'è un criterio con i minori in dimensione `n`.
- `Universe.EffectsDimension.fewer_not_enough` dà due risposte additive. Non dice che siano non negative. Con i proiettori diagonali come calibrazioni, togliere un `Πk` cambia anche `f(I)`: in quel caso le due risposte non possono essere entrambe normalizzate.
- Il numero `n²` è il numero delle posizioni della griglia. Che le calibrazioni siano distinte segue da `Universe.EffectsDimension.fewer_not_enough`, ma non è enunciato a parte.
- Il legame con il qubit passa dal qutrit, tramite `Universe.EffectsQutrit.embed_valid` e `Universe.EffectsQutrit.restrict_qubit`. Non c'è un lemma diretto per `n = 2`.
- Effetti, vettori e risposte sono razionali. Sugli effetti reali l'additività da sola non basta: lì serve la positività, o la continuità.
- La positività è verificata sui vettori di `ℚ(i)ⁿ`. L'equivalenza con la positività su `ℂⁿ` è classica, ma non è formalizzata.
- Il teorema non dice quale `ρ` usare. Le calibrazioni restano ipotesi.

## Che cosa è noto

Il risultato non è nuovo, e questa nota non rivendica alcuna priorità. Busch (2003) deriva la regola della traccia da una misura di probabilità sugli effetti, in ogni dimensione, anche due. Caves, Fuchs, Manne e Renes (2004) danno la stessa derivazione con le funzioni di frame sulle misure generalizzate. Osservano che vale per il qubit e anche per spazi vettoriali su campi razionali, dove il teorema di Gleason sui soli proiettori non vale.

In entrambi i lavori la funzione è non negativa e normalizzata. Dall'additività si ricava l'omogeneità razionale, e la positività serve a passare ai coefficienti reali. Sugli effetti razionali quel secondo passo non serve. Per questo qui cadono positività e normalizzazione, e basta l'additività finita. Il prezzo è che `ρ` è solo hermitiana, e che nulla è detto sugli effetti irrazionali. Che `n²` effetti linearmente indipendenti fissino un funzionale lineare è algebra lineare elementare.

Il contributo della nota è la verifica formale, senza Mathlib, su `ℚ(i)` e per ogni `n`: una scelta esplicita di `n²` calibrazioni, la formula di `ρ`, e una prova che non limita le coordinate dell'effetto.

## Che cosa resta aperto

- La formalizzazione del decisore eseguibile di semidefinita positività e l’equivalenza con tutti i minori principali. Il converso della positività per la regola della traccia è invece dimostrato.
- La necessità uniforme di tutte le n² − 1 calibrazioni rimanenti quando la traccia è nota. I test costruiscono perturbazioni positive normalizzate in dimensioni 2–5; una sola diagonale non può variare tenendo fisse tutte le altre calibrazioni e la traccia.
- La derivazione delle calibrazioni dallo stato.
- Il passaggio dagli effetti razionali a quelli reali, che richiede un'ipotesi in più.

## Nuova evidenza formale e numerica

- `Universe.EffectsState.psd_trace_nonneg`: prodotto di due matrici
  semidefinite positive, traccia reale non negativa.
- `Universe.EffectsState.psd_response_iff`: equivalenza fra positività
  della risposta su ogni effetto e positività della matrice hermitiana.
- `Universe.EffectsState.normalized_state_iff`: criterio necessario e
  sufficiente per una risposta additiva normalizzata e non negativa.
- `Universe.EffectsState.state_probability_bounds`: valori in [0,1].
- `Universe.EffectsState.diagonal_from_normalization` e
  `Universe.EffectsState.normalized_unique_cal`: una diagonale è ridondante
  con normalizzazione nota.

Il codice Python `complete_normalized_grid` e `is_state_grid` ricostruisce
la diagonale e controlla traccia e PSD. I nuovi test confrontano il
controllo PSD con un oracolo indipendente basato sui determinanti dei
minori principali, oltre a casi singolari, funzioni di risposta e
perturbazioni delle calibrazioni. I teoremi sono generali; i test sono
finiti. Nessuna nuova rivendicazione di priorità per la teoria di Gleason.

## Fonti

- P. Busch, «Quantum states and generalized observables: a simple proof of Gleason's theorem», _Phys. Rev. Lett._ 91, 120403 (2003), arXiv:quant-ph/9909073.
- C. M. Caves, C. A. Fuchs, K. K. Manne, J. M. Renes, «Gleason-type derivations of the quantum probability rule for generalized measurements», _Found. Phys._ 34, 193 (2004), arXiv:quant-ph/0306179.
- A. M. Gleason, «Measures on the closed subspaces of a Hilbert space», _J. Math. Mech._ 6, 885 (1957).
