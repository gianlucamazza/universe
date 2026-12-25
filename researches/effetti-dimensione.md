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

Il numero `n² − 1` è esatto, in due sensi. Nella griglia: tolta la diagonale
`(a, a)`, per ogni altra posizione esistono due stati veri, cioè matrici
positive di traccia uno, che coincidono sulle restanti calibrazioni e
differiscono su quella. Fra tutte le famiglie: nessuna lista di meno di
`n² − 1` matrici razionali distingue tutti gli stati. Per `n = 1` la griglia
ha la sola posizione fissata dalla normalizzazione, e non c'è nulla da
togliere. La decisione eseguibile della positività per eliminazione è ora
dimostrata corretta in Lean. I dettagli sono nella sezione «Minimalità e
decisione».

## Differenze dal qutrit

- La prova del qutrit limita le coordinate di un effetto in `[−1/2, 1/2]` e sceglie pesi fissi, con il divisore 32. In dimensione `n` i limiti servirebbero per ogni coppia, e il divisore crescerebbe con `n`. Qui non si limita nulla: i pesi negativi passano dall'altro lato dell'uguaglianza e si divide per la somma dei pesi, che dipende da `E`.
- Non servono i complementi `I − B`. Compaiono solo le calibrazioni.
- Il criterio specifico dei sette minori resta quello del qutrit. In dimensione generale la positività si decide con l’eliminazione di Schur, dimostrata corretta in `Universe.PsdDecision.psd_iff`. L’equivalenza con i minori principali è scritta per esteso per `n = 2` e `n = 3`, e dimostrata per ogni `n` in `Universe.PrincipalMinors.psd_iff_minors`.
- Le due risposte di `Universe.EffectsDimension.fewer_not_enough` sono solo additive. Con la traccia nota, `Universe.StateMinimality.grid_lower_bound` le dà normalizzate e non negative, come nel qutrit.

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

- Il converso della positività è formalizzato in `Universe.EffectsState.psd_response_iff`. La funzione `Universe.PsdDecision.psd` è una trascrizione in Lean dell'eliminazione, dimostrata corretta. La funzione Python `is_psd` non è estratta da Lean: riduce la matrice invece di tenere una lista di indici attivi. La sua ricorsione è riscritta in Lean come `Universe.PsdShrink.shrink`, uguale a `Universe.PsdDecision.psd` per `Universe.PsdShrink.shrink_eq_psd`. Che il testo Python calcoli `shrink` è controllato dai test, non dimostrato.
- Il criterio con i minori in dimensione `n` è `Universe.PrincipalMinors.psd_iff_minors`, con il determinante `Universe.PrincipalMinors.det`. Del determinante è dimostrato solo quanto serve: non il prodotto, non la trasposta, non l'uguaglianza con la somma sulle permutazioni. I casi `n = 2` e `n = 3` sono `Universe.PsdDecision.minors_two` e `Universe.PsdDecision.minors_three`.
- `Universe.EffectsDimension.fewer_not_enough` dà due risposte additive. Non dice che siano non negative. Con i proiettori diagonali come calibrazioni, togliere un `Πk` cambia anche `f(I)`: in quel caso le due risposte non possono essere entrambe normalizzate. Il limite inferiore per gli stati è `Universe.StateMinimality.grid_lower_bound`.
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

- Che i minori principali di una matrice hermitiana qualsiasi siano reali. Serve il determinante della trasposta coniugata, che nel nucleo non c'è. Il criterio è enunciato sulla parte reale.
- Un legame dimostrato fra il testo Python di `is_psd` e una funzione Lean. Servirebbe una semantica formale di Python, o l'estrazione del codice da Lean. Il legame ottenuto è descritto nella sezione «Minori in ogni dimensione e forma di Python».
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

## Minimalità e decisione

I moduli sono [`Universe/StateMinimality.lean`](../Universe/StateMinimality.lean) e [`Universe/PsdDecision.lean`](../Universe/PsdDecision.lean). Non usano Mathlib e dipendono solo da `propext`, `Classical.choice` e `Quot.sound`.

**Una scatola di stati.** Sia `d` uno spostamento della griglia con valori in `[−1, 1]` e diagonale di somma zero. La matrice

```
I/n + (1 / (5 n²)) ρ(d)
```

è positiva, ha traccia uno e ha calibrazioni `1/n + d(k, l) / (5 n²)`. Qui `ρ(d)` è la matrice hermitiana letta dalla griglia `d` con la formula sopra. È `Universe.StateMinimality.box_state`, con `Universe.StateMinimality.box` e `Universe.StateMinimality.grid`. Intorno allo stato uniforme le `n² − 1` calibrazioni rimaste si muovono quindi tutte, ciascuna per conto suo.

La positività non passa da autovalori. Se ogni elemento di `D` ha modulo quadro al più `B`, allora `⟨v, D v⟩ ≥ −(1 + B) n ⟨v, v⟩ / 2`: è `Universe.StateMinimality.entry_bound`, somma su `i, j` di `Re(conj(v_i) D_ij v_j) ≥ −(|v_i|² + |D_ij v_j|²)/2`. Per `ρ(d)` vale `B = 8` (`Universe.StateMinimality.grid_bound`). Allora `Universe.StateMinimality.mix_psd` dà la positività con margine: resta almeno `I/(10 n)`.

**Limite inferiore nella griglia.** Si omette la diagonale `(a, a)`. Per ogni altra posizione `(k, l)`, `Universe.StateMinimality.bump` alza di uno quella posizione e, se è diagonale, abbassa di uno `(a, a)`. `Universe.StateMinimality.grid_lower_bound` dà i due stati `I/n` e la scatola su `bump`: coincidono fuori da `(k, l)` e `(a, a)` e differiscono in `(k, l)` di `1/(5 n²)`. Con `Universe.EffectsState.normalized_unique_cal` si ottiene `Universe.StateMinimality.grid_exact`: esattamente `n² − 1` nella griglia.

Una congettura iniziale era sbagliata. Per una posizione diagonale `(k, k)` non basta perturbare `I/n` con `E_kk − E_aa`: quella matrice cambia anche le calibrazioni `X` e `Y` di tutte le coppie che contengono `k` oppure `a`, perché ognuna contiene metà della somma delle due diagonali. La direzione giusta è quella duale, fissata dalla griglia: per `n ≥ 3` ha anche elementi fuori diagonale. Il coefficiente dimostrato è `1/(5 n²)`, non `1/(2 n)`.

Per `n = 1` la griglia ha una sola posizione, ed è quella fissata dalla normalizzazione: il limite è vuoto. `Universe.StateMinimality.dimension_one` lo enuncia, e `Universe.StateMinimality.dimension_one_unique` dice che la normalizzazione da sola fissa la risposta.

**Minimalità fra tutte le famiglie.** `Universe.StateMinimality.family_lower_bound`: per ogni lista di meno di `n² − 1` matrici razionali esistono due matrici positive di traccia uno che coincidono su tutta la lista e differiscono su un effetto. Non serve alcuna ipotesi in più: i membri della lista non devono nemmeno essere effetti. `Universe.StateMinimality.minimal_count` unisce i due versi: la griglia senza `(a, a)` è una famiglia di `n² − 1` effetti che fissa ogni matrice di traccia uno, e nessuna famiglia più corta fissa anche solo quelle positive.

La prova è un conteggio di dimensioni senza algebra lineare di libreria. `Universe.StateMinimality.kernel`: un sistema omogeneo razionale con meno equazioni che incognite ha una soluzione non nulla. Le incognite sono indicizzate da una lista senza ripetizioni, e si elimina la prima incognita per induzione. Qui le incognite sono i pesi `x(k, l)` sulle `n²` posizioni (`Universe.StateMinimality.cells`), la direzione è `D = Σ x(k, l) cal(k, l)`, e le equazioni sono `Tr D = 0` e `Tr(D E) = 0` per ogni membro della lista. `D` non è nulla perché `Re Tr(ρ(x) D) = Σ x(k, l)² > 0`. La forma di `D` è limitata dal basso perché `D` è una combinazione con segno di effetti (`Universe.StateMinimality.comb_lower`). Servono anche `Universe.StateMinimality.tr_comm` e `Universe.StateMinimality.tr_comb`.

**Decisione eseguibile.** `Universe.PsdDecision.psd` è una funzione calcolabile su `Matrix n`: controlla l'hermiticità (`Universe.PsdDecision.hermB`), poi elimina su una lista di indici attivi (`Universe.PsdDecision.elim`). Un pivot negativo rifiuta. Un pivot nullo richiede che la colonna sia nulla (`Universe.PsdDecision.zeroCol`). Un pivot positivo passa al residuo di Schur (`Universe.PsdDecision.schur`). `Universe.PsdDecision.psd_iff` dimostra che `psd A = true` equivale a `Universe.EffectsState.PSD`, nei due versi, matrici singolari comprese. Usa `Universe.EffectsState.zero_column`, `Universe.EffectsState.schur_psd` e `Universe.EffectsState.schur_zero_col`, che ora sono pubblici. `Universe.PsdDecision.effect_iff` decide `Universe.EffectsDimension.Valid`, e `Universe.PsdDecision.state_iff` con `Universe.PsdDecision.response_state_iff` decide il criterio di stato.

Vanno tenute distinte tre cose. Il teorema matematico è `Universe.EffectsState.psd_trace_nonneg`. La correttezza dell'algoritmo è `Universe.PsdDecision.psd_iff`, e riguarda la funzione Lean. La funzione Python `is_psd` è un'altra implementazione della stessa eliminazione: i test la confrontano con una trascrizione di `Universe.PsdDecision.psd` e con i minori principali. La sua forma ricorsiva è trattata più sotto.

**Minori principali.** `Universe.PsdDecision.minors_two`: per `n = 2` la positività equivale a hermiticità, diagonale non negativa e `|A₀₁|² ≤ A₀₀ A₁₁`. `Universe.PsdDecision.minors_three` e `Universe.PsdDecision.minors_three_matrix`: per `n = 3` equivale ai sette minori di `Universe.EffectsQutrit.Pos`. `Universe.PsdDecision.psd_two` e `Universe.PsdDecision.psd_three` lo dicono per l'eliminazione, e `Universe.PsdDecision.psd_three_state` la confronta con `Universe.EffectsQutrit.state_iff`. Per ogni `n` l'equivalenza è nella sezione che segue.

**Codice e test.** `bump`, `box_state` e `perturbation_pair` in [`universe/effects_dimension.py`](../universe/effects_dimension.py) costruiscono gli spostamenti e le coppie di stati. [`tests/test_state_minimality.py`](../tests/test_state_minimality.py) li controlla per `n` da 1 a 4 con un oracolo indipendente, il determinante di Leibniz di ogni minore principale. Controlla il margine, il bordo esatto della positività, gli ingressi malformati, il caso `n = 1`, i casi singolari e con pivot nullo, e per `n = 2, 3` costruisce due stati che una famiglia casuale di meno di `n² − 1` effetti non distingue. Sono controlli finiti.

Nulla di questo è nuovo. Che uno stato di dimensione `n` abbia `n² − 1` parametri reali, e che servano altrettante medie per fissarlo, è il conteggio standard della tomografia. Il criterio di Sylvester e l'eliminazione di Schur sono classici. Il contributo è la verifica formale sui razionali di Gauss, senza Mathlib.

## Minori in ogni dimensione e forma di Python

I moduli sono [`Universe/PrincipalMinors.lean`](../Universe/PrincipalMinors.lean) e [`Universe/PsdShrink.lean`](../Universe/PsdShrink.lean). Non usano Mathlib e dipendono solo da `propext`, `Classical.choice` e `Quot.sound`.

**Determinante.** `Universe.PrincipalMinors.det` prende una lista di indici di riga e una lista di colonne, e sviluppa lungo la prima riga con `Universe.PrincipalMinors.lap`, la somma di Laplace a segni alterni. Vale 1 su due liste vuote e 0 su liste di lunghezza diversa. È la definizione ricorsiva usuale, senza permutazioni. `Universe.PrincipalMinors.minor` è il minore principale di `A` su una lista di indici `s`: righe `s`, colonne di `A` nello stesso ordine. `Universe.PrincipalMinors.minor_one` e `Universe.PrincipalMinors.minor_pair` sono gli ordini uno e due, e `Universe.PrincipalMinors.minor_three` dice che all'ordine tre è `Universe.EffectsQutrit.det`.

Del determinante sono dimostrate tre proprietà, tutte nelle colonne. È lineare in ogni colonna (`Universe.PrincipalMinors.det_lin`). Si annulla su due colonne uguali adiacenti (`Universe.PrincipalMinors.det_rep`): nello sviluppo i due termini che le contengono si cancellano, e gli altri si annullano per induzione. Da queste due segue che lo scambio di due colonne adiacenti cambia il segno (`Universe.PrincipalMinors.swap`), quindi che due colonne uguali in posizioni qualsiasi danno zero (`Universe.PrincipalMinors.rep_far`), quindi che sommare alle altre colonne un multiplo della prima non cambia nulla (`Universe.PrincipalMinors.shear_all`). Queste conseguenze sono enunciate per una funzione qualsiasi con le due proprietà `Universe.PrincipalMinors.Lin` e `Universe.PrincipalMinors.Rep`.

**Identità di Schur.** `Universe.PrincipalMinors.minor_schur`: se `A` è hermitiana e `A k k ≠ 0`, allora

```
minor A (k :: s) = A k k · minor (schur A k) s
```

dove `schur A k` è il residuo di `Universe.PsdDecision.schur`. Si sottrae dalle colonne di `s` il multiplo della colonna `k` che azzera la riga `k`; il minore non cambia, e lo sviluppo lungo la riga `k` ha un solo termine (`Universe.PrincipalMinors.det_pivot`). Le colonne ottenute sono quelle del residuo.

**Criterio.** `Universe.PrincipalMinors.psd_iff_minors`: per ogni `n`, una matrice razionale di Gauss `A` è semidefinita positiva se e solo se è hermitiana e `0 ≤ Re (minor A t)` per ogni sottolista `t` di `List.finRange n`. Le sottoliste sono le liste crescenti di indici: i `2ⁿ` minori principali, ciascuno una volta, compreso quello vuoto che vale 1. Non ci sono altre ipotesi.

I due versi sono la stessa eliminazione.

- `Universe.PrincipalMinors.psd_minor`: se `A` è positiva, `minor A s` è reale e non negativo per ogni lista `s`, in qualsiasi ordine e anche con ripetizioni. Se il pivot è nullo la colonna è nulla per `Universe.EffectsState.zero_column`, e il minore è zero per `Universe.PrincipalMinors.lin_zero`. Se è positivo si usa l'identità di Schur e `Universe.EffectsState.schur_psd`.
- `Universe.PrincipalMinors.minors_elim`: se `A` è hermitiana e i minori sulle sottoliste della lista attiva sono non negativi, l'eliminazione `Universe.PsdDecision.elim` accetta. Il minore di ordine uno dà il pivot non negativo. Con pivot nullo, il minore di ordine due `A k k · A i i − |A i k|²` azzera la colonna. Con pivot positivo, l'identità di Schur passa l'ipotesi al residuo. Poi si conclude con `Universe.PsdDecision.elim_iff`.

`Universe.PrincipalMinors.minors_real` aggiunge che, se il criterio vale, tutti i minori sono reali. `Universe.PrincipalMinors.minorsB` è il criterio come funzione booleana, con le sottoliste di `Universe.PrincipalMinors.subs`. `Universe.PrincipalMinors.minorsB_iff` dice che decide la positività, e `Universe.PrincipalMinors.psd_eq_minorsB` che è la stessa funzione di `Universe.PsdDecision.psd`.

I soli minori di testa non bastano. `Universe.PrincipalMinors.leading_not_enough`: `diag(0, −1)`, in `Universe.PrincipalMinors.lead`, ha minori di testa `1, 0, 0` e non è positiva, perché il minore sull'indice 1 è `−1`.

**La forma di Python.** `is_psd` in [`universe/effects_dimension.py`](../universe/effects_dimension.py) non tiene una lista di indici attivi. Controlla l'hermiticità, guarda l'elemento `(0, 0)` e richiama sé stessa su una matrice più piccola di uno: il blocco `a[1:][1:]` se il pivot è nullo e la prima riga è nulla, il complemento di Schur `a[i][j] − a[i][0] a[0][j] / a[0][0]` se il pivot è positivo. `Universe.PsdShrink.shrink` è questa ricorsione scritta in Lean passo per passo, sulla dimensione, con `Universe.PsdShrink.tail`, `Universe.PsdShrink.reduce` e `Universe.PsdShrink.zeroRow`. Anche qui l'hermiticità è ricontrollata a ogni livello, e il complemento è scritto con lo stesso ordine dei prodotti.

`Universe.PsdShrink.shrink_eq_psd`: per ogni `n` e ogni matrice, hermitiana o no, `shrink n A = psd A`. `Universe.PsdShrink.shrink_iff`: `shrink n A = true` equivale a `Universe.EffectsState.PSD`. La prova non ripassa dalla forma quadratica. Su una matrice con la prima riga nulla, eliminare sugli indici successivi è eliminare sul blocco (`Universe.PsdShrink.tail_elim`), e per una matrice hermitiana il complemento di Python è il blocco del residuo (`Universe.PsdShrink.tail_schur`). `Universe.PsdShrink.shrink_elim` mette insieme i due passi per induzione sulla dimensione.

Il legame ottenuto è di questo tipo, e non di più. Sono dimostrati tre fatti su funzioni Lean: `psd`, `shrink` e `minorsB` sono la stessa funzione booleana, e decidono la positività. Non è dimostrato nulla sul testo Python. Che `is_psd` calcoli `shrink` si legge accostando i due testi, che hanno gli stessi rami nello stesso ordine, e si controlla su casi condivisi. La funzione Python in più convalida l'ingresso e solleva un'eccezione su ingressi malformati; `shrink` è definita solo su matrici quadrate di razionali di Gauss.

**Casi condivisi.** `lake exe psdcases`, con sorgente [`PsdCases.lean`](../PsdCases.lean), stampa [`psd-cases.txt`](../psd-cases.txt): 301 matrici di dimensione da 0 a 5, generate in Lean da una ricorrenza lineare fissa. Ci sono matrici hermitiane con la diagonale spostata, matrici di Gram di ogni rango, matrici di Gram con una diagonale perturbata di `±1/7` e di `±1/1000000007`, pivot nulli con riga nulla e non nulla, matrici non hermitiane. Ogni riga porta la matrice, i tre verdetti calcolati da Lean e il determinante `minor A (List.finRange n)`. `./check.sh` confronta il file con una nuova stampa. [`tests/test_psd_cases.py`](../tests/test_psd_cases.py) legge il file e su ogni matrice esegue `is_psd` e un oracolo senza eliminazione, i minori principali come somme sulle permutazioni. Confronta i verdetti, e confronta il determinante stampato da Lean con la somma sulle permutazioni. Controlla anche che i casi coprano i rami: accettati singolari, accettati con pivot nullo, rifiutati con determinante non negativo, rifiutati con tutti i minori di testa non negativi. 118 dei 301 casi sono rifiutati. Sono controlli finiti.

**Che cosa non è fatto.**

- Non è dimostrato che i minori principali di una matrice hermitiana qualsiasi siano reali. È vero, ma richiede che il determinante della trasposta coniugata sia il coniugato del determinante, cioè lo sviluppo lungo una colonna, che non c'è. Per questo il criterio è enunciato con `Re`. Per le matrici positive, e quindi per quelle che soddisfano il criterio, la parte immaginaria è zero per `Universe.PrincipalMinors.minors_real`. Nei 301 casi i determinanti delle matrici hermitiane sono reali.
- Del determinante mancano il prodotto, la trasposta, l'alternanza nelle righe e l'uguaglianza con la somma sulle permutazioni. Quest'ultima è controllata sui 301 casi, non dimostrata.
- Non è enunciato il criterio di Sylvester per le matrici definite positive, con i soli minori di testa strettamente positivi.
- Il criterio non è un algoritmo utile: i minori sono `2ⁿ`. La decisione resta l'eliminazione.
- Il legame con Python non è una prova sul codice Python. Servirebbe una semantica formale del linguaggio, o codice estratto da Lean.

Nulla di questo è nuovo. Lo sviluppo di Laplace, la formula del determinante con il complemento di Schur e il criterio dei minori principali per le matrici semidefinite sono nei manuali di algebra lineare, per esempio Horn e Johnson, _Matrix Analysis_. Il contributo è la verifica formale sui razionali di Gauss, senza Mathlib e senza radici.

## Fonti

- P. Busch, «Quantum states and generalized observables: a simple proof of Gleason's theorem», _Phys. Rev. Lett._ 91, 120403 (2003), arXiv:quant-ph/9909073.
- C. M. Caves, C. A. Fuchs, K. K. Manne, J. M. Renes, «Gleason-type derivations of the quantum probability rule for generalized measurements», _Found. Phys._ 34, 193 (2004), arXiv:quant-ph/0306179.
- A. M. Gleason, «Measures on the closed subspaces of a Hilbert space», _J. Math. Mech._ 6, 885 (1957).
- R. A. Horn, C. R. Johnson, _Matrix Analysis_, seconda edizione, Cambridge University Press (2013).
