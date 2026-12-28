# Universe — Audit scientifico avversariale indipendente

Data: 28 dicembre 2026 · Repository: `gianlucamazza/universe` · HEAD verificato: `9d8bcf9` · Snapshot storico: `acc7d5b`

> **Avvertenza di metodo.** Questo rapporto è prodotto da un sistema AI. Non sostituisce la revisione di uno specialista umano (forme hermitiane su campi di numeri; sintesi esatta). Ogni voce distingue **[DIMOSTRATO]** (prova verificata dal kernel Lean o prova elementare riportata qui), **[SPERIMENTALE]** (test eseguiti in questa sessione), **[DA MEMORIA]** (letteratura che ricordo ma non ho recuperato) e **[NON VERIFICATO]**.

---

## A. Executive summary

1. **Il teorema centrale è corretto.** Per `C ∈ M_n(ℚ(i))`, `sup_{U ∈ U_n(ℚ(i))} |tr(UC)|² = t(C) = (tr√(C†C))²`, ed è raggiunto se e solo se `t` è somma di due quadrati razionali. L'ho ricostruito in modo indipendente prima di leggere il manoscritto, l'ho ricompilato in Lean su entrambi gli snapshot, l'ho riformulato in sole nozioni Mathlib (compila), e l'ho attaccato con un oracolo esatto indipendente: **0 anomalie** su circa 12.000 matrici. Non ho trovato controesempi.
2. **Il teorema è elementare.** La dimostrazione completa sta in mezza pagina: una direzione è una riga (`tr(UC) ∈ ℚ(i)`), l'altra è un lemma di discesa di Galois di dieci righe più il lemma di Witt. È un lemma corretto e pulito, di livello esercizio avanzato; non è un fenomeno aritmetico nuovo. Il contenuto «somma di due quadrati» deriva **interamente dalla libertà di fase globale** dell'obiettivo `|tr|`: senza modulo (Procrustes vero, `Re tr(UC)`), il criterio diventa semplicemente «`tr√(C†C) ∈ ℚ`».
3. **Originalità: non stabilita.** Né la ricerca degli autori né la mia (entrambe condotte da AI) hanno trovato l'enunciato. Questo non è prova di novità. La densità è nota e pubblicata; la parte «dimensione dispari» e il discriminante sono un'istanza della classificazione classica di Landherr e dei moltiplicatori delle similitudini; l'unico pezzo senza antecedente localizzato è il lemma di discesa, che è breve.
4. **Una «questione aperta» del manoscritto non è aperta.** La completezza dei certificati in dimensione qualsiasi (Questione 3) segue da un argomento di densità di cinque righe (§B, C7), che ho anche verificato in aritmetica esatta. Inoltre il «certificato» è la classica caratterizzazione per fattorizzazione della norma nucleare, non citata.
5. **Applicazioni industriali: nessuna regge.** Nel repository **non esiste alcuna affermazione** su LLVM, MLIR, quantizzazione, xLlama, RDNA2, beamforming, MIMO, DSP, ottica, embedding (ricerca su tutti i 389 commit, 114 issue/PR). Quelle affermazioni sono state fatte altrove e non hanno supporto nel materiale verificabile. Valutate nel merito, nessuna supera «UNSUPPORTED»: obiettivo, campo, aritmetica e requisito di unitarietà esatta non coincidono, e poiché l'estremo superiore è sempre approssimabile, la non-raggiungibilità non ha valore operativo.
6. **Obiezione 1 dell'osservatore (certificati/impossibilità come artefatto LLM).** _Non confermata nella forma forte_: le impossibilità qui sono teoremi veri, verificati dal kernel, e la cronologia non mostra una ricerca fallita poi ribattezzata impossibilità. _Confermata in forma debole_: il progetto ha prodotto in poche ore una grande quantità di enunciati «nessun massimo / taglio / certificato» corretti ma di bassa significatività, con spostamento del titolo dal recupero fisico all'aritmetica di ℚ(i), e con la frase «no obvious precedent» scritta cinque ore prima di qualunque ricerca bibliografica.
7. **Obiezione 2 (collegamento con le applicazioni insufficientemente motivato).** **Confermata.**

**Che cosa rimane:** un lemma corretto, formalizzato in modo fedele, probabilmente non registrato in letteratura in questa forma, di interesse matematico modesto, senza applicazione industriale dimostrata. È possibile che Universe non contenga alcuna scoperta originale; l'evidenza disponibile non permette di escluderlo.

---

## B. Claim ledger

| #   | Enunciato                                                                                            | Evidenza                                                                                                                     | Ipotesi                                                         | Stato                                                   | Originalità                                                                                       | Controesempi cercati                                                                     | Rilevanza                      |
| --- | ---------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------- | ------------------------------------------------------- | ------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------- | ------------------------------ | --- | ---- |
| C1  | `max\_{U∈U(n)}                                                                                       | tr(UC)                                                                                                                       | = tr√(C†C)`                                                     | Lean `Descent.complex_maximum`; classico                | nessuna (in Lean: `C` su ℚ(i))                                                                    | DIMOSTRATO                                                                               | Nessuna: libro di testo        | —   | base |
| C2  | `U_n(ℚ(i))` denso a meno di fase; sup razionale `= t`                                                | Lean `rational_supremum`, `exists_near`; trasformata di Cayley                                                               | campo `F ⊄ ℝ`, `F̄ = F`                                          | DIMOSTRATO                                              | Nessuna: Schmutz 2008 (abstract), Đoković–Severini–Szöllősi Prop. 8 «well-known»                  | —                                                                                        | base                           |
| C3  | **Discesa**: `B ⪰ 0`, `B² ∈ M_n(F)`, `tr B ∈ F` ⟹ `B ∈ M_n(F)`                                       | Lean `root_mem` (ogni sottocampo di ℂ); mia ricostruzione indipendente                                                       | nessuna oltre quelle scritte; entrambe necessarie               | DIMOSTRATO                                              | Non trovata; elementare; rischio folklore **alto**                                                | diag(√2,−√2), √2·I confermano la necessità delle ipotesi                                 | unico ingrediente non standard |
| C4  | **Criterio**: sup raggiunto ⟺ `t = x²+y²`, `x,y ∈ ℚ`                                                 | Lean `criterion`, `maximum_iff`; mia riformulazione Mathlib-pura `restated` (compila, assiomi standard); oracolo: 0 anomalie | `C` quadrata su ℚ(i); obiettivo con modulo                      | DIMOSTRATO                                              | Non trovato; corollario di C3 + Witt                                                              | esaustivo 2×2 (6.561), casuali/strutturati n ≤ 5, rango uno, diagonali, singolari, nulla | modesta                        |
| C5  | n dispari, `C` invertibile: raggiunto ⟺ `t ∈ ℚ`                                                      | Lean `odd_maximum_iff`; oracolo: 600 casi, nessuna ostruzione                                                                | invertibilità **necessaria** (esempio 3×3 singolare confermato) | DIMOSTRATO                                              | Istanza del fatto classico: moltiplicatori di similitudini hermitiane in rango dispari sono norme | sì                                                                                       | bassa                          |
| C6  | `t^r = d(V)·d(im C)` in `F₀ˣ/N(Fˣ)`; ostruzione in ogni n pari; campi generali; Prop. 7.1 su ℚ(i,√2) | solo carta; riletti da me, corretti; famiglia `C_k` verificata dall'oracolo per k ≤ 4                                        | —                                                               | PLAUSIBILE→corretto a mia lettura, **non formalizzato** | Landherr 1935 / discriminante classico                                                            | —                                                                                        | bassa                          |
| C7  | Completezza dei certificati: 2×2, diagonali, rango uno (Lean); **n ≥ 3 generale dichiarata aperta**  | Lean per i tre casi                                                                                                          | —                                                               | **La questione aperta è chiusa** (vedi sotto)           | Nessuna: dualità della norma nucleare                                                             | —                                                                                        | bassa                          |
| C8  | Limiti di grandezza dei testimoni 2×2 (`WitnessBound`)                                               | Lean; enunciati non vacui (ipotesi soddisfacibili)                                                                           | n = 2                                                           | DIMOSTRATO                                              | ingegneria, non matematica nuova                                                                  | —                                                                                        | bassa                          |
| C9  | Decisione eseguibile di semidefinita positività razionale (`PsdDecision.psd_iff`)                    | Lean                                                                                                                         | —                                                               | DIMOSTRATO                                              | Nessuna: eliminazione di Schur/Cholesky razionale                                                 | —                                                                                        | utilità interna                |
| C10 | Applicazioni a AI, compilatori, telecomunicazioni, ottimizzazione                                    | **nessuna nel repository**                                                                                                   | —                                                               | NON SUPPORTATO                                          | —                                                                                                 | —                                                                                        | vedi §E                        |

**Argomento che chiude la Questione 3 (C7).** Sia `C ∈ M_n(ℚ(i))` di rango `r`, `P ∈ ℚ(i)^{n×r}` una base di `im C†`, e `C = U Σ V†` la SVD compatta. Allora `Y₀ = VΣ^{1/2} = P M₀` con `M₀ ∈ GL_r(ℂ)`. Per `M ∈ GL_r(ℚ(i))` vicino a `M₀` poni `Y = PM`, `X = C Y (Y†Y)^{-1}`. Poiché `Y(Y†Y)^{-1}Y†` è il proiettore su `im C† = (ker C)^⊥`, vale `X Y† = C` esattamente, con `X, Y` razionali: è un certificato con pesi unitari. Per continuità `‖X‖²_F ‖Y‖²_F → ‖X₀‖²_F ‖Y₀‖²_F = (tr Σ)² = t`. Quindi `inf costi = t = sup guadagni` in ogni dimensione, e non resta alcun intervallo razionale. **[DIMOSTRATO qui, non in Lean; SPERIMENTALE: verificato esattamente su 3×3 invertibile, 4×4 ostruita, 3×3 singolare, scarto 10⁻¹⁵ a denominatore 10⁸.]** Corollario osservato: quando `t ∈ ℚ` esiste un certificato di costo esattamente `t` anche se nessuna porta lo raggiunge.

**Osservazione sulla fase (limite di C4).** Per l'obiettivo senza modulo, `sup Re tr(UC)`, il massimo richiede `UC = H = √(C†C)` esattamente, cioè `H` razionale, cioè (per C3) `tr H ∈ ℚ`. Nessuna condizione di norma. Lo stesso vale sul campo reale con `O_n(ℚ)`. La condizione «due quadrati» è la solubilità di `|ω·s|² = t` per una fase, non una proprietà della matrice.

---

## C. Error register

Nessun problema **CRITICAL**: nessun risultato centrale è invalidato.

| Gravità    | Problema                                                                                                                                                                                                                                                           | Dove                                   |
| ---------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ | -------------------------------------- |
| **HIGH**   | Le applicazioni industriali comunicate agli utenti non hanno alcun riscontro nel repository né un collegamento matematico rigoroso. Vanno ritirate.                                                                                                                | fuori repository; §E                   |
| **HIGH**   | Nessuna revisione umana specialistica registrata; tutte le revisioni e le ricerche di anteriorità sono AI. Il repository lo ammette (`plans/release-2.0-gates.md:115`). La presente non cambia questo fatto.                                                       | metodologia                            |
| **MEDIUM** | Questione 3 dichiarata aperta ma risolvibile con un argomento classico di densità.                                                                                                                                                                                 | `main.tex` §8 e §9                     |
| **MEDIUM** | Il «certificato» `C = Σ w_j x_j y_j†` con costo `(Σw‖x‖²)(Σw‖y‖²)` è la caratterizzazione per fattorizzazione della norma nucleare (`‖C‖₁ = min ‖X‖_F‖Y‖_F`), risultato standard **[DA MEMORIA]**; non è citato e la sezione lo presenta come costruzione propria. | `main.tex` §8                          |
| **MEDIUM** | Non esiste un algoritmo che decida il criterio a partire da `C` per n ≥ 3: `visibility_polar.py` richiede in ingresso `R` e `t` («not a general algebraic square-root extraction algorithm»). Il teorema Lean è puramente esistenziale.                            | `universe/visibility_polar.py`         |
| **MEDIUM** | Riferimenti citati senza essere stati letti (ammesso in `prior-art.md`): Schmutz, Landherr, Liebeck–Osborne, Reams, Ikramov. La frase su Schmutz poggia sul solo abstract (anche nella mia ricerca).                                                               | `main.tex` §2, §6                      |
| **MEDIUM** | Libertà di fase non discussa come origine dell'ostruzione; il lettore può credere che «due quadrati» sia intrinseco al problema di Procrustes.                                                                                                                     | `main.tex` §1                          |
| **LOW**    | `eef2c4b` scrive «no obvious precedent» cinque ore prima della prima ricerca bibliografica; README passato da «every statement is textbook» a «not found in the literature» su suggerimento di una revisione AI.                                                   | cronologia                             |
| **LOW**    | Test tautologici (costante contro costante, funzione contro sé stessa) individuati e in parte corretti in `7c6b8e4`; `check_examples.py` è in larga parte aritmetica su numeri digitati. Il conteggio «1.630 test» non misura la validità scientifica.             | `tests/`, `papers/*/check_examples.py` |
| **LOW**    | Il manoscritto fissa `acc7d5b` ma è stato modificato dopo; i sorgenti `descent/` sono identici nei due snapshot, `Universe/` differisce in due file (solo docstring e un teorema aggiunto).                                                                        | `main.tex` §9                          |
| **LOW**    | 10.310 teoremi verificati: il volume non è indicatore di rilevanza.                                                                                                                                                                                                | generale                               |

Non ho trovato: errori matematici negli enunciati o negli esempi del manoscritto; riferimenti bibliografici inesistenti (controllati per recupero: Cano–Castro–Gusevskii arXiv:2610.10894 letto in §5.2, Đoković–Severini–Szöllősi letto, Schmutz e Amy–Glaudell–Ross solo abstract; gli altri **[NON VERIFICATI]** in questa sessione); `sorry`, `admit`, assiomi personalizzati, `native_decide`, `implemented_by`.

---

## D. Reproducibility report

**Ambiente.** Linux, contenitore effimero; Lean `4.34.1` (commit `5045d00`) via elan; Mathlib `v4.34.1` (`d13f23b`), cache scaricata; Python 3.13, mpmath, `fractions`. Cloni isolati nello scratchpad; nessuna modifica, commit o push sul repository; nessuna GitHub Action avviata.

| Passo                                    | Comando                                                  | Esito                                                            |
| ---------------------------------------- | -------------------------------------------------------- | ---------------------------------------------------------------- |
| Build core, HEAD `9d8bcf9`               | `lake build --wfail`                                     | exit 0                                                           |
| Audit assiomi core, HEAD                 | `lake env lean Audit.lean`                               | 10.310 teoremi; solo `propext`, `Classical.choice`, `Quot.sound` |
| Build `descent/`, HEAD                   | `lake exe cache get && lake build --wfail`               | exit 0 (3.609 job)                                               |
| Audit `descent/`, HEAD                   | `lake env lean Audit.lean`                               | 83 teoremi; assiomi standard                                     |
| Build + audit core, `acc7d5b`            | idem                                                     | exit 0; 10.309 teoremi                                           |
| Build + audit `descent/`, `acc7d5b`      | idem (pacchetti Mathlib riusati)                         | exit 0; 83 teoremi                                               |
| CI storica 52281961222                   | `gh api …/actions/runs/52281961222`                      | `success`, `head_sha = acc7d5b` (letta, non rieseguita)          |
| Riformulazione Mathlib-pura              | `lake env lean Restate.lean` (file mio, solo scratch)    | compila al primo tentativo; assiomi standard                     |
| Ricerca costrutti che aggirano il kernel | `grep` su `*.lean`                                       | solo `decide +kernel` (verificato dal kernel)                    |
| Oracolo indipendente                     | `python3 run_tests.py`, `sec9.py`                        | 0 anomalie                                                       |
| Suite pytest del repository, HEAD        | `python3 -m pytest -q tests` (Python 3.13)               | exit 0, nessun test fallito                                      |
| Script esempi del manoscritto            | `python3 papers/arithmetic-attainment/check_examples.py` | 8 test, OK                                                       |

**Oracolo (nessun codice di Universe importato).** Verdetti positivi certificati esattamente: unitaria esplicita costruita per riflessioni, `U†U = I` e `|tr(UC)|² = t` in frazioni. Verdetti «ostruito» certificati esattamente (`B ⪰ 0`, `B² = tA`, `tr B = t`, poi test dei due quadrati). Verdetti «irrazionale» numerici a 60 cifre (esatti per n = 2).

- Esempi del manoscritto: `3/4` non raggiunto ✔; `1/2` raggiunto e unitaria del testo verificata ✔; 3×3 singolare ✔; `C_k` per k ≤ 4 con `t = 3k²/4` ✔; diagonali ✔.
- Forza bruta sull'esempio `3/4` con unitarie a denominatore | 65: miglior guadagno 0,749917, mai 0,75.
- Esaustivo 2×2 su entrate in `{0,±1,±i,±1±i}`: 1.889 raggiunti, 1.280 ostruiti, 3.392 irrazionali; coincide con la forma chiusa `F + 2√D`.
- Casuali n = 3, 4 (3.000); strutturati n ≤ 5 con test metamorfici (invarianza per unitarie razionali sui due lati, scala, aggiunta) (400×4); dispari invertibili (600); rango uno (500); diagonali (800).
- Ottimo irrazionale `diag(1, 1+i)`: scarto 8·10⁻⁴ → 2·10⁻¹⁷ al crescere del denominatore, sempre sotto `t`.

**Difetti miei, per trasparenza.** La prima esecuzione dell'oracolo falliva sulle matrici singolari per rumore numerico sugli autovalori nulli; un test finale aveva una chiamata di libreria errata. Entrambi corretti; nessuno riguardava Universe.

**Limiti.** Non eseguiti: `ruff`, `mypy`, `prettier`, matrice Python 3.11/3.14, compilazione LaTeX. Non letti i sorgenti di tutti i 100 moduli Lean: ho letto integralmente `descent/` e le definizioni e gli enunciati principali degli altri file richiesti, non ogni dimostrazione (le verifica il kernel). SageMath non disponibile.

---

## E. Industrial applicability matrix

Premessa: il repository non avanza nessuna di queste applicazioni. La valutazione è sul merito del collegamento.

| Applicazione                                                      | Obiettivo reale                                 | Coincide con `                          | tr(UC)          | ²`?                                                  | Complessi necessari?                            | Unitarietà esatta?                                                                                          | Aritmetica reale del sistema       | Classificazione                                                                             |
| ----------------------------------------------------------------- | ----------------------------------------------- | --------------------------------------- | --------------- | ---------------------------------------------------- | ----------------------------------------------- | ----------------------------------------------------------------------------------------------------------- | ---------------------------------- | ------------------------------------------------------------------------------------------- |
| Certificazione di algoritmi di ottimizzazione                     | limiti duali verificabili                       | solo per la norma nucleare              | no              | no                                                   | floating-point, intervalli                      | **UNSUPPORTED** — è la dualità standard; le enclosure SVD verificate sono più economiche **[DA MEMORIA]**   |
| Software scientifico                                              | accuratezza numerica                            | no                                      | a volte         | no                                                   | floating-point                                  | **UNSUPPORTED**                                                                                             |
| LLVM / MLIR                                                       | equivalenza semantica, costo                    | no                                      | no              | no                                                   | interi, IEEE-754                                | **UNSUPPORTED** — nessun oggetto matematico in comune                                                       |
| Quantizzazione LLM (INT4/INT8)                                    | errore di ricostruzione, perplessità            | no                                      | no (pesi reali) | no (ortogonalità approssimata)                       | fixed-point diadico a denominatore **limitato** | **UNSUPPORTED** — ℚ(i) a denominatori illimitati non è il dominio; sul reale l'ostruzione di norma scompare |
| xLlama / GPU RDNA2                                                | throughput, memoria                             | no                                      | no              | no                                                   | FP16/FP32                                       | **UNSUPPORTED**                                                                                             |
| Beamforming / MIMO                                                | `                                               | h†w                                     | `, sum-rate     | parzialmente (fase globale irrilevante: compatibile) | sì                                              | no (codebook finiti, rumore)                                                                                | fixed-point, sfasatori a pochi bit | **SPECULATIVE** — unica compatibilità di fase, ma l'esattezza è priva di senso sotto rumore |
| DSP                                                               | errore, banda                                   | no                                      | a volte         | sì solo nei transform reversibili interi (lifting)   | fixed-point                                     | **UNSUPPORTED**                                                                                             |
| Comunicazioni ottiche                                             | fedeltà di maglie unitarie                      | parzialmente                            | sì              | no (fasi continue)                                   | analogico                                       | **UNSUPPORTED**                                                                                             |
| Allineamento di embedding                                         | `tr(UC)` **senza modulo**, `U` ortogonale reale | **no** (nessuna libertà di fase)        | no              | no                                                   | floating-point                                  | **CONTRADICTED** — con l'obiettivo effettivo il criterio dei due quadrati non si applica                    |
| _(non richiesta)_ Sintesi esatta quantistica su anelli Clifford+T | unitaria esatta su `ℤ[1/√2, i]`                 | sì come condizione necessaria sul campo | sì              | sì                                                   | anello esatto                                   | **THEORETICALLY JUSTIFIED**, solo come condizione necessaria; il manoscritto lo dice già                    |

Nessuna voce è **VALIDATED**: non esiste alcun beneficio misurato.

**Tre ragioni trasversali.**

1. _Domini aritmetici diversi._ ℚ(i) con denominatori liberi, ℚ reale, diadici, floating-point, fixed-point e INT4/INT8 non sono intercambiabili. Con denominatore limitato l'insieme delle unitarie è finito e il problema è combinatorio; il criterio non dice nulla.
2. _Fase globale._ L'ostruzione esiste solo perché l'obiettivo ignora una fase. Dove la fase conta (Procrustes, allineamento) l'enunciato è un altro.
3. _Nessun valore operativo della non-raggiungibilità._ L'ottimo è approssimabile a piacere; i denominatori crescono linearmente in bit con le cifre richieste (misura del repository: 13–60 bit per cifra decimale). Sapere che l'ottimo esatto non esiste non cambia nessuna decisione ingegneristica. Il manoscritto stesso scrive che il risultato «sets no limit on what can be recovered physically».

---

## F. Audit dei certificati di ottimalità

- **Contributo rispetto allo stato dell'arte:** nessuno sul piano matematico (dualità norma nucleare). Il contributo è la formalizzazione Lean senza radici reali per n = 2.
- **Costo:** la _verifica_ è economica e indipendente (prodotti di matrici in frazioni). La _generazione_ richiede di approssimare la SVD: difficile quanto risolvere. Questo è normale per ogni schema di certificazione, ma non offre vantaggio su decomposizione polare/SVD con aritmetica a intervalli.
- **Conoscenza preventiva dell'ottimo:** per n = 2 no (formula `F + 2√D`); per n ≥ 3 il verificatore polare richiede `R` e `t` forniti dall'esterno.
- **Crescita dei denominatori:** lineare in bit rispetto alle cifre (misurata, non dimostrata in generale; limiti dimostrati solo per n = 2).
- **Questione aperta sulla completezza:** chiusa da un argomento classico (C7).

---

## G. Bias degli LLM — osservazioni e inferenze

**Osservazioni (verificabili).**

- 389 commit dal 10 ottobre al 28 dicembre; 176 il solo 22 dicembre; circa 203 dei 289 commit non di merge portano firma Claude; 37 merge di rami `worktree-agent-*`.
- Il primo enunciato di non-raggiungibilità (`ba74083`) arriva **con** la dimostrazione Lean, sei minuti dopo il risultato costruttivo. La ricerca numerica arriva dopo e la sua nota dice che uno scarto positivo «non esclude un massimo».
- L'intera linea, dal primo lemma alla bozza di preprint, cade entro il 22 dicembre.
- «No obvious precedent» (`eef2c4b`, 11:09) precede la prima ricerca di anteriorità (`4ab4bb2`, 16:40).
- Le revisioni interne hanno trovato: un passaggio che «contradicts Lean», un titolo «verified» smentito dal corpo, test che confrontano una costante con una costante.
- Il linguaggio di novità nel manoscritto è prudente: «we make no claim of priority», «a specialist may regard T2 as folklore».

**Inferenze (mie, non dimostrate).**

- _Trasformazione di mancata convergenza in impossibilità:_ **non riscontrata**.
- _Goal substitution:_ parziale. La domanda sul recupero non è stata abbandonata, ma il titolo si è spostato in circa dodici ore verso l'aritmetica di ℚ(i), cioè verso ciò che il sistema dimostrava facilmente.
- _Overclaiming:_ contenuto nel repository; presente nelle comunicazioni esterne sulle applicazioni.
- _Risultati classici presentati come propri:_ in parte (certificati = norma nucleare; discriminante = Landherr, poi citato).
- _Confusione tra test, prove e rilevanza:_ presente nei numeri riportati (teoremi, test, CI verde), mitigata dalle clausole del manoscritto.
- _Riferimenti inesistenti:_ nessuno trovato tra quelli controllati; diversi citati senza lettura.

Non attribuisco intenzioni o meccanismi interni ai modelli: i dati mostrano un processo che ottimizza per enunciati dimostrabili e li produce in volume, non un processo che inventa risultati falsi.

---

## H. Verdetto scientifico finale

| Dimensione                     | Verdetto                                                                                                                                                                                 |
| ------------------------------ | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Correttezza matematica         | **Alta.** Nessun errore trovato; ricostruzione indipendente concorde.                                                                                                                    |
| Correttezza formale            | **Alta.** Build e audit riprodotti su due snapshot; enunciato principale semanticamente fedele (riformulazione Mathlib-pura). Parte della carta resta non formalizzata, dichiaratamente. |
| Originalità scientifica        | **Non stabilita.** Nessun antecedente trovato per C3/C4; C2, C5, C6, C7 sono noti o corollari immediati di teoria classica.                                                              |
| Non banalità                   | **Bassa–media.** Lemma elementare con un'idea pulita (estremalità della traccia tra le radici coniugate).                                                                                |
| Rilevanza matematica           | **Bassa.** Nota breve o esercizio; possibile interesse marginale per la sintesi esatta.                                                                                                  |
| Applicabilità industriale      | **Nulla allo stato attuale.** Nessuna applicazione validata né teoricamente giustificata tra quelle proposte.                                                                            |
| Affidabilità della metodologia | **Media sul piano formale, bassa sul piano scientifico.** Il kernel garantisce la correttezza; nulla garantisce rilevanza o novità. Manca revisione umana.                               |

**Dimostrato:** C1–C5, C8, C9; C7 nei tre casi Lean e, con l'argomento qui sopra, in generale.
**Plausibile, non formalizzato:** C6; che C3/C4 non siano in letteratura in questa forma.
**Da ritirare o riformulare:**

1. ogni affermazione di applicabilità a AI, compilatori, quantizzazione, GPU, telecomunicazioni, DSP, ottica, embedding;
2. la Questione 3 come problema aperto;
3. la presentazione dei certificati senza riferimento alla norma nucleare;
4. qualunque formulazione più forte di «lemma elementare non trovato in letteratura» riguardo alla novità;
5. la frase del README «were not found in the literature» andrebbe accompagnata da «in ricerche condotte da AI, senza revisione specialistica».

**Raccomandazione.** Prima di qualunque nuova pubblicazione: sottoporre le due pagine essenziali (C3, C4, C5) a uno specialista di forme hermitiane, con la domanda esplicita «è folklore?», e consultare direttamente Scharlau cap. 10 e Knus–Merkurjev–Rost–Tignol §12–14, che nessuna delle due ricerche AI ha potuto aprire.
