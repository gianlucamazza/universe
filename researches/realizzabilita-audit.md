# Realizzabilità razionale e audit del criterio generale

Due domande sono state trattate finora sotto lo stesso nome e vanno separate.

- **(a) Stato.** Data una legge di registri con masse razionali, esiste uno stato
  puro su ℚ(i) che la produce?
- **(b) Porta.** Dati due rami su ℚ(i), esiste una porta su ℚ(i) che nessun'altra
  porta su ℚ(i) supera?

La (a) dipende da somme di **quattro** quadrati razionali e, per il teorema di
Lagrange, non ha ostacoli se è disponibile un bit ancillare. La (b) dipende da somme
di **due** quadrati e ha un ostacolo vero. Questa nota registra che cosa è dimostrato
per ciascuna, l'audit indipendente di `descent/` e gli obiettivi ancora aperti.

## (a) Realizzare una legge di registri

Una legge assegna a ogni parola w una massa P(w). Uno stato ψ con un bit ancillare
non letto ha due ampiezze per parola e massa |ψ(w, 0)|² + |ψ(w, 1)|².

Il modulo `Universe.StateRealization` dimostra, nel nucleo e senza Mathlib:

- `Universe.StateRealization.realizable_iff`: uno stato su ℚ(i) con un bit ancillare
  realizza P se e solo se ogni P(w) è somma di quattro quadrati razionali.
  `Universe.StateRealization.normalized` dà la norma dello stato: la somma delle masse.
- `Universe.StateRealization.clear`: se p = n/d in forma ridotta e
  n·d = a² + b² + c² + d′² con interi, allora (a/d)² + (b/d)² + (c/d)² + (d′/d)² = p.
  È la costruzione della [nota sui tre lettori](tre-lettori.md), con i testimoni
  dati in ingresso.
- `Universe.StateRealization.euler`: l'identità di Eulero, che riduce i testimoni
  ai fattori.
- `Universe.StateRealization.lagrange_iff`: **ammesso** l'enunciato di Lagrange sui
  naturali, scritto come ipotesi `Universe.StateRealization.Lagrange`, le leggi
  realizzabili sono esattamente quelle a masse non negative.
- `Universe.StateRealization.flat_iff`: senza ancilla ogni massa deve essere somma
  di due quadrati razionali.
- `Universe.StateRealization.ancilla_needed`: la legge (1/4, 3/4) su un bit non è
  realizzata da nessuno stato su ℚ(i) senza ancilla, per
  `Universe.AccessCeiling.no_three_quarters`, ed è realizzata con un bit ancillare
  da ampiezze esplicite.

`lagrange_iff` prende il teorema di Lagrange come ipotesi e non come assioma. Il
teorema è ora dimostrato nel nucleo, in `Universe.FourSquares.lagrange`, e
`Universe.FourSquares.realizable_iff` è l'enunciato senza ipotesi: si veda la
[nota sui quattro quadrati](quattro-quadrati.md). In Python
`universe/triple_readers.py` cerca i testimoni per enumerazione e
`universe/four_squares.py` li costruisce con la discesa della prova.

Prima di questo modulo il nucleo conteneva solo leggi, come
`Universe.TripleReaders.realizes_zero`, e stati espliciti per singoli esempi. La
frase «per il teorema dei quattro quadrati» delle note era un argomento in prosa.

## (b) Una porta razionale massima

Qui lo stato è già dato: due rami su ℚ(i), con matrice incrociata G e C = Gᵀ.
Che cosa è dimostrato:

| Enunciato                                                                 | Dove                                                                               | Dipendenze |
| ------------------------------------------------------------------------- | ---------------------------------------------------------------------------------- | ---------- |
| due parole: taglio razionale e criterio del massimo                       | `Universe.RationalCut.cut`, `Universe.RationalCut.maximum_iff`                     | nucleo     |
| ogni dimensione: una porta è massima se e solo se è allineata             | `Universe.VisibilityMaximum.aligned_iff`, `Universe.VisibilityMaximum.maximum_iff` | nucleo     |
| ogni dimensione: massimo non nullo se e solo se C†C = \|c\|² R²           | `Universe.VisibilityMaximum.polar_iff`                                             | nucleo     |
| data R, t è raggiunto se e solo se è somma di due quadrati                | `Universe.VisibilityMaximum.criterion`                                             | nucleo     |
| certificato finito: bersaglio, fattori e ottimo esatto                    | `Universe.VisibilityPolar.certified_optimum`                                       | nucleo     |
| rango uno, almeno due parole: estremo \|x\|²\|y\|² e criterio del massimo | `Universe.RankOne.cut`, `Universe.RankOne.maximum_iff`                             | nucleo     |
| diagonali, ogni dimensione: taglio a n radici e criterio del massimo      | `Universe.DiagonalWords.cut`, `Universe.DiagonalWords.maximum_iff`                 | nucleo     |
| t = (tr √(C†C))² è il massimo complesso e l'estremo superiore razionale   | `Descent.complex_maximum`, `Descent.rational_supremum`                             | Mathlib    |
| t è raggiunto se e solo se è somma di due quadrati razionali              | `Descent.criterion`, `Descent.maximum_iff`                                         | Mathlib    |
| n dispari e C invertibile: basta t razionale                              | `Descent.odd_two_squares`, `Descent.odd_maximum_iff`                               | Mathlib    |

Le due domande sono indipendenti. Nell'esempio di
`Universe.AccessCeiling.normalized_no_maximum` e in
`Universe.VisibilityCut.no_maximum` gli stati sono espliciti su ℚ(i), quindi la (a)
è risolta, e nessuna porta su ℚ(i) è massima. Nel verso opposto la legge (1/4, 3/4)
non pone nessuna domanda sulle porte e ha già un ostacolo senza ancilla. Lo stesso
numero 3/4 compare nei due casi per ragioni diverse: come massa gli servono quattro
quadrati e li ha, come valore di un guadagno gliene servono due e non li ha.

## Audit di `descent/`

Eseguito, non solo letto, in un clone pulito del commit, con la procedura di
`verify.sh` per la cache.

| Voce                 | Valore                                                                       |
| -------------------- | ---------------------------------------------------------------------------- |
| Commit               | `ed831e6e354d1fa1e5ec63d1a8b9aa66a9fc2c9f`                                   |
| Lean                 | 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`                    |
| Mathlib              | `d13f23b723b8a846827a245b89c10fc7d3f11612` (`v4.34.1`), uguale al manifesto  |
| Piattaforma          | Linux x86_64                                                                 |
| `lake build --wfail` | riuscito, 3609 job; nucleo e `Descent` compilati da zero                     |
| `Audit.lean`         | 80 teoremi con radice `Descent`, 48 dei quali dichiarati nei sorgenti        |
| Assiomi              | `propext`, `Classical.choice`, `Quot.sound`; nessun altro, anche transitivo  |
| Cache                | `~/.cache/universe/mathlib-b37003d78c6293df14595fe22dbe7be142f743d8`, 4,0 GB |

La cache contiene solo la chiusura dei moduli di Mathlib importati, non tutta
Mathlib; `verify.sh` la riusa con la stessa chiave. Nei sorgenti di `descent/` non
compaiono `sorry`, `admit`, `axiom`, `native_decide` né `set_option`.

Controlli sugli enunciati, con esempi Lean compilati contro la stessa build e non
aggiunti al repository:

- **Singolari e dimensione qualunque.** `Descent.criterion`, `Descent.maximum_iff` e
  `Descent.rational_supremum` hanno come sola ipotesi la matrice G, per ogni n,
  compreso n = 0. Nessuna ipotesi di rango.
- **Matrice nulla.** Per G = 0 l'ottimo è 0 e `Descent.criterion` dà una porta che lo
  raggiunge. Nella prova il caso t = 0 usa l'identità e non divide per √t.
- **Ostacolo di norma.** Da `optimum G = 3/4` seguono insieme l'assenza di un massimo
  e il fatto che 3/4 resta l'estremo superiore, in ogni dimensione.
- **Dimensione dispari.** `Descent.odd_maximum_iff` richiede `Odd n` e
  `(ofColumns G).det ≠ 0`. Ne segue che una matrice invertibile 3×3 non ha ottimo 3/4.
- **Estremo superiore e raggiungimento.** `Descent.rational_supremum` è un `IsLUB`
  sull'insieme dei guadagni razionali. `Descent.criterion` e `Descent.maximum_iff`
  sono enunciati separati. In nessun punto l'estremo superiore è preso per un valore
  raggiunto.

### Scarti fra prosa ed enunciati

Nessuno scarto rende falso un enunciato. Le differenze di forma sono queste.

1. `Universe.VisibilityPolar.criterion_of_witnesses` chiede un certificato per
   **ogni** c con |c|² = t, compresi i fattori del limite superiore. La conclusione
   dice solo che t è raggiunto, non che è l'ottimo: i fattori sono ipotesi non
   usate dalla conclusione. L'ottimalità è in
   `Universe.VisibilityPolar.certified_optimum`.
2. `Universe.VisibilityPolar.norm_obstruction` vale per ogni razionale t che non è
   una norma, senza legame con l'estremo superiore. Che t sia l'estremo superiore
   va provato a parte.
3. Il punto 1 della [nota sul massimo](massimo-razionale.md) parla di c̄·M
   hermitiana e positiva per c ≠ 0 e di M = 0 per c = 0.
   `Universe.VisibilityMaximum.aligned_iff` usa una sola condizione,
   Im(c̄q) = 0 e |q|² ≤ |w|² Re(c̄q) con q = w†Mw, che copre i due casi. La forma
   in prosa è una conseguenza, non un teorema a sé.
4. `Universe.VisibilityMaximum.criterion` ha a sinistra «esiste una porta massima di
   valore t», più forte di «t è raggiunto» del punto 3 della stessa nota. L'ipotesi
   è t ≠ 0, non t > 0.
5. Dei due controesempi generali della nota sul massimo, la matrice 3×3 di rango uno
   è ora in Lean, `Universe.RankOne.three_quarters`; la somma diretta in dimensione
   pari no, ed è controllata in Python. In Lean c'è anche l'esempio 2×2 invertibile
   `Universe.VisibilityOptimum.obstructed`.
6. La [mappa dei risultati](recupero-sintesi.md) elenca ancora fra le domande aperte
   un criterio esatto dell'ottimo oltre le matrici diagonali. Il criterio esiste, in
   `descent/` con Mathlib; aperta è solo la versione senza Mathlib.

## Oracolo indipendente in Python

[I test](../tests/test_attainment_oracle.py) confrontano i testimoni di
`universe/visibility_optimum.py` e `universe/visibility_polar.py` con tre oracoli
scritti nel file di test, in interi e frazioni, senza l'aritmetica del pacchetto.

- **Norma traccia per quadrati.** t è la radice più grande del polinomio le cui
  radici sono (±σ₁ ± σ₂ ± …)², scritto dai coefficienti del polinomio
  caratteristico di C†C. In dimensione due è (s − F)² − 4D. In dimensione tre, con
  e₂ = (s − tr A)/2, è (e₂² − c₂)² − 4 s det A. La radice più grande si riconosce
  dai coefficienti dello sviluppo in t + x, tutti non negativi.
- **Criterio di Fermat** per le somme di due quadrati razionali, per divisione.
- **Ricerca esaustiva** su tutte le 1440 unitarie 2×2 a entrate in ℤ[i]/5, sulle
  4320 a entrate in ℤ[i]/10 e su 7776 unitarie 3×3 prodotte da rotazioni piccole.

Sulle 1296 matrici 2×2 di una griglia, 1260 non diagonali, l'ottimo è raggiunto in
354 casi, è razionale e mancato in 172, è irrazionale in 770: sempre d'accordo con
gli oracoli. Negli esempi costruiti da una porta della famiglia la ricerca trova
esattamente t. Negli ostacoli stretti resta sotto: per le due matrici 2×2 non
diagonali con t = 3/16 arriva a 1313/7200 e 937/5000. Sono coperti anche matrici
3×3 singolari non diagonali, la matrice nulla, il rango uno con t = 3/4, la somma
diretta in dimensione quattro e l'esempio a estremo superiore irrazionale.

Una ricerca finita non dà limiti superiori. Controlla che nessuna porta enumerata
superi t, che t sia toccato quando il testimone esiste e che non lo sia quando
manca.

## Obiettivi aperti, distinti

1. **Lagrange nel nucleo.** Chiuso: `Universe.FourSquares.lagrange`, senza Mathlib.
   Si veda la [nota sui quattro quadrati](quattro-quadrati.md).
2. **Criterio generale senza Mathlib.** Aperto per una matrice qualunque. Nel nucleo
   sono chiusi, con estremo superiore e criterio, il caso a due parole, il rango uno con
   almeno due parole (`Universe.RankOne.supremum_attained_iff`) e le matrici diagonali
   in ogni dimensione (`Universe.DiagonalWords.maximum_iff`). Mancano la discesa, cioè
   che t razionale dia R su ℚ(i), la densità per una matrice qualunque e l'enunciato
   di t senza numeri reali; l'elenco è nella [nota sul massimo](massimo-razionale.md).
3. **Completezza dei certificati del limite superiore.** Chiusa per due parole
   accessibili (`Universe.CertificateCut.cut`), per le matrici diagonali con un numero
   qualsiasi di parole (`Universe.DiagonalWords.certificate_cut`,
   `Universe.DiagonalWords.no_gap`) e, con almeno due parole, per il rango uno
   (`Universe.RankOne.certificate`, `Universe.RankOne.certificate_cut`). Si veda la
   [nota sulla completezza](completezza-certificati.md). Per una matrice qualunque con
   più di due parole resta aperta, e non è dimostrata in Lean l'esistenza dei fattori a
   partire da R positiva: in Python li produce una decomposizione LDL.
4. **Grandezza dei denominatori.** Per due parole c'è un limite dimostrato: un
   certificato a distanza 2/N dall'estremo con interi sotto 137 g⁴ H⁴ N²
   (`Universe.WitnessBound.small_certificate`) e una porta con interi sotto
   504 · 252³ · H¹⁴ N⁸ (`Universe.WitnessBound.small_gate`), nella
   [stessa nota](completezza-certificati.md). Sono limiti superiori per una
   costruzione; non c'è nessun limite inferiore, nessun limite per i fattori di R né
   per i quattro quadrati. Le ricerche di due quadrati sono esaustive, con costo che
   cresce con numeratore per denominatore.
5. **Estrazione automatica di R e t** da una matrice qualunque: non implementata.
6. **Altri campi di coefficienti.** Solo dopo i punti precedenti; in Lean la discesa
   è già per un sottocampo qualunque, il criterio no.

## Portata

Questa nota non rivendica novità. Riordina risultati già presenti, aggiunge la
costruzione condizionale degli stati e registra un controllo. Il teorema dei quattro
quadrati è di Lagrange e l'identità è di Eulero.

La [riduzione a due tagli spettrali](root-from-cut.md) ricava il lemma di discesa anche quando il quadrato è singolare.
