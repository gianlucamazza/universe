# Da dove viene la regola di Born

Nota della tappa M5 di `plans/roadmap.md`. Dice dove sta la regola di Born nel nucleo, che cosa i teoremi noti ne derivano, e che cosa costerebbe derivarla qui. I nomi in corpo di testo sono lemmi di Lean 4.34.1.

## Dove sta

Nel nucleo il peso di un esito è il modulo quadro di un'ampiezza: `columnBorn`, `bornPair`, `bornOct`. È una definizione. `projector_born` dice che coincide con `⟨ψ|Π₀|ψ⟩`. `pointer_born` sposta la definizione dal sistema all'apparato, ma non la deriva: il peso dell'apparato è ancora un modulo quadro.

Ciò che i teoremi mostrano è la coerenza della scelta. I pesi sommano a `1` (`ground_prob_sum`). La loro somma è conservata da `Φ` (`literal_evolution_norm`). I pesi restano invariati se stato e base ruotano insieme (`conj_born`), e un apparato lontano non li sposta (`no_signalling_any_0`).

## Che cosa si deriva altrove

**Gleason (1957).** Su uno spazio di Hilbert di dimensione almeno 3, ogni misura di probabilità sui sottospazi chiusi, additiva sulle famiglie di sottospazi ortogonali, è data da un operatore densità con la regola della traccia. In dimensione 2 il teorema è falso: un solo qubit ammette assegnazioni non quadratiche.

**Busch (2003).** Se la probabilità è definita sugli effetti, cioè sulle misure POVM, e non solo sui proiettori, la stessa conclusione vale anche in dimensione 2, con una prova breve. Caves, Fuchs, Manne e Renes (2004) danno una prova elementare sulle POVM che copre anche il qubit e gli spazi vettoriali su campi razionali, dove il teorema originale fallisce.

**Zurek (2003).** L'«envariance»: in uno stato entangled con l'ambiente, una simmetria che scambia i rami dà pesi uguali ai rami di ampiezza uguale. Da lì la regola del modulo quadro. L'argomento presuppone la struttura del prodotto tensoriale e una nozione di indipendenza dall'ambiente.

**Deutsch (1999), Wallace (2012).** Nell'interpretazione a molti mondi, un agente razionale che rispetta alcune regole di decisione deve pesare i rami con il modulo quadro.

## Che cosa costerebbe qui

Il teorema di Gleason chiede l'analisi su uno spazio di dimensione almeno 3 e una misura su tutti i sottospazi. Senza Mathlib è fuori portata. La versione di Busch è algebrica: lineare negli effetti, normalizzata, positiva. La sua prova ricava la linearità sui coefficienti razionali e la estende ai reali per continuità, e nel nucleo la continuità non c'è. La versione di Caves, Fuchs, Manne e Renes sugli spazi su campi razionali non ha bisogno di quel passo: è la più vicina a un nucleo i cui coefficienti sono razionali di Gauss.

## Effetti diagonali razionali

`Universe.Effects` considera una funzione razionale `f(x,y)` sull'effetto diagonale di entrate `x,y ∈ [0,1]`. Si richiede additività solo quando la somma è ancora un effetto. Per ogni razionale dell'intervallo, `ray` ricava la linearità su un asse sommando copie di `1/d`, dove `d` è il denominatore. `diagonal` combina i due assi.

Con `f(1,1) = 1` resta libero il parametro `p = f(1,0)`. Anche imponendo valori fra zero e uno esistono due assegnazioni distinte, `f(x,y) = x` e `g(x,y) = y` (`nonunique`). Una volta fissato il valore di un proiettore, `calibrated` dimostra

```
f(x,y) = x p + y (1 − p).
```

Per lo stato campione si **assume** `p = 9/25`. Il peso complementare e tutti gli effetti diagonali seguono da questa ipotesi (`reference_point`). Resta aperto il legame fra lo stato e la calibrazione. Per gli effetti non diagonali servono quattro calibrazioni, e bastano: si veda [la nota sugli effetti generali](effetti-generali.md). Le prove sono indipendenti dalle scelte interpretative della misura.

## Fonti

- A. M. Gleason, «Measures on the closed subspaces of a Hilbert space», _J. Math. Mech._ 6, 885 (1957).
- P. Busch, «Quantum states and generalized observables: a simple proof of Gleason's theorem», _Phys. Rev. Lett._ 91, 120403 (2003).
- C. M. Caves, C. A. Fuchs, K. K. Manne, J. M. Renes, «Gleason-type derivations of the quantum probability rule for generalized measurements», _Found. Phys._ 34, 193 (2004).
- W. H. Zurek, «Environment-assisted invariance, entanglement, and probabilities in quantum physics», _Phys. Rev. Lett._ 90, 120404 (2003).
- D. Deutsch, «Quantum theory of probability and decisions», _Proc. R. Soc. Lond. A_ 455, 3129 (1999).
- D. Wallace, _The Emergent Multiverse_, Oxford University Press, 2012.
