# Da Choi a Kraus, il massimo su due registri, uno schema a due stadi

## Domanda

La nota sulla [completa positività](canali-completi.md) lasciava aperti tre punti: il verso inverso della completa positività, il massimo del recupero dopo un canale su più di un registro, uno schema a due stadi a guadagno ignoto. Che cosa si dimostra, in forma esatta sui razionali di Gauss, e dove le radici quadrate fermano l'enunciato?

## Da Choi a Kraus

Una lista di Kraus pesata è una lista di coppie (w, K): ρ ↦ Σ w K ρ K†. La nota precedente dimostrava che con pesi non negativi la mappa è completamente positiva. Qui c'è il verso opposto.

La matrice di Choi di una mappa E ha indici (uscita, ingresso):

    J in ((r, a), (c, b)) = E(|a⟩⟨b|) in (r, c)

Una mappa è lineare sulla lista degli indici se è determinata dai valori sulle unità di matrice. È un'ipotesi: una funzione qualunque sulle matrici non lo è.

**Fattorizzazione razionale.** Una matrice hermitiana e positiva è una somma di proiettori di rango uno

    M = Σ w |v⟩⟨v|

con pesi razionali non negativi e vettori razionali. L'eliminazione è quella che decide la positività (`Universe.PsdDecision.elim`), con in più la raccolta dei termini: un pivot nullo ha la colonna nulla e si salta; un pivot d > 0 dà il peso 1/d e la colonna del pivot, e si passa al residuo di Schur. I termini sono al più quanti gli indici. Non servono radici: la radice di d resta nel peso.

**Il criterio.** Una mappa lineare ha una lista di Kraus a pesi razionali non negativi se e solo se la sua matrice di Choi è hermitiana e positiva. Un verso è la nota precedente: la matrice di Choi è E ⊗ id applicata a Σ |a a⟩⟨b b|, che è positiva. L'altro verso è la fattorizzazione: ogni vettore v su (uscita, ingresso) si legge come operatore K con K in (r, a) = v in (r, a). La lista ha al più n² operatori per un sistema di dimensione n.

**La traccia è una condizione separata.** Per una mappa uguale a una lista di Kraus, la lista conserva la traccia se e solo se la traccia parziale di J sull'uscita è l'identità:

    Σ_r J in ((r, a), (r, b)) = δ_ab

Le due condizioni sono indipendenti. La mappa ρ ↦ ρ/2 + XρX ha matrice di Choi positiva e non conserva la traccia. La trasposta conserva la traccia e non ha matrice di Choi positiva.

**Senza pesi non servono radici.** L'attesa era che una lista senza pesi chiedesse √w. Non è così. Ogni razionale w ≥ 0 è |g|² + |h|² con g, h razionali di Gauss: è il teorema dei quattro quadrati (`Universe.FourSquares.rational_iff`). Quindi il termine (w, K) è uguale ai due termini (1, g K) e (1, h K), e ogni lista a pesi non negativi è uguale, come mappa, a una lista senza pesi con il doppio degli operatori.

**Quello che si perde è il numero di operatori.** Sia

    V = ( 1      −1 + i )
        ( 1 + i     1   )        V†V = 3

Il canale ρ ↦ V ρ V† / 3 è unitario: ha un solo termine pesato, completo e unitale. Non ha nessuna lista di un solo operatore senza peso: servirebbe |K₀₀|² = 1/3, e 3 non è somma di due quadrati razionali. Con due operatori esiste: 1/3 = |(1 + i)/3|² + |1/3|². Il rango di Choi, cioè il numero minimo di termini pesati, non è sempre raggiunto da una lista razionale senza pesi.

## Il massimo su due registri

Il registro ha stati u, v nei due rami; dopo il canale il blocco fuori diagonale è C = E(|u⟩⟨v|) e la porta U vale V² = |tr(C U†)|². Su un registro l'estremo superiore sulle porte razionali è il taglio F + 2√D (`Universe.ChannelOptimum.gate_cut`). Qui i registri sono due e la porta è una qualunque isometria sulla coppia, anche non prodotto.

**Porte prodotto.** Per due canali indipendenti il blocco fra due parole prodotto è C₁ ⊗ C₂: il canale prodotto, con operatori K₁ ⊗ K₂ e pesi w₁ w₂, manda |u₁u₂⟩⟨v₁v₂| nel prodotto tensore dei due blocchi, in ogni dimensione e per ogni lista di Kraus (`Universe.ProductOptimum.independent_block`; `Universe.ProductOptimum.independent_qubits` è il caso di due registri di un qubit fra |00⟩ e |11⟩), e il canale prodotto di due canali completi è completo (`Universe.ProductOptimum.kron_complete`). La porta U₁ ⊗ U₂ vale il prodotto dei due valori. Quindi ogni prodotto q₁ q₂ di razionali non negativi sotto i due tagli è superato da una porta prodotto razionale. Sulle porte prodotto il taglio è esatto: un razionale q ≥ 0 è superato se e solo se q ≤ q₁ q₂ con q₁, q₂ sotto i due tagli.

**Certificati.** Se il blocco è

    C = Σ w |a⟩⟨b|        w ≥ 0

ogni porta isometrica ha V² ≤ (Σ w ‖a‖²)(Σ w ‖b‖²). Vale in ogni dimensione. I certificati si moltiplicano: i termini di C₁ ⊗ C₂ sono i prodotti dei termini, e i due costi sono i prodotti dei costi. Un certificato per ciascun blocco limita quindi tutte le porte della coppia, anche quelle che creano entanglement fra i registri.

**Il certificato del taglio.** Per un blocco due per due, δ > 0 razionale con D ≤ δ², e L = C†C + δ, i termini sono

    (1, C e_j, e_j − δ L⁻¹ e_j)        (δ, e_j, L⁻¹ C† e_j)        j = 0, 1

La somma ridà C per ogni matrice al posto di L⁻¹. I costi sono F + 2δ a sinistra e (2D + δF)/κ a destra, con κ = det L = D + δF + δ². Il secondo è al più 1 esattamente quando D ≤ δ² (`Universe.ProductOptimum.cut_cost_iff`). Tutto è razionale: l'unica divisione è per κ.

**L'estremo superiore su tutte le porte.** Diciamo che t sta sul taglio o sopra se t ≥ F e (t − F)² ≥ 4D. Per due blocchi e due razionali t₁, t₂ sui due tagli o sopra, ogni porta isometrica sulla coppia ha

    V² ≤ t₁ t₂

Con il punto precedente, l'estremo superiore su tutte le porte della coppia è il prodotto dei due tagli, (F₁ + 2√D₁)(F₂ + 2√D₂): le porte non prodotto non lo superano. Sulla carta è la moltiplicatività della norma di traccia; qui è un enunciato senza radici.

**Quando è un massimo.** Se per ciascun blocco D = δ² e F + 2δ è somma di due quadrati razionali, il prodotto è raggiunto da una porta prodotto razionale ed è il massimo su tutte le porte. La condizione è sufficiente e non necessaria. Per il canale `halved` della nota precedente, ½ SρS† + ½ HρH, su un registro l'estremo superiore 3/4 non è raggiunto da nessuna porta razionale, perché 3/4 non è somma di due quadrati razionali. Su due registri indipendenti l'estremo superiore è 9/16 = (3/4)², ed è raggiunto. La matrice

    W = C + (det C / δ) adj(C)†        W†W = 3/4

è razionale, e la porta (4/3) W ⊗ W è razionale, isometrica, e vale esattamente 9/16. È il prodotto di due porte locali W/√(3/4) che razionali non sono. Nessun prodotto di porte locali razionali raggiunge 9/16. L'ostruzione aritmetica di un registro sparisce su due: conta che il prodotto t₁ t₂ sia somma di due quadrati, non i singoli fattori.

**Blocchi polari, anche correlati.** Se C = P G con P hermitiano e positivo e G† isometrica, allora V² ≤ (tr P)² per ogni porta isometrica. Il certificato è la fattorizzazione razionale di P della sezione precedente. Vale in ogni dimensione e non chiede che il canale sia un prodotto. La porta G ha guadagno tr P (`Universe.ProductOptimum.polar_attained`). Su una matrice quadrata finita G† isometrica implica G isometrica, quindi il limite è sempre un massimo, raggiunto da G; il nucleo non dimostra questa implicazione, e `Universe.ProductOptimum.polar_maximum` la prende come ipotesi. I due esempi `mixed_pair` e `twin_phase` sono dimostrati a parte, il primo con `product_polar` e il secondo con `polar_upper`.

| Canale su due registri              | Estremo superiore | Massimo | Porta       |
| ----------------------------------- | ----------------- | ------- | ----------- |
| bit flip 1/5 ⊗ depolarizzante 1/4   | 9/16              | sì      | X ⊗ X       |
| flip di fase correlato 1/5, un bit  | 9/25              | sì      | 1 ⊗ X       |
| `kicked` ⊗ `kicked`                 | (3/8 + √2/4)²     | no      | —           |
| `halved` ⊗ `halved`                 | 9/16              | sì      | (4/3) W ⊗ W |
| `halved` ⊗ `halved`, porte prodotto | 9/16              | no      | —           |

Il flip di fase correlato applica Z ⊗ Z con probabilità p; il blocco è fra le parole 00 e 01. Per `kicked` ⊗ `kicked` l'estremo superiore è irrazionale e V² è razionale: nessuna porta razionale lo raggiunge. In Lean l'enunciato è la coppia di limiti senza radici; l'irrazionalità del prodotto dei tagli non è scritta come teorema.

## Uno schema a due stadi

Il guadagno è reale, a = V z con |z| = 1, e ignoto. Il primo stadio usa n prove per asse e ne ricava una stima razionale ĝ del guadagno: una regola qualunque sugli esiti, mai nulla. Il secondo usa m prove fresche per asse, con media complessa â₂, e restituisce

    ẑ = â₂ / ĝ

Nessuno dei due stadi usa il guadagno vero. Lo schema è a due stadi nella stima: le direzioni di misura restano X e Y.

**Scostamento e varianza.** Per ogni bersaglio b, m E|â − b|² = (2 − |a|²) + m |a − b|².

**Rischio esatto.** Per ogni regola razionale mai nulla,

    m E|ẑ − z|² = E₁[ ((2 − V²) + m (V − ĝ)²) / ĝ² ]

dove E₁ è la media sugli esiti del primo stadio. È un razionale. Il primo termine è il rischio a guadagno noto con ĝ al posto di V. Il secondo è l'errore sul guadagno: non scende con m.

**Con una soglia.** Se r₀ ≤ ĝ con r₀ > 0, allora

    r₀² m E|ẑ − z|² ≤ (2 − V²) + m E₁(V − ĝ)²

e per Markov r₀² m δ² P(|ẑ − z|² ≥ δ²) sta sotto lo stesso valore. La soglia sulla stima è ciò che il [limite necessario](canali-kraus.md) chiede al guadagno: senza, nessun numero di copie basta (`Universe.AdaptiveGain.no_uniform_samples`).

**Guadagno nullo.** Con V = 0 il rischio è almeno 1 per ogni fase e ogni regola: quanto restituire sempre zero. Lo schema non impara nulla, come deve.

**Moduli diversi.** Con una regola costante g il rischio è ((2 − V²)/m + (V − g)²)/g². A g = V è il rischio a guadagno noto. Altrimenti resta il pavimento (V − g)²/g² per ogni m. Con guadagno vero 3/5 creduto 1: m E|ẑ − z|² = 41/25 + m · 4/25.

**L'ostruzione.** La regola naturale è ĝ = |â₁|, che non è razionale (`Universe.AdaptiveGain.direction_irrational`). Con quella regola E₁(V − ĝ)² ≤ (2 − V²)/n sulla carta, per la disuguaglianza triangolare inversa; non è formalizzato, e il rischio esatto con quella regola contiene radici. L'enunciato razionale più vicino è quello sopra, per una regola razionale qualunque. La regola razionale provata è grossolana: il massimo fra la soglia e i moduli delle due componenti di â₁. Sta fra V/√2 e V quando la stima è esatta, quindi non è consistente. Con a = 3/5, soglia 1/2 e due prove per asse nel primo stadio:

    m E|ẑ − z|² = 1517/625 + m · 88/625

## Che cosa resta aperto

- **Mappe non lineari e ausiliari.** Il criterio di Choi è enunciato per mappe lineari date. L'equivalenza fra «positiva per ogni ausiliario», nel senso della nota precedente, e «matrice di Choi positiva» non è scritta come teorema a sé.
- **Più di due registri, blocchi più grandi.** Il certificato del taglio è per blocchi due per due. I certificati si moltiplicano in ogni dimensione, quindi n blocchi di un qubit seguono per induzione; l'induzione non è scritta. Per un blocco di dimensione maggiore il taglio non è una sola radice.
- **Canali correlati in generale.** Per un blocco su due registri che non è un prodotto c'è solo il caso polare. Il taglio di una matrice quattro per quattro qualunque non è trattato.
- **Quando il massimo esiste su due registri.** La condizione sufficiente è dimostrata; l'esempio `halved` mostra che la condizione locale non è necessaria. Il criterio esatto non è dimostrato. Sulla carta, per blocchi invertibili con D₁, D₂ quadrati razionali, il massimo esiste se e solo se t₁ t₂ è somma di due quadrati razionali; non è formalizzato. Il caso con √D irrazionale non è analizzato.
- **Regola consistente per il guadagno.** Una stima razionale di V con errore che scende con n chiede un'approssimazione razionale della radice. Non è costruita. Lo schema non adatta le direzioni di misura: uno schema che sceglie la quadratura del secondo stadio dagli esiti del primo non è trattato.
- **Rischio della direzione.** Il rischio esatto di â/|â| resta quello della nota precedente: razionale solo per scale razionali, irrazionale alla normalizzazione vera.

## Evidenza e limiti

[ChoiKraus.lean](../Universe/ChoiKraus.lean) dimostra:

- la fattorizzazione: `Universe.ChoiKraus.total_two`, `Universe.ChoiKraus.form_two`, `Universe.ChoiKraus.diag_nonneg`, `Universe.ChoiKraus.zero_column`, `Universe.ChoiKraus.step_conj`, `Universe.ChoiKraus.step_positive`, `Universe.ChoiKraus.step_hermitian`, `Universe.ChoiKraus.factor_length`, `Universe.ChoiKraus.factor_spec`, `Universe.ChoiKraus.factor_positive`, `Universe.ChoiKraus.spread_positive`;
- la matrice di Choi: `Universe.ChoiKraus.kern_kraus`, `Universe.ChoiKraus.ofChoi_unit`, `Universe.ChoiKraus.conj_entry`, `Universe.ChoiKraus.apply_kern`, `Universe.ChoiKraus.choi_apply`, `Universe.ChoiKraus.apply_linear`, `Universe.ChoiKraus.omega_positive`, `Universe.ChoiKraus.kraus_choi_positive`, `Universe.ChoiKraus.kraus_choi_hermitian`;
- il criterio: `Universe.ChoiKraus.choi_kraus`, `Universe.ChoiKraus.fromChoi_length`, `Universe.ChoiKraus.choi_iff`;
- la traccia: `Universe.ChoiKraus.gram_kern`, `Universe.ChoiKraus.choi_trace`, `Universe.ChoiKraus.choi_channel`;
- le liste senza pesi: `Universe.ChoiKraus.conj_scale`, `Universe.ChoiKraus.split_apply`, `Universe.ChoiKraus.two_norms`, `Universe.ChoiKraus.unweighted`, `Universe.ChoiKraus.third_complete`, `Universe.ChoiKraus.third_unital`, `Universe.ChoiKraus.third_no_single`, `Universe.ChoiKraus.third_two`, `Universe.ChoiKraus.third_rank`.

[ProductOptimum.lean](../Universe/ProductOptimum.lean) dimostra:

- le porte prodotto: `Universe.ProductOptimum.gain_kron`, `Universe.ProductOptimum.kron_isometry`, `Universe.ProductOptimum.product_value`, `Universe.ProductOptimum.product_lower`, `Universe.ProductOptimum.product_gates_cut`;
- i canali indipendenti: `Universe.ProductOptimum.conj_kron`, `Universe.ProductOptimum.apply_kron`, `Universe.ProductOptimum.independent_block`, `Universe.ProductOptimum.independent_qubits`, `Universe.ProductOptimum.independent_upper`, `Universe.ProductOptimum.kron_weights`, `Universe.ProductOptimum.gram_kron`, `Universe.ProductOptimum.kron_complete`;
- i certificati: `Universe.ProductOptimum.gain_bil`, `Universe.ProductOptimum.certificate`, `Universe.ProductOptimum.bil_kron`, `Universe.ProductOptimum.cost_kron`, `Universe.ProductOptimum.tensor_certificate`;
- il taglio: `Universe.ProductOptimum.cut_bil`, `Universe.ProductOptimum.cut_cost_left`, `Universe.ProductOptimum.kappa_eq`, `Universe.ProductOptimum.cut_cost_right`, `Universe.ProductOptimum.cut_cost`, `Universe.ProductOptimum.cut_cost_iff`, `Universe.ProductOptimum.product_above`, `Universe.ProductOptimum.product_upper`, `Universe.ProductOptimum.product_maximum`;
- il caso polare: `Universe.ProductOptimum.spread_trace`, `Universe.ProductOptimum.polar_certificate`, `Universe.ProductOptimum.polar_upper`, `Universe.ProductOptimum.product_polar`, `Universe.ProductOptimum.polar_attained`, `Universe.ProductOptimum.polar_maximum`;
- gli esempi: `Universe.ProductOptimum.mixed_pair`, `Universe.ProductOptimum.twin_complete`, `Universe.ProductOptimum.twin_phase`, `Universe.ProductOptimum.kicked_pair`, `Universe.ProductOptimum.halved_gate_isometry`, `Universe.ProductOptimum.halved_pair`.

[TwoStageGain.lean](../Universe/TwoStageGain.lean) dimostra: `Universe.TwoStageGain.shifted_risk`, `Universe.TwoStageGain.second_risk`, `Universe.TwoStageGain.calibrated_risk`, `Universe.TwoStageGain.wrong_gain_floor`, `Universe.TwoStageGain.two_stage_risk`, `Universe.TwoStageGain.two_stage_bound`, `Universe.TwoStageGain.tail_risk`, `Universe.TwoStageGain.two_stage_tail`, `Universe.TwoStageGain.zero_gain_floor`, `Universe.TwoStageGain.fixed_gain_risk`, `Universe.TwoStageGain.wrong_gain_point`, `Universe.TwoStageGain.largest_floor`, `Universe.TwoStageGain.largest_point`.

Il verso diretto del criterio riusa `Universe.CompletePositivity.kraus_completely_positive` e `Universe.CompletePositivity.apply_dag`; l'esempio senza pesi riusa `Universe.AccessCeiling.no_three_quarters`; i tagli su un registro sono `Universe.ChannelOptimum.gate_cut`, `Universe.ChannelOptimum.gate_maximum` e `Universe.ChannelOptimum.halved_strict`; lo schema a due stadi riusa `Universe.UnknownGain.amplitude_unbiased` e `Universe.UnknownGain.amplitude_second`.

Python è indipendente da Lean nei calcoli. [choi_kraus.py](../universe/choi_kraus.py) fattorizza e ricompone; [i suoi test](../tests/test_choi_kraus.py) confrontano la fattorizzazione con la decisione di positività, che non costruisce i termini ma usa la stessa eliminazione: l'accettazione è confermata dalla ricomposizione, il rifiuto da un vettore razionale esplicito con forma quadratica negativa, su trecento matrici hermitiane casuali, e ricostruiscono dieci canali di un qubit e due di due registri dalla sola matrice di Choi. [product_optimum.py](../universe/product_optimum.py) calcola V² da tr(C W†) sulla matrice intera e scrive il certificato del taglio dal lato di C C†, non di C†C come Lean; [i test](../tests/test_product_optimum.py) provano i limiti su settantasei porte della coppia, settantacinque distinte; dodici sono costruite con una porta non prodotto e undici non sono prodotto, perché una coincide con una porta prodotto. [two_stage_gain.py](../universe/two_stage_gain.py) enumera le leggi dei due stadi; [i test](../tests/test_two_stage_gain.py) confrontano la formula con la doppia enumerazione per quattro guadagni, tre fasi, cinque regole e sei coppie (n, m).

Sono solo nei test, non in Lean:

- che il flip di fase correlato non è un prodotto di canali. Sulla coppia di parole di `twin_phase` il suo blocco coincide con quello del canale prodotto, (3/5)|00⟩⟨01|, e il limite 9/25 lì non distingue i due casi;
- che la lista letta dalla matrice di Choi ridà la mappa sui canali di due registri, e che la matrice di Choi di ρ ↦ ρ/2 + XρX è positiva senza conservare la traccia;
- il valore esatto del costo di destra del certificato, (2D + δF)/κ, nella scrittura dal lato di C C†;
- la matrice W = C + (det C / δ) adj(C)† per un blocco qualunque con D quadrato razionale, e la porta (W₁ ⊗ W₂)/c: in Lean c'è solo il caso `halved`;
- che la regola grossolana non è consistente: con la fase lontana dagli assi l'errore sul guadagno non scende con n.

Limiti:

- **Positività.** È sui vettori razionali di Gauss, come nelle note precedenti.
- **Linearità.** Il criterio di Choi chiede che la mappa sia lineare sulla lista degli indici. Le uguaglianze fra mappe sono sugli elementi con indici nella lista.
- **Due registri.** L'estremo superiore su tutte le porte è per due blocchi di un qubit, cioè per canali indipendenti e stati prodotto dei registri nei due rami. Per un blocco non prodotto c'è solo il caso polare.
- **Porte.** Sono isometriche ed esatte, sui razionali di Gauss. Una porta razionale sulla coppia può essere il prodotto di due porte locali non razionali.
- **Schema a due stadi.** Guadagno reale, copie fresche e indipendenti, direzioni X e Y fissate. Il rischio è esatto per ogni regola razionale; non è dimostrata nessuna regola consistente.
- **Ambito.** I risultati sono fuori dall'ambito dei teoremi rilasciati, dal certificato e dalle tabelle di sintesi.

## Che cosa è noto

Il teorema di Choi e la rappresentazione di Kraus sono materiale da manuale: Choi, _Completely positive linear maps on complex matrices_, 1975; Nielsen e Chuang, capitolo 8. La fattorizzazione LDL† di una matrice positiva è classica. Che il massimo di |tr(C U†)| sulle unitarie sia la norma di traccia, che la norma di traccia sia il minimo di ‖A‖ ‖B‖ sulle fattorizzazioni C = A B† con le norme di Hilbert–Schmidt, e che sia moltiplicativa sul prodotto tensore sono fatti standard di analisi matriciale; l'attribuzione precisa della forma con le fattorizzazioni è a memoria e non è stata verificata. Il teorema dei quattro quadrati è di Lagrange. Lo schema a due stadi è la divisione del campione, e la formula del rischio è la decomposizione in scostamento e varianza. Il contributo è la versione esatta sui razionali di Gauss: pesi al posto delle radici, tagli al posto delle norme, e la distinzione fra estremo superiore e massimo. Non rivendichiamo priorità.
