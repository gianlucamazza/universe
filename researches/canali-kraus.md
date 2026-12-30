# Canali di Kraus, rumore correlato e guadagno ignoto adattivo

## Domanda

Le note sui [canali espliciti](canali-rumore.md) e sul [rumore su più registri](rumore-registri.md) trattano quattro canali, uno per uno, e flip indipendenti. La nota sul [guadagno ignoto](guadagno-ignoto.md) usa direzioni fissate in anticipo. Restavano aperti: i canali generali in forma di Kraus, il massimo del recupero su tutte le porte, il rumore correlato, le strategie adattive con moduli diversi, il rischio della fase. Che cosa si dimostra, in forma esatta, e che cosa no?

## Modello

Gli indici di riga e colonna stanno in una lista senza ripetizioni: due valori per un qubit, le parole di lunghezza n per n registri. La dimensione è finita e qualunque. Un canale è una lista di coppie (w, K), con w razionale e K una matrice di razionali di Gauss:

    ρ ↦ Σ w K ρ K†

L'operatore di Kraus usuale è √w K. Il peso evita la radice, come nello smorzamento della nota precedente. Le ipotesi sono due e sono sempre esplicite:

    completezza    Σ w K†K = 1
    pesi           w ≥ 0

## Stati

**Traccia.** Per ogni operatore M, tr E(M) = tr((Σ w K†K) M), senza ipotesi. Quindi la mappa conserva la traccia di ogni operatore se e solo se è completa. Il verso inverso si legge sulle unità di matrice.

**Positività.** Per ogni vettore v a componenti razionali di Gauss,

    ⟨v, K M K† v⟩ = ⟨K†v, M K†v⟩

Con pesi non negativi una forma non negativa resta non negativa. L'ipotesi sui pesi serve: la lista (2, 1), (−1, X) è completa e conserva la traccia, ma manda |0⟩⟨0| in 2|0⟩⟨0| − |1⟩⟨1|.

**Stati in stati.** Un operatore hermitiano, positivo sui vettori razionali e di traccia uno va in un operatore con le stesse tre proprietà.

**Unitale o no.** L'immagine dell'identità è Σ w K K†. Bit flip, phase flip e depolarizzante sono unitali. Lo smorzamento non lo è, per s² ≠ 1.

## Miscele di leggi classiche

Una legge classica T(y | x) è un canale: gli operatori sono |y⟩⟨x| con peso T(y | x). È completo se ogni colonna di T somma a uno. La sua azione è

    ρ ↦ diag( Σₓ T(y | x) ρₓₓ )

Agisce sulla sola diagonale e cancella il resto. Dopo una miscela di leggi classiche nessuna porta, isometrica o no, recupera coerenza da un blocco senza diagonale.

**Stessa lettura, recupero diverso.** Il bit flip e la miscela con T = (1 − p, p; p, 1 − p) hanno la stessa legge di lettura su ogni operatore. Dopo il bit flip la porta X recupera 1. Dopo la miscela ogni porta recupera 0. La legge di lettura non distingue un canale fisico da una miscela di leggi classiche; il blocco fuori diagonale sì.

**Un canale fisico legge la coerenza.** La rotazione razionale di elementi 3/5, 4/5, 4/5, −3/5 è un canale con un solo operatore. Gli stati |+⟩⟨+| e 1/2 hanno la stessa legge di lettura. Dopo la rotazione si leggono 49/50 e 1/2. Nessuna miscela di leggi classiche lo fa.

## Due tetti, non uno

Il registro ha stati u, v nei due rami. Il blocco fuori diagonale è |u⟩⟨v|. Ci sono due domande diverse.

**Registro letto, non accessibile.** Dopo ogni canale a pesi non negativi, la diagonale dell'immagine del blocco è un guadagno compatibile con le due leggi di lettura:

    |E(|u⟩⟨v|)ₓₓ|² ≤ P(x) Q(x)

È l'ipotesi dei tetti di lettura delle due note precedenti. Lì era un'ipotesi su un guadagno arbitrario. Qui è un teorema sul canale. Per bit flip e smorzamento sulla copia dà

    |tr E(C)|² ≤ 4p(1 − p)        |tr E(C)|² ≤ 1 − s²

Sono maggioranti: la traccia è zero. La somma dei contributi è tr E(|u⟩⟨v|) = ⟨v, u⟩, per la conservazione della traccia. Ne segue un limite che vale per ogni canale completo: se un decodificatore sbaglia con probabilità e ≤ 1/2 sulle leggi lette dopo il canale, allora

    |⟨v, u⟩|² ≤ 4e(1 − e)

Nessun canale e nessuna lettura distinguono i rami meglio di quanto permetta il loro prodotto scalare.

**Registro accessibile, una porta dopo il canale.** Il guadagno di una porta U è tr(E(C) U†). È la somma dei contributi degli operatori di Kraus:

    tr(E(|u⟩⟨v|) U†) = Σₖ wₖ ⟨U Kₖ v, Kₖ u⟩

Se U è isometrica, ogni contributo è compatibile con le leggi dell'indice di Kraus nei due rami, Pₖ = wₖ ‖Kₖ u‖² e Qₖ = wₖ ‖Kₖ v‖²:

    |contributoₖ|² ≤ Pₖ Qₖ

Per la completezza le due leggi sommano a ‖u‖² e ‖v‖². Quindi, per ogni canale completo a pesi non negativi e ogni porta isometrica,

    V² ≤ ‖u‖² ‖v‖²

Per registri normalizzati V² ≤ 1: era un limite dichiarato non dimostrato nella nota precedente. L'indice di Kraus è l'ambiente del rumore. Se un decodificatore che lo legge sbaglia con probabilità e ≤ 1/2, ogni porta sul registro ha V² ≤ 4e(1 − e). L'ambiente non accessibile limita il recupero per quanto sa del ramo.

**I due tetti non si ordinano.** Dopo un bit flip con p = 1/5 il tetto di lettura è 16/25 e la porta X recupera 1. Dopo uno smorzamento con s = 3/5 il tetto di lettura è 16/25 e nessuna porta supera 9/25. Il tetto di lettura limita la coerenza che resta senza toccare il registro. Non limita le porte.

## Il massimo su tutte le porte

Sulla copia, per ogni porta isometrica:

| Canale           | Massimo di V² | Raggiunto da |
| ---------------- | ------------- | ------------ |
| bit flip p       | 1             | X            |
| phase flip p     | (1 − 2p)²     | X            |
| depolarizzante q | (1 − q)²      | X            |
| smorzamento s    | s²            | X            |

Su n copie con rumore indipendente, per ogni porta isometrica su n registri, anche non prodotto:

    V² ≤ (1 − 2p)²ⁿ        V² ≤ (1 − q)²ⁿ        V² ≤ s²ⁿ

La porta X ⊗ … ⊗ X è isometrica e raggiunge i tre valori. Per phase flip, depolarizzante e smorzamento la prova è breve: il canale moltiplica il blocco della copia per un numero, e senza rumore il blocco |0…0⟩⟨1…1| ha guadagno al più 1 per Cauchy–Schwarz. Per il bit flip il blocco cambia forma e serve il teorema generale.

**Il tetto dell'indice dipende dalla rappresentazione.** Lo stesso canale ha più liste di Kraus. Il phase flip, per p ≤ 1/2, si scrive in due modi:

    (1 − p) ρ + p ZρZ
    (1 − 2p) ρ + 2p (P₀ρP₀ + P₁ρP₁)

Sulla copia la prima lista dà all'indice la stessa legge (1 − p, p) nei due rami: non distingue nulla e il tetto è 1. La seconda dà (1 − 2p, 2p, 0) e (1 − 2p, 0, 2p): le leggi si sovrappongono solo sul primo operatore e il tetto è (1 − 2p)², quello vero. Il tetto dell'errore, 4e(1 − e) = 1 − 4p², è più largo per 0 < p < 1/2 e coincide agli estremi: come per lo smorzamento, l'errore non basta e serve l'affinità.

## Rumore correlato su due registri

**Flip congiunto.** Con probabilità p i registri sono scambiati tutti insieme: ρ ↦ (1 − p) ρ + p (X⊗X) ρ (X⊗X). È un canale di Kraus completo e unitale. Per ogni operatore la legge di lettura è

    P′(w) = (1 − p) P(w) + p P(w̄)

con w̄ la parola speculare. È il mescolamento simmetrico della legge congiunta. I flip indipendenti non lo sono (`Universe.NoiseChannels.independent_not_mixing`): il mescolamento del [teorema sui decodificatori](robustezza-decodificatori.md), applicato alla legge congiunta, descrive il rumore correlato, non quello indipendente.

**Che cosa cambia.**

|                            | Flip indipendenti | Flip congiunto |
| -------------------------- | ----------------- | -------------- |
| Registri in disaccordo     | 2p(1 − p)         | 0              |
| Tetto di lettura, 2 copie  | (4p(1 − p))²      | 4p(1 − p)      |
| p = 1/5                    | 256/625           | 16/25          |
| Guadagno della porta X ⊗ X | 1                 | 1              |

Il flip congiunto lascia la parità dei due registri, per ogni p. Il secondo registro non aggiunge informazione sul ramo: il tetto resta quello di un registro. A p = 1/5 un guadagno compatibile raggiunge 16/25, sopra 256/625. Il tetto prodotto della nota precedente è quindi falso con rumore correlato: l'indipendenza è un'ipotesi necessaria. Il recupero non cambia: la porta X ⊗ X commuta con entrambi i rumori.

**Il caso non unitale.** Nello smorzamento congiunto i due registri decadono insieme, |11⟩ → |00⟩ con probabilità 1 − s². Gli operatori sono diag(1, 1, 1, s) e |00⟩⟨11| con peso 1 − s². Il canale è completo e non è unitale per s² ≠ 1.

|                           | Smorzamenti indipendenti | Smorzamento congiunto |
| ------------------------- | ------------------------ | --------------------- |
| Disaccordo, ramo 1        | 2s²(1 − s²)              | 0                     |
| Tetto di lettura, 2 copie | (1 − s²)²                | 1 − s²                |
| s = 3/5                   | 256/625                  | 16/25                 |

Anche qui la parità resta e il tetto non scende con il secondo registro.

## Guadagno ignoto: strategie adattive

Una strategia adattiva sceglie la direzione di ogni prova dagli esiti precedenti. Una strategia a due stadi, con m prove fisse e poi una direzione scelta dai loro esiti, è un caso particolare. W è il doppio dell'errore a priori uguali.

**Limite necessario a moduli diversi.** Per ogni strategia adattiva, ogni regola di decisione e due coerenze qualunque con |a|², |a′|² ≤ T < 1:

    2 (1 − T) (1 − W)² ≤ n |a − a′|²

Nella nota precedente valeva solo per direzioni fissate. La prova riusa il prodotto di errore e successo del [limite adattivo](campioni-finiti.md): a ogni prova la perdita k soddisfa (x − y)² ≤ 2k(1 − T), con x, y le due medie. Il fattore 1 − T non si toglie: con T = 1 la costante 4 è falsa (`Universe.UnknownGain.modulus_counterexample`), e vicino a uno stato puro, fra a = 1 e a′ = 9/10, il rapporto fra (1 − W)² e n |a − a′|² cresce con n fino a n = 6.

**Guadagno nullo.** Con g = 0 la coerenza è zero per ogni fase. Ogni strategia adattiva ha W = 1, cioè errore 1/2, per ogni n. Distinguere una coerenza a da zero costa 2 (1 − T) (1 − W)² ≤ n |a|².

**Serve un limite inferiore al guadagno.** Se n |g|² ≤ 1/4, ogni strategia fra due fasi ha W ≥ 1/2, errore almeno 1/4. Per ogni n esiste quindi un guadagno reale positivo, 1/(2(n + 1)), contro cui n prove non bastano. Nessun numero di copie identifica la fase per tutti i guadagni non nulli.

**Limite sufficiente senza guadagno.** Il guadagno è reale positivo e ignoto, r. Le due ipotesi sono r z e r′ w, con guadagni anche diversi. Si fanno n prove di X e n di Y e si sceglie z se

    Re( conj(z − w) â ) ≥ 0

La regola non usa r né r′. Se la verità è r z,

    P(errore) ≤ 4 (2 − r²) / (n r² |z − w|²)

e lo stesso vale per l'altra ipotesi con r′. Servono z ≠ w, n > 0 e il guadagno dell'ipotesi vera diverso da zero. Se r e r′ sono entrambi almeno r₀ > 0, l'errore è al più 8 / (n r₀² |z − w|²) sotto ciascuna ipotesi: bastano n ≥ 8 / (ε r₀² |z − w|²) prove per asse. Per uno stesso guadagno di modulo V > 0 sotto le due ipotesi, il limite necessario chiede N ≥ 4 (1 − 2ε)² / (V² |z − w|²) preparazioni in tutto, con N = 2n in questo disegno: la dipendenza da V² |z − w|² è la stessa. Per guadagni diversi questa formula non segue. Per r = 0 il limite è vuoto, come deve. Per un guadagno di segno ignoto la regola sbaglia: con g = −3/5 e quattro prove per asse sceglie la fase opposta più di una volta su due.

## Il rischio della fase

Con una prova per asse la stima â vale ±1 ± i: |â|² = 2 per ogni esito. La direzione â/|â| non è un razionale di Gauss per nessun esito. Per una scala razionale r qualunque il rischio di r â è razionale:

    E |r â − z|² = 2r² − 2r Re(conj(z) a) + |z|²

La direzione chiede 2r² = 1, che nessun razionale soddisfa. Con a = V z e |z| = 1 il rischio della direzione è, sulla carta, R = 2 − √2 V. Soddisfa (2 − R)² = 2V², e per V ≠ 0 razionale nessun razionale lo soddisfa. Il rischio esatto della fase è irrazionale in ogni punto razionale con guadagno non nullo, già con una prova per asse. A a = 3/5 e z = 1: E |r â − 1|² = 2r² − (6/5) r + 1.

Resta, in forma quadrata, il maggiorante deterministico della nota precedente (`Universe.UnknownGain.direction_error`).

## Ipotesi della consegna che non reggono

- **Un solo tetto per ogni porta, che si specializza ai due tetti di lettura.** Falso. I tetti 4p(1 − p) e 1 − s² sono tetti di lettura per un registro non accessibile. Non limitano le porte: la porta X supera il primo. Sono dimostrati i due tetti distinti, entrambi come compatibilità, e il fatto che non si ordinano.
- **Il tetto dell'errore dell'ambiente è stretto.** Falso in generale: per il phase flip con 0 < p < 1/2 dà 1 − 4p² contro (1 − 2p)². Nella rappresentazione `phaseSplit` l'affinità è 1 − 2p, razionale per ogni p razionale, e il suo quadrato è il massimo.
- **Uno schema adattivo a due stadi per identificare senza guadagno.** La direzione scelta dal primo stadio non è razionale. È dimostrato di più sul lato necessario, per ogni strategia adattiva, e una regola a disegno fisso sul lato sufficiente. Nessuno schema a due stadi è costruito.

## Evidenza e limiti

[KrausChannels.lean](../Universe/KrausChannels.lean) dimostra:

- l'algebra: `Universe.KrausChannels.act_mul`, `Universe.KrausChannels.dot_adjoint`, `Universe.KrausChannels.form_conj`, `Universe.KrausChannels.conj_outer`, `Universe.KrausChannels.trace_conj`, `Universe.KrausChannels.total_one`, `Universe.KrausChannels.compatible_total`;
- gli stati: `Universe.KrausChannels.trace_apply`, `Universe.KrausChannels.trace_preserving`, `Universe.KrausChannels.trace_unit`, `Universe.KrausChannels.trace_preserving_iff`, `Universe.KrausChannels.apply_hermitian`, `Universe.KrausChannels.apply_positive`, `Universe.KrausChannels.apply_state`, `Universe.KrausChannels.apply_one`;
- la lettura: `Universe.KrausChannels.reading_compatible`, `Universe.KrausChannels.reading_nonneg`, `Universe.KrausChannels.reading_total`, `Universe.KrausChannels.overlap_ceiling`;
- le porte: `Universe.KrausChannels.gain_outer`, `Universe.KrausChannels.gain_pieces`, `Universe.KrausChannels.cauchy`, `Universe.KrausChannels.piece_compatible`, `Universe.KrausChannels.weight_total`, `Universe.KrausChannels.isometry_of_complete`, `Universe.KrausChannels.gain_ceiling`, `Universe.KrausChannels.environment_ceiling`;
- i canali della casa: `Universe.KrausChannels.flip_kraus`, `Universe.KrausChannels.phase_kraus`, `Universe.KrausChannels.phase_split`, `Universe.KrausChannels.depol_kraus`, `Universe.KrausChannels.damp_kraus`, `Universe.KrausChannels.kraus_complete`, `Universe.KrausChannels.kraus_weights`, `Universe.KrausChannels.kraus_unital`;
- il massimo sulle porte: `Universe.KrausChannels.pauli_x_isometry`, `Universe.KrausChannels.copy_gain_bound`, `Universe.KrausChannels.copy_best_gain`, `Universe.KrausChannels.flip_best_gain`, `Universe.KrausChannels.copy_gain_attained`, `Universe.KrausChannels.records_gain_bound`, `Universe.KrausChannels.records_best_gain`, `Universe.KrausChannels.flip_gate_isometry`;
- i tetti di lettura: `Universe.KrausChannels.flip_reading_compatible`, `Universe.KrausChannels.damp_reading_compatible`, `Universe.KrausChannels.reading_ceilings`, `Universe.KrausChannels.reading_ceiling_not_gate`;
- le miscele classiche: `Universe.KrausChannels.classical_complete`, `Universe.KrausChannels.classical_entry`, `Universe.KrausChannels.classical_gain`, `Universe.KrausChannels.classical_same_reading`, `Universe.KrausChannels.rotation_reads_coherence`, `Universe.KrausChannels.phase_representations`;
- il rumore correlato: `Universe.KrausChannels.joint_kraus_complete`, `Universe.KrausChannels.joint_kraus_unital`, `Universe.KrausChannels.joint_kraus`, `Universe.KrausChannels.correlated_reading`, `Universe.KrausChannels.correlated_copies`, `Universe.KrausChannels.correlated_parity`, `Universe.KrausChannels.correlated_ceiling`, `Universe.KrausChannels.correlated_sharp`, `Universe.KrausChannels.correlated_recovery`;
- lo smorzamento congiunto: `Universe.KrausChannels.joint_damp_complete`, `Universe.KrausChannels.joint_damp_not_unital`, `Universe.KrausChannels.joint_damp_copies`, `Universe.KrausChannels.joint_damp_parity`, `Universe.KrausChannels.joint_damp_ceiling`, `Universe.KrausChannels.joint_damp_point`.

[AdaptiveGain.lean](../Universe/AdaptiveGain.lean) dimostra:

- il limite necessario: `Universe.AdaptiveGain.test_succ`, `Universe.AdaptiveGain.test_nonneg`, `Universe.AdaptiveGain.unequal_shape`, `Universe.AdaptiveGain.test_product`, `Universe.AdaptiveGain.adaptive_amplitude_samples`, `Universe.AdaptiveGain.two_stage_samples`;
- il guadagno nullo: `Universe.AdaptiveGain.zero_gain_blind`, `Universe.AdaptiveGain.zero_gain_test`, `Universe.AdaptiveGain.gain_floor`, `Universe.AdaptiveGain.no_uniform_samples`;
- il limite sufficiente: `Universe.AdaptiveGain.gain_free_rule`, `Universe.AdaptiveGain.gain_free_rule_other`, `Universe.AdaptiveGain.gain_free_samples`;
- la fase: `Universe.AdaptiveGain.direction_irrational`, `Universe.AdaptiveGain.scaled_direction_risk`, `Universe.AdaptiveGain.no_rational_normalizer`, `Universe.AdaptiveGain.direction_risk_irrational`, `Universe.AdaptiveGain.direction_point`.

I tetti riusano `Universe.DecoderRobustness.error_ceiling`, `Universe.NoiseChannels.bit_flip_ceiling` e `Universe.NoiseRecords.damp_ceiling`. I limiti sui campioni riusano `Universe.AdaptivePhase.combine`, `Universe.AdaptivePhase.adaptive_samples` e `Universe.UnknownGain.amplitude_tail`. L'irrazionalità riusa `Universe.VisibilityCut.irrational`.

[Python](../universe/kraus_channels.py) applica le liste di Kraus alla matrice intera e rifiuta ciò che non è un canale: matrici non quadrate, componenti non esatte, pesi negativi, liste che non conservano la traccia. [I test](../tests/test_kraus_channels.py) provano i teoremi su una quarantina di canali, dieci porte isometriche su un qubit e nove su due, fra cui CNOT, SWAP e loro composizioni; confrontano le liste con le forme chiuse delle due note precedenti; contengono i controesempi: pesi negativi, porta non isometrica, lista incompleta. [La parte adattiva](../universe/adaptive_gain.py) enumera le leggi; [i suoi test](../tests/test_adaptive_gain.py) provano i limiti su sei strategie, due delle quali a due stadi, sette coerenze e n ≤ 3. Sono solo nei test, non in Lean: i controesempi dei pesi negativi e della porta non isometrica, la regola con guadagno negativo, la crescita del rapporto vicino a uno stato puro.

Limiti:

- **Pesi al posto delle radici.** Sono coperti i canali che hanno una lista di Kraus con matrici su ℚ(i) e pesi razionali. Un canale i cui operatori chiedono radici non riducibili a un peso comune non è rappresentabile.
- **Positività.** È sui vettori razionali di Gauss, non sui reali. La completa positività, cioè la positività con un sistema ausiliario, è enunciata a parte nella [nota successiva](canali-completi.md), con la trasposta come mappa positiva che non la ha.
- **Massimo sulle porte in generale.** Per un canale e un registro qualunque il massimo è una norma di traccia. Qui c'è il tetto 1 e la struttura di compatibilità. Il valore esatto è dimostrato per i quattro canali, sulle copie, con rumore indipendente; per un canale qualunque su un solo registro l'estremo superiore è un taglio, nella [nota successiva](canali-completi.md). Per il bit flip su n registri il tetto generale 1 vale; non è riscritto per `Universe.NoiseRecords.sites`.
- **Rappresentazione migliore.** Il tetto dell'indice è stretto solo per una lista adatta. Che esista sempre, e il minimo sulle liste, non sono dimostrati. Per il depolarizzante la lista di Pauli dà 1; la lista stretta non è scritta.
- **Affinità.** In Lean c'è la compatibilità termine per termine e il tetto dell'errore 4e(1 − e). L'affinità (Σ √(P Q))² compare solo dove è razionale, come valore.
- **Dilatazione.** L'ambiente è l'indice di Kraus letto. La dilatazione unitaria generale chiede radici e non è formalizzata. Che il tetto dell'ambiente sia raggiunto è mostrato solo nei due casi razionali delle note precedenti.
- **Rumore correlato.** Due esempi su due registri: flip congiunto e smorzamento congiunto. `Universe.KrausChannels.correlated_reading` vale per ogni numero di registri; il resto è esteso a n registri nella [nota successiva](canali-completi.md). Correlazioni parziali e canali correlati generali non sono trattati. Il tetto correlato è mostrato raggiunto solo a p = 1/5 e solo da un guadagno compatibile, non da una porta.
- **Porte.** Isometriche ed esatte. Sui razionali di Gauss le isometrie sono poche: i test usano rotazioni pitagoriche, fasi razionali e permutazioni.
- **Limite necessario.** La costante 2 (1 − T) non è mostrata ottimale. Vale per strategie deterministiche su copie fresche, come il limite adattivo di partenza.
- **Limite sufficiente.** È una decisione fra due fasi note, non una stima. Usa Markov: l'errore scende come 1/n, non in modo esponenziale. Chiede guadagno reale positivo, cioè un riferimento per l'argomento. Il disegno è fisso: nessun vantaggio dell'adattività è dimostrato, né escluso.
- **Fase.** L'ostruzione è dimostrata per una prova per asse. Per n ≥ 2 alcuni esiti hanno direzione razionale e alcuni hanno stima zero; il rischio esatto è calcolato per n = 2 nella [nota successiva](canali-completi.md), non oltre. L'uguaglianza R = 2 − √2 V è sulla carta: in Lean ci sono il rischio razionale per ogni scala e l'assenza di soluzioni razionali.
- **Ambito.** I risultati sono fuori dal certificato e dalle tabelle di sintesi finché non sono rivisti.

## Che cosa è noto

La forma di Kraus, la condizione di completezza, la differenza fra canali unitali e non unitali, i canali che rompono l'entanglement come misura e ripreparazione sono materiale da manuale: Nielsen e Chuang, _Quantum Computation and Quantum Information_, capitolo 8. Il limite sul recupero attraverso ciò che l'ambiente sa è la relazione standard fra informazione e disturbo, qui in una forma elementare con Cauchy–Schwarz. Che il rumore correlato tolga valore alla ridondanza è l'osservazione di base sui codici a ripetizione. I limiti sui campioni sono Hellinger e Markov. L'irrazionalità di √2 è classica. Il contributo è la versione esatta sui razionali di Gauss, in dimensione finita qualunque, e il collegamento formale con i tetti delle note precedenti. Non rivendichiamo priorità.

## Recupero con accesso congiunto alle uscite

Per #92 il [calcolo del recupero](../universe/channel_recovery.py) accetta
operatori di Kraus quadrati su ℚ(i) con pesi razionali non negativi e verifica
Σ wⱼ Kⱼ†Kⱼ = I. Le correlazioni tra registri sono ammesse. Fissiamo due
vettori unitari u, v e rendiamo accessibili tutte le uscite del canale,
escludendo l'ambiente che porta l'indice j. La porta U agisce su quelle
uscite. Poniamo C = Σ wⱼ Kⱼ u v† Kⱼ†.

Per ogni U unitaria razionale, tr(C U†) = Σ Cᵢⱼ conj(Uᵢⱼ).
La coniugazione entrata per entrata è una biiezione delle unitarie razionali
in sé. Quindi il problema del massimo di |tr(C U†)|² è esattamente il
problema bilineare del [classificatore](../universe/attainment.py) applicato
a C. Da un testimone W si ricava U = conj(W). Il codice verifica il
certificato, l'isometria e il guadagno complesso nella convenzione del canale.

In Lean, `Universe.ProductOptimum.polar_maximum` copre anche blocchi
correlati se si esibiscono C = PG, P hermitiana positiva e le isometrie
di G e G†. Il classificatore usa la convenzione bilineare e può produrre
anche un certificato di mancato raggiungimento.

Nei [test](../tests/test_channel_recovery.py) il flip comune con probabilità
1/5 su due registri permette visibilità quadrata 1, mentre lo smorzamento
comune con parametro 3/5 dà 9/25 sui medesimi rami. Il valore ottimo riguarda
il recupero congiunto. Un vincolo di località o l'accesso a una purificazione
cambierebbero il problema. Un esito indeciso a precisione limitata lascia
aperta l'esistenza della porta, anche se il valore è raggiungibile. Questa
riduzione non costituisce una verifica Lean dell'intera procedura e non
identifica la fase quando il guadagno è sconosciuto.
