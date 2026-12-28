# Completa positività, rumore correlato su n registri, massimo su un registro

## Domanda

La nota sui [canali di Kraus](canali-kraus.md) lasciava aperti quattro punti: la completa positività come enunciato a sé, il rumore correlato oltre due registri, il massimo del recupero dopo un canale qualunque, il rischio esatto della direzione con più di una prova per asse. Che cosa si dimostra, in forma esatta, e che cosa resta fuori?

## Completa positività

Una mappa è positiva se manda operatori positivi in operatori positivi. È completamente positiva se resta positiva quando accanto al sistema c'è un ausiliario che non tocca. Sono due proprietà diverse, e la prima nota dimostrava solo la prima.

Gli indici del sistema composto sono coppie (sistema, ausiliario). L'ausiliario ha indici in una lista finita qualunque, senza ripetizioni. La mappa E ⊗ id agisce blocco per blocco:

    (E ⊗ id)(M) in ((r, a), (c, b)) = E(M con gli indici a, b fissati) in (r, c)

**Una lista di Kraus è completamente positiva.** Per una lista di coppie (w, K), E ⊗ id è la lista con gli stessi pesi e operatori K ⊗ 1. Quindi, con pesi non negativi, se M è positivo sul sistema composto lo è anche (E ⊗ id)(M). Vale per ogni dimensione del sistema e ogni ausiliario finito. Se la lista è anche completa, E ⊗ id manda stati del sistema composto in stati: per l'hermitianità serve E(M)† = E(M†), che vale per ogni M, e per la traccia basta la completezza sul sistema.

**La trasposta è positiva e non completamente positiva.** La trasposta conserva traccia, hermitianità e positività: ⟨v, Mᵀ v⟩ = ⟨v̄, M v̄⟩. Con un ausiliario di un qubit manda lo stato di Bell

    (|00⟩ + |11⟩)(⟨00| + ⟨11|) / 2

nello scambio diviso due, che sul vettore |01⟩ − |10⟩ vale −1. L'immagine di uno stato non è positiva.

**Quindi non è un canale.** Nessuna lista di Kraus a pesi non negativi è la trasposta su un qubit. La trasposta manda stati in stati, come chiede `Universe.KrausChannels.apply_state`, e non ha una forma di Kraus: mandare stati in stati non caratterizza i canali. L'ipotesi sui pesi serve anche qui. La lista ½(ρ + XρX + ZρZ − YρY) è completa, ha un peso negativo ed è la trasposta.

## Rumore correlato su n registri

La prima nota trattava due registri. Qui n è qualunque.

**Flip congiunto.** Con probabilità p tutti i registri sono scambiati insieme. È una lista di Kraus completa per ogni n, con operatori 1 e X ⊗ … ⊗ X. Dopo il canale n copie del ramo b si leggono solo sulle due parole costanti: b…b con probabilità 1 − p e la speculare con probabilità p. Ogni altra parola ha probabilità zero: i registri non sono mai in disaccordo. Con flip indipendenti la parola con un solo registro scambiato ha probabilità p (1 − p)ⁿ⁻¹.

**Il tetto non scende.** Per ogni guadagno compatibile con le due leggi, su ogni numero di registri,

    V² ≤ 4p(1 − p)

È il tetto di un registro solo. Gli altri registri non aggiungono informazione sul ramo.

**Il tetto è raggiunto, per una famiglia esatta.** Se p(1 − p) = s² con s razionale, il guadagno che vale s sulle due parole costanti e zero altrove è compatibile e vale esattamente 4p(1 − p). I punti sono p = a²/(a² + b²), s = ab/(a² + b²), per a, b interi. Fuori da questi punti il tetto è irrazionale come valore raggiunto e resta un maggiorante.

**Il tetto prodotto è falso per ogni n ≥ 2.** Con flip indipendenti il tetto è (4p(1 − p))ⁿ (`Universe.NoiseRecords.flipped_ceiling`). Per 0 < p < 1 e p ≠ 1/2 è 0 < 4p(1 − p) < 1, e una potenza da due in su sta strettamente sotto. Quindi, per ogni n ≥ 2 e ogni p della famiglia, un guadagno compatibile con il rumore correlato supera il tetto prodotto. A p = 1/5: 16/25 contro (16/25)ⁿ. L'indipendenza è un'ipotesi necessaria per ogni numero di registri, non solo per due. Agli estremi esclusi, p = 0, p = 1 e p = 1/2, i due tetti coincidono.

**Il recupero non cambia.** La porta X ⊗ … ⊗ X recupera 1 dopo il flip congiunto, per ogni n, come dopo i flip indipendenti.

**Il caso non unitale.** Nello smorzamento congiunto |1…1⟩ decade in |0…0⟩ con probabilità 1 − s². Gli operatori sono diag(1, …, 1, s) e |0…0⟩⟨1…1| con peso 1 − s². È una lista completa per ogni n.

|                               | Indipendenti   | Congiunto |
| ----------------------------- | -------------- | --------- |
| Un registro diverso, flip     | p (1 − p)ⁿ⁻¹   | 0         |
| Un registro decaduto, ramo 1  | (1 − s²) s²ⁿ⁻² | 0         |
| Tetto di lettura, flip        | (4p(1 − p))ⁿ   | 4p(1 − p) |
| Tetto di lettura, smorzamento | (1 − s²)ⁿ      | 1 − s²    |
| p = 1/5 oppure s = 3/5        | (16/25)ⁿ       | 16/25     |

Il tetto 1 − s² vale per ogni n ed è raggiunto da un guadagno compatibile quando 1 − s² = t² con t razionale, cioè sulle terne pitagoriche. Per 0 < s² < 1 sta sopra il tetto prodotto (1 − s²)ⁿ di `Universe.NoiseRecords.damped_ceiling`, per ogni n ≥ 2.

## Il massimo su un registro

Il registro ha stati u, v nei due rami. Dopo un canale il blocco fuori diagonale è C = E(|u⟩⟨v|), una matrice due per due. Il guadagno della porta U è tr(C U†). Sulla carta il massimo su tutte le porte unitarie è la norma di traccia di C, e per una matrice due per due il suo quadrato è

    F + 2√D        F = Σ |Cᵢⱼ|²        D = |det C|²

Non è razionale in generale. Il nucleo aveva già questo calcolo per la matrice incrociata di due rami, senza radici (`Universe.VisibilityOptimum.upper`, `Universe.RationalCut.cut`, `Universe.RationalCut.maximum_iff`). Il passo nuovo è il ponte: il guadagno tr(C U†) è l'accoppiamento di quella nota con la porta coniugata, e una porta è isometrica nel senso della nota sui canali se e solo se è unitaria nel senso di quella. Il risultato vale quindi per ogni blocco, cioè per ogni lista di Kraus su un registro e ogni coppia di stati. Non servono ipotesi sulla lista.

**Estremo superiore.** Un razionale q sta sotto il taglio, cioè

    q < F   oppure   (q − F)² < 4D

se e solo se una porta isometrica razionale ha V² > q. Il taglio F + 2√D è quindi l'estremo superiore esatto sulle porte razionali, non solo un maggiorante. Con un canale completo a pesi non negativi e registri normalizzati sta sotto 1.

**Massimo.** Una porta razionale è la migliore se e solo se D = δ² con δ razionale e F + 2δ è somma di due quadrati razionali. In quel caso il massimo è F + 2δ. Altrimenti ogni porta razionale è battuta da un'altra: l'estremo superiore non è un massimo. Le due condizioni sono indipendenti, e i tre casi si presentano tutti con canali veri.

| Canale               | F             | D           | Estremo superiore | Massimo |
| -------------------- | ------------- | ----------- | ----------------- | ------- |
| bit flip p           | (1 − p)² + p² | (p(1 − p))² | 1                 | sì      |
| phase flip p         | (1 − 2p)²     | 0           | (1 − 2p)²         | sì      |
| depolarizzante q     | (1 − q)²      | 0           | (1 − q)²          | sì      |
| smorzamento s        | s²            | 0           | s²                | sì      |
| ¼ ρ + ¼ SρS† + ½ XρX | 3/8           | 1/32        | 3/8 + √2/4        | no      |
| ½ SρS† + ½ HρH       | 1/2           | 1/64        | 3/4               | no      |

S è la porta di fase diag(1, i), H la porta di Hadamard, scritta con il peso 1/4 sulla matrice di elementi 1, 1, 1, −1. Per i quattro canali della casa il criterio ridà i valori della prima nota. Per il quinto D = 1/32 non è un quadrato: l'estremo superiore è irrazionale e q è superato esattamente quando q < 3/8 o (q − 3/8)² < 1/8. La porta X, ottima per i primi quattro, vale 5/8. Per il sesto D è un quadrato e l'estremo superiore 3/4 è razionale, ma 3/4 non è somma di due quadrati razionali: ogni razionale sotto 3/4 è superato e nessuna porta razionale vale 3/4. L'ostruzione è solo aritmetica.

## Il rischio della direzione con due prove per asse

Con due prove per asse la stima â ha componenti in {−1, 0, 1}. Su otto coppie di esiti ha modulo uno, su quattro ha modulo quadro 2, su quattro è zero. Lo stimatore della direzione vale â dove è unitaria, r â sulle diagonali e una convenzione d dove â = 0. La direzione vera chiede 2r² = 1.

Per ogni scala razionale r, ogni convenzione d, ogni coerenza a = x + i y e ogni fase z:

    E |direzione − z|² = R₀ + (2r² − 1) P − r S

    P = (1 + x²)(1 + y²) / 4
    S = Re(z) x (1 + y²) + Im(z) y (1 + x²)

P è la probabilità delle diagonali. R₀ è un razionale esplicito, che contiene la convenzione d attraverso la probabilità (1 − x²)(1 − y²)/4 della stima nulla. Sulla carta, a 2r² = 1, il rischio della direzione è

    R = R₀ − S / √2

Sta in ℚ(√2). Soddisfa 2 (R₀ − R)² = S², e per S ≠ 0 nessun razionale lo soddisfa. Con a = V z, |z| = 1 e V > 0 è S > 0: il rischio esatto è irrazionale in ogni punto razionale con guadagno positivo, per ogni convenzione in zero. A a = 3/5, z = 1, d = 1: R₀ = 27/25, P = 17/50, S = 3/5, cioè R = 27/25 − 3√2/10 sulla carta.

Con tre prove per asse i moduli quadri della stima sono 2/9, 10/9 e 2: la direzione chiede √2 e √5 insieme.

## Che cosa resta aperto

- **Il verso inverso della completa positività.** Dimostrato nella forma di Choi nella [nota successiva](choi-due-registri.md): una mappa lineare ha una lista di Kraus a pesi razionali non negativi se e solo se la sua matrice di Choi è hermitiana e positiva (`Universe.ChoiKraus.choi_iff`). L'eliminazione è in dimensione qualunque e raccoglie i termini (`Universe.ChoiKraus.factor_positive`). Le liste senza pesi esistono sempre, con il doppio degli operatori (`Universe.ChoiKraus.unweighted`). Il passo da «positiva accanto a ogni ausiliario» alla matrice di Choi hermitiana e positiva non è un teorema a sé.
- **Rumore correlato generale.** Sono trattati due canali, per ogni n: tutti i registri insieme. Le correlazioni parziali, per esempio a blocchi o con un parametro fra indipendente e congiunto, non sono trattate. Il tetto correlato è raggiunto da un guadagno compatibile, non da una porta: che un ambiente lo realizzi è mostrato solo nei casi delle note precedenti.
- **Massimo oltre un registro.** Per due canali indipendenti su due registri l'estremo superiore su tutte le porte, anche non prodotto, è il prodotto dei due tagli (`Universe.ProductOptimum.product_lower`, `Universe.ProductOptimum.product_upper`), nella [nota successiva](choi-due-registri.md); che il blocco di due canali indipendenti fra parole prodotto sia C₁ ⊗ C₂ è `Universe.ProductOptimum.independent_block`. Per un blocco non prodotto la norma di traccia non ha una forma chiusa con una sola radice: gli autovalori di C†C sono radici di un polinomio di grado 2ⁿ. Lì c'è solo il caso polare C = P G: il limite superiore (tr P)² (`Universe.ProductOptimum.polar_upper`), che è un massimo, raggiunto da G (`Universe.ProductOptimum.polar_maximum`, con l'ipotesi che G sia isometrica: in dimensione finita segue da G† isometrica, ma il nucleo non lo dimostra).
- **Rischio per n ≥ 3.** Il rischio è una combinazione razionale di 1/√m per i moduli quadri m della stima. Per n = 2 basta √2. Per n = 3 compaiono √2 e √5, e il numero di radici indipendenti cresce con n: il valore sta in un campo multiquadratico e non in un taglio a una radice. In Lean ci sono solo i moduli per n = 3. Che √5 sia irrazionale non è nel nucleo, che ha solo √2 (`Universe.VisibilityCut.irrational`).
- **Schema adattivo a due stadi.** Costruito in parte nella [nota successiva](choi-due-registri.md): il primo stadio stima il guadagno con una regola razionale, il secondo la fase, e il rischio è un razionale esatto (`Universe.TwoStageGain.two_stage_risk`). Le direzioni di misura non sono adattate: la direzione scelta dal primo stadio dovrebbe essere una quadratura razionale di modulo uno, e la stima normalizzata non lo è (`Universe.AdaptiveGain.direction_irrational`).

## Evidenza e limiti

[CompletePositivity.lean](../Universe/CompletePositivity.lean) dimostra:

- il sistema composto: `Universe.CompletePositivity.total_pairs`, `Universe.CompletePositivity.conj_lift`, `Universe.CompletePositivity.ampliate_lift`, `Universe.CompletePositivity.lifts_weights`, `Universe.CompletePositivity.form_congr`;
- la completa positività: `Universe.CompletePositivity.kraus_completely_positive`, `Universe.CompletePositivity.conj_dag`, `Universe.CompletePositivity.apply_dag`, `Universe.CompletePositivity.ampliate_hermitian`, `Universe.CompletePositivity.ampliate_trace`, `Universe.CompletePositivity.ampliate_state`;
- la trasposta: `Universe.CompletePositivity.transpose_trace`, `Universe.CompletePositivity.transpose_hermitian`, `Universe.CompletePositivity.transpose_form`, `Universe.CompletePositivity.transpose_positive`, `Universe.CompletePositivity.transpose_state`, `Universe.CompletePositivity.bell_state`, `Universe.CompletePositivity.transpose_bell`, `Universe.CompletePositivity.transpose_not_completely_positive`, `Universe.CompletePositivity.transpose_not_kraus`.

[CorrelatedRecords.lean](../Universe/CorrelatedRecords.lean) dimostra:

- le parole: `Universe.CorrelatedRecords.mem_reg`, `Universe.CorrelatedRecords.reg_nodup`, `Universe.CorrelatedRecords.total_point`, `Universe.CorrelatedRecords.total_ends`, `Universe.CorrelatedRecords.copies_outer`, `Universe.CorrelatedRecords.copies_diag`, `Universe.CorrelatedRecords.copies_flip`;
- il flip congiunto: `Universe.CorrelatedRecords.conj_select`, `Universe.CorrelatedRecords.joint_kraus`, `Universe.CorrelatedRecords.joint_kraus_complete`, `Universe.CorrelatedRecords.flip_copies`, `Universe.CorrelatedRecords.flip_agreement`, `Universe.CorrelatedRecords.flip_disagreement`, `Universe.CorrelatedRecords.flip_ceiling`, `Universe.CorrelatedRecords.flip_attained`, `Universe.CorrelatedRecords.product_below`, `Universe.CorrelatedRecords.flip_sharp`, `Universe.CorrelatedRecords.flip_sharp_point`, `Universe.CorrelatedRecords.flip_recovery`;
- lo smorzamento congiunto: `Universe.CorrelatedRecords.joint_damp_complete`, `Universe.CorrelatedRecords.act_point`, `Universe.CorrelatedRecords.damp_copies`, `Universe.CorrelatedRecords.damp_agreement`, `Universe.CorrelatedRecords.damp_disagreement`, `Universe.CorrelatedRecords.damp_ceiling`, `Universe.CorrelatedRecords.damp_attained`, `Universe.CorrelatedRecords.damp_sharp`, `Universe.CorrelatedRecords.damp_sharp_point`.

[ChannelOptimum.lean](../Universe/ChannelOptimum.lean) dimostra:

- il ponte: `Universe.ChannelOptimum.pair_gate`, `Universe.ChannelOptimum.value_gate`, `Universe.ChannelOptimum.gate_op`, `Universe.ChannelOptimum.gate_unitary`, `Universe.ChannelOptimum.op_isometry`;
- estremo superiore e massimo: `Universe.ChannelOptimum.gate_upper`, `Universe.ChannelOptimum.gate_cut`, `Universe.ChannelOptimum.gate_maximum_iff`, `Universe.ChannelOptimum.gate_maximum`, `Universe.ChannelOptimum.no_gate_maximum`, `Universe.ChannelOptimum.channel_cut`, `Universe.ChannelOptimum.channel_cut_below_one`;
- gli esempi: `Universe.ChannelOptimum.house_invariants`, `Universe.ChannelOptimum.house_maximum`, `Universe.ChannelOptimum.kicked_channel`, `Universe.ChannelOptimum.kicked_invariants`, `Universe.ChannelOptimum.kicked_cut`, `Universe.ChannelOptimum.kicked_no_maximum`, `Universe.ChannelOptimum.kicked_gates`, `Universe.ChannelOptimum.halved_channel`, `Universe.ChannelOptimum.halved_invariants`, `Universe.ChannelOptimum.halved_supremum`, `Universe.ChannelOptimum.halved_strict`.

[DirectionRisk.lean](../Universe/DirectionRisk.lean) dimostra: `Universe.DirectionRisk.amplitude_two_moduli`, `Universe.DirectionRisk.direction_risk_two`, `Universe.DirectionRisk.direction_two_irrational`, `Universe.DirectionRisk.signal_positive`, `Universe.DirectionRisk.direction_two_risk_irrational`, `Universe.DirectionRisk.direction_two_point`, `Universe.DirectionRisk.three_copies_moduli`.

Il massimo su un registro riusa `Universe.VisibilityOptimum.upper`, `Universe.VisibilityOptimum.maximum`, `Universe.RationalCut.cut` e `Universe.RationalCut.maximum_iff`; il sesto esempio riusa `Universe.AccessCeiling.no_three_quarters`. I tetti prodotto di confronto sono `Universe.NoiseRecords.flipped_ceiling` e `Universe.NoiseRecords.damped_ceiling`. L'irrazionalità riusa `Universe.VisibilityCut.irrational`.

Python è indipendente da Lean nei calcoli. [complete_positivity.py](../universe/complete_positivity.py) applica E ⊗ id blocco per blocco, senza gli operatori K ⊗ 1, e [i suoi test](../tests/test_complete_positivity.py) lo confrontano con la lista K ⊗ 1 su sette canali di un qubit e due di due registri, con ausiliari di dimensione uno, due e tre. [correlated_records.py](../universe/correlated_records.py) costruisce le liste su n registri; [i test](../tests/test_correlated_records.py) coprono n ≤ 3 e un punto per canale con n = 4. [channel_optimum.py](../universe/channel_optimum.py) calcola V² da tr(C U†); [i test](../tests/test_channel_optimum.py) provano il taglio su una trentina di canali, quattro coppie di stati e più di quaranta porte isometriche. [direction_risk.py](../universe/direction_risk.py) enumera le sedici coppie di esiti; [i test](../tests/test_direction_risk.py) confrontano la formula su ogni punto di una griglia.

Sono solo nei test, non in Lean:

- che la trasposta viola il criterio di Choi anche in dimensione tre: il criterio è ora `Universe.ChoiKraus.choi_iff`;
- che la lista a peso negativo ½(ρ + XρX + ZρZ − YρY) è la trasposta;
- che l'affinità delle due leggi, calcolata sulle tabelle, vale 4p(1 − p) e 1 − s² con rumore congiunto e (4p(1 − p))ⁿ, (1 − s²)ⁿ con rumore indipendente, nei punti della famiglia razionale;
- la probabilità totale di disaccordo con flip indipendenti, 1 − (1 − p)ⁿ − pⁿ: in Lean c'è una sola parola;
- che il guadagno che raggiunge il tetto correlato non è compatibile con le leggi indipendenti;
- le porte esplicite che superano una soglia sotto il taglio, costruite da [visibility_rational_cut.py](../universe/visibility_rational_cut.py): in Lean l'esistenza è dimostrata, la porta non è estratta;
- i moduli della stima con una prova per asse, e le scale razionali 7/10 e 5/7 che racchiudono il rischio della direzione.

Limiti:

- **Positività.** È sui vettori razionali di Gauss, come nella prima nota. La completa positività è enunciata per ausiliari con indici in una lista finita senza ripetizioni.
- **Trasposta.** Il controesempio è su un qubit con un ausiliario di un qubit. Che la trasposta non sia completamente positiva in ogni dimensione da due in su è noto e qui è solo nei test, in dimensione tre.
- **Famiglia razionale.** I tetti correlati sono dimostrati raggiunti solo dove p(1 − p) o 1 − s² è un quadrato razionale. Altrove il tetto resta un maggiorante dimostrato.
- **Un registro.** L'estremo superiore esatto è per un registro di un qubit. Le porte sono isometriche ed esatte, sui razionali di Gauss.
- **Unitalità su n registri.** Non è riscritta per n qualunque: resta quella su due registri della prima nota.
- **Rischio.** Il valore R₀ − S/√2 è sulla carta. In Lean ci sono il rischio razionale per ogni scala e l'assenza di soluzioni razionali.
- **Ambito.** I risultati sono fuori dall'ambito dei teoremi rilasciati, dal certificato e dalle tabelle di sintesi.

## Che cosa è noto

La completa positività, il teorema di Choi e la trasposta come esempio di mappa positiva non completamente positiva sono materiale da manuale: Choi, _Completely positive linear maps on complex matrices_, 1975; Nielsen e Chuang, capitolo 8. La trasposta parziale è il criterio di Peres per l'entanglement. Che il rumore correlato tolga valore alla ridondanza è l'osservazione di base sui codici a ripetizione. Il massimo di |tr(C U†)| sulle unitarie è la norma di traccia, per la decomposizione polare; la formula F + 2√D è il caso due per due. Che i punti razionali siano densi sulla sfera è classico. Il contributo è la versione esatta sui razionali di Gauss, con estremo superiore e massimo tenuti distinti, e il collegamento formale con le note precedenti. Non rivendichiamo priorità.
