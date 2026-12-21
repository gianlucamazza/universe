# Quali registri bisogna controllare per identificare la fase?

## Modello

Il sistema bilanciato è proporzionale a ∣0⟩u + z∣1⟩v. I rami ambientali u e v sono normalizzati e hanno ampiezze razionali non negative nella base del puntatore. Il parametro z è una fase ignota in ℚ(i). Un intervento fisso inverte alcuni bit del ramo 1, con una CNOT dal sistema per bit. La maschera d può usare solo siti accessibili A.

Un frammento F è **perfetto** se la lettura dei suoi bit identifica il ramo senza errore. È la nozione operativa di oggettività considerata qui. L'esistenza di osservatori indipendenti richiede ulteriori condizioni.

Il segnale sul sistema è S(z) = g(d) z con g(d) = ∑ₓ u(x) v(x XOR d). Per rami normalizzati si ottiene dalle medie esatte X e Y del sistema, poiché l'elemento (1,0) della matrice ridotta vale g(d) z / 2. Il guadagno è noto. Il modello non fissa una precisione statistica.

## Teorema

Per ogni numero finito di siti sono equivalenti le seguenti condizioni.

1. A interseca ogni frammento perfetto.
2. Esiste una maschera ammessa con g(d) > 0.
3. Esiste una maschera ammessa per cui S identifica z.

**Costruzione.** Se il complemento di A distingue i rami, nessuna maschera ammessa può far coincidere due parole dei supporti. Viceversa, se A interseca ogni frammento perfetto, quel complemento non distingue i rami. Esistono parole x e y dei due supporti coincidenti fuori da A. La maschera x XOR y è ammessa e produce almeno il termine positivo u(x)v(y). Gli altri termini sono non negativi. La moltiplicazione per un guadagno positivo è iniettiva. A guadagno zero anche le fasi 1 e −1 coincidono nella lettura.

In [Lean](../Universe/FragmentCriterion.lean), `decoder_iff` collega proiezioni e lettori, `gain_test` caratterizza la somma, `recovery_iff` e `identification_iff` provano il criterio. Le liste sparse omettono gli zeri. Eventuali ripetizioni sommano le ampiezze della stessa parola. L'algebra non richiede la normalizzazione e l'iniettività vale su tutto ℚ(i). L'interpretazione fisica usa rami normalizzati e la firma definita sopra.

## Costo e controesempio

Come corollario, il costo minimo è sia la dimensione minima di un insieme che interseca tutti i frammenti perfetti, sia la minima distanza di Hamming tra i due supporti. Il massimo numero R di frammenti perfetti disgiunti dà un limite inferiore. L'uguaglianza può fallire.

Fissiamo u = ∣000⟩. Con v = ∣001⟩ basta un sito. Con v = (∣011⟩ + 2∣101⟩ + 2∣110⟩)/3 ogni coppia è perfetta e nessun singolo sito lo è. In entrambi i casi R = 1. Nel secondo occorrono due siti e, persino con tre, il massimo guadagno con soli flip è 2/3. Con soli flip, identificare la fase è quindi possibile anche se il recupero integrale è fuori portata. Con porte arbitrarie sui tre siti il recupero è invece integrale: la riflessione di Householder che scambia v e ∣000⟩ ha entrate razionali, e controllata dal sistema porta la visibilità a 1.

[Python](../universe/fragment_criterion.py) trova una maschera tramite un indice delle proiezioni nascoste. [I test](../tests/test_fragment_criterion.py) confrontano separatamente proiezioni, sovrapposizioni per tutte le maschere e testimone prodotto. I 49.319 casi comprendono tutte le coppie ordinate di supporti non vuoti fino a due siti e tutte le coppie disgiunte a tre siti, per ogni accesso. I vettori indicatori servono a verificare la positività. Il caso a tre ampiezze è normalizzato.

## Confini e ricerca successiva

[Zurek, eq. 8](https://arxiv.org/abs/quant-ph/9805065) conta le operazioni locali di Pauli per convertire uno stato ambientale nell'altro. Qui il traguardo è la prima sovrapposizione non nulla usando solo X controllate. [Taylor e McCulloch, appendice C](https://arxiv.org/abs/2308.04494) discutono ridondanza e complessità di distinguere o far interferire i rami. Qui il costo conta i siti accessibili. Il criterio combina una proprietà dei supporti e la positività dei prodotti. Non rivendichiamo priorità scientifica.

Con segni o fasi relative la prova di sufficienza si arresta alla somma dei termini, che possono cancellarsi. Una domanda successiva è come caratterizzare il minimo accesso per una soglia di visibilità fissata e per un repertorio di porte più ampio. I nuovi teoremi restano sperimentali e fuori dal certificato 2.0.
