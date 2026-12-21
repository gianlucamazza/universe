# Recuperabilità con sonde parziali

Quale stato vede chi può invertire solo alcune interazioni? Partiamo da un qubit con ampiezze α e β. Ogni sonda è indipendente e parte in |0⟩. Il ramo 0 la lascia ferma. Il ramo 1 applica U e, se accessibile, U†. La maschera è incorporata nella lista delle porte, una decisione per sonda.

## Risultato

Per ogni U vale U†U = I modulo (gC, gN). Sia R il prodotto delle entrate U₀₀ delle sole sonde inaccessibili, con prodotto vuoto 1. La matrice ridotta del sistema ha diagonale p = |α|², q = |β|² e fuori diagonale z = α conj(β) conj(R) e conj(z). Tr(ρ²) vale p² + q² + 2|z|². Per interpretare 1 − Tr(ρ²) come entropia lineare occorre p + q = 1.

Con accesso completo ogni sonda torna in |0⟩. Senza accesso si ritrova il prodotto di tutte le risposte. Una sola copia perfetta rimasta fuori portata azzera z. Un overlap di modulo uno può invece cambiare la fase senza cambiare la purezza.

## Evidenza e limiti

[PartialRecovery.lean](../Universe/PartialRecovery.lean) rappresenta il circuito fattorizzato sul ramo 1. Dimostra la cancellazione locale, la normalizzazione delle risposte, la matrice ridotta e la purezza per liste finite arbitrarie. Il caso esplicito di copia perfetta usa una prima entrata rappresentata dal polinomio vuoto.

[Il calcolo diretto](../universe/partial_recovery.py) evita lo stato esponenziale. [I test](../tests/test_partial_recovery.py) lo confrontano con porte controllate sulle ampiezze complete per ogni maschera fino a cinque sonde e con una porta simbolica. La conclusione riguarda questo protocollo. Sonde inizialmente correlate e recupero ottimale su altri canali restano aperti.
