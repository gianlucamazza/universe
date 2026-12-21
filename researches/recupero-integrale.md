# Recupero integrale sui razionali di Gauss

## Quando basta un'unica porta?

Scriviamo i due rami puri come matrici con righe sui siti accessibili A e colonne sui siti nascosti B. Un'unitaria controllata dal sistema applica la stessa W a ogni colonna di v. Con rami normalizzati e fase di riferimento fissata sono equivalenti

1. i due stati ridotti su B coincidono, comprese le entrate fuori diagonale,
2. una W su A a coefficienti in ℚ(i) trasforma v in u,
3. una W di questo tipo dà guadagno ⟨u|Wv⟩ = 1.

Il terzo punto richiede fase compensata. Un guadagno di modulo uno si compensa moltiplicando la porta per il suo coniugato. Se il ramo porta una fase ignota z, la porta viene costruita sulle scritture note u e v, indipendentemente da z. Dopo l'intervento i rami ambientali coincidono e il sistema conserva z. L'ambiente può restare nello stato u.

[Lean](../Universe/RationalRecovery.lean) usa dimensioni finite arbitrarie. `reduced v i j` è ⟨vⱼ,vᵢ⟩. `full_iff` vale anche senza normalizzazione. `gain_one_iff` usa il residuo quadratico per passare dal guadagno uno all'uguaglianza colonna per colonna. `Unitary` richiede suriettività e conservazione del prodotto hermitiano. `linear` ne deduce la linearità.

## Algoritmo

Partiamo dall'identità. Consideriamo la colonna corrente x e il suo obiettivo y, di uguale norma. Se coincidono, proseguiamo. Altrimenti poniamo

    w = x − y
    d = ⟨w,x⟩
    T(z) = z − w ⟨w,z⟩ / d

Poiché d + coniugato(d) = ⟨w,w⟩ > 0, il denominatore è invertibile. T manda x in y e preserva i prodotti interni. L'inversa usa il denominatore coniugato. L'uguaglianza dei ridotti rende w ortogonale a ogni colonna già allineata. La composizione lascia quindi intatte le correzioni precedenti. Funziona anche con colonne nulle o linearmente dipendenti. Il passo complesso può avere d non reale.

Nel triangolo di [FragmentCriterion](criterio-frammenti.md), a pieno accesso basta un passo con d = 1. `triangle_exchange` verifica la riflessione di Householder su otto componenti e lo scambio dei due rami. La migliore stringa di Pauli raggiunge solo 4/9 di visibilità quadratica.

[Python](../universe/rational_recovery.py) restituisce la sequenza dei passi o `None`. Durante la sintesi esclude le colonne con norme diverse e controlla infine l'intera trasformazione. La porta prodotta agisce su nuovi vettori senza chiedere il valore dei bit nascosti. [I test](../tests/test_rational_recovery.py) confrontano il risultato con una traccia parziale indipendente in 25.600 combinazioni di rami e accessi a due siti. Controllano anche la matrice su una base completa, l'accesso non contiguo, la parità delle diagonali con coerenze diverse e il triangolo.

## Portata

L'equivalenza unitaria delle purificazioni è classica ([Watrous, teorema 2.12](https://cs.uwaterloo.ca/~watrous/TQI/TQI.2.pdf)). Qui costruiamo il testimone nello stesso campo dei dati, senza radici né decomposizioni numeriche. La soglia esatta di guadagno uno è distinta dall'ottimizzazione a visibilità intermedia del [teorema di Uhlmann](https://cs.uwaterloo.ca/~watrous/TQI/TQI.3.pdf). Nessuna ipotesi sul costo di decomporre W in porte elementari. Il risultato resta sperimentale, fuori dal certificato.
