# Indipendenza condizionata e controesempi

## Fattorizzazione

Se, fissato il ramo, gli esiti di due osservatori sono indipendenti, la somma B = ∑√(P₀P₁) è il prodotto delle due somme individuali. Per k osservatori, anche diversi fra loro, il prodotto dei maggioranti individuali è un maggiorante congiunto. Il limite sulla visibilità decresce allora esponenzialmente nel numero di lettori con B ≤ b < 1.

## Le letture individuali non bastano

Due osservatori binari sbagliano ciascuno con probabilità 9/25, in entrambi i rami. Sia w la probabilità che sbaglino insieme. I marginali non dipendono da w. Il limite congiunto sì:

| Correlazione degli errori | w      | Limite su V²           |
| ------------------------- | ------ | ---------------------- |
| Copie                     | 9/25   | 576/625 = 92,16%       |
| Indipendenti              | 81/625 | 331776/390625 ≈ 84,93% |
| Mai simultanei            | 0      | 324/625 = 51,84%       |

![Due lettori con lo stesso errore 9/25: il limite su V² e il numero minimo di prove dipendono dalla correlazione degli errori](../papers/figures/lettori.svg)

La terza riga falsifica un'ipotesi naturale, che l'indipendenza sia il caso più restrittivo. Due errori che non capitano mai insieme vincolano molto di più: due esiti concordi sono certamente corretti. Uno stato esplicito su ℚ(i) raggiunge 324/625.

La parità è il caso limite. Ciascun osservatore da solo ha B = 1 e non vincola nulla. Insieme danno B = 0 e nessuna interferenza è recuperabile.

Il prodotto dei limiti individuali non è quindi né un maggiorante né un minorante del limite congiunto. Il numero di osservatori, da solo, non misura l'irreversibilità.

## Correlazioni diverse nei due rami

La tabella usa la stessa probabilità w di errore congiunto nei due rami. Se i rami hanno probabilità diverse a e b, con 0 ≤ a, b ≤ e, il limite scende ancora. Per ogni errore individuale e ≤ 1/2, il minimo del limite su V² è

    min(4e², e(1 − 2e))

Per e = 9/25 vale 63/625, contro 324/625. Si ottiene quando in un ramo i lettori non sbagliano mai insieme e nell'altro sbagliano sempre insieme: resta un solo esito comune ai due rami. Fra le tabelle con a = b il minimo è 4e², in a = b = 0.

Il valore 63/625 è un estremo superiore mai raggiunto. Nessun elemento di ℚ(i) ha modulo quadro 63/625, perché 63 non è somma di due quadrati razionali. Ogni stato con quella tabella ha V² < 63/625, e per ogni n uno stato esplicito arriva a meno di 1/(n+1) dal limite. Un esempio raggiunge 63/625 − 18/600625. È lo stesso fenomeno aritmetico di [limite-accesso](limite-accesso.md).

[LeastJointBound.lean](../Universe/LeastJointBound.lean) dimostra `Universe.LeastJointBound.least_bound` per ogni a, b ed e, `Universe.LeastJointBound.mirrored_least` per a = b, `Universe.LeastJointBound.asymmetric_point` per la tabella a 9/25, e per gli stati `Universe.LeastJointBound.not_norm`, `Universe.LeastJointBound.never_reached`, `Universe.LeastJointBound.above_62` e `Universe.LeastJointBound.approached`. [I test](../tests/test_least_joint_bound.py) controllano una griglia di (a, b) per cinque valori di e. Gli stati sono costruiti solo per e = 9/25. Errori diversi fra i due lettori non sono trattati. Con [tre lettori](tre-lettori.md) il minimo del limite è zero per ogni e.

## Evidenza e limiti

[ReaderIndependence.lean](../Universe/ReaderIndependence.lean) dimostra `Universe.ReaderIndependence.exact_mul`, `Universe.ReaderIndependence.many`, `Universe.ReaderIndependence.marginals_insufficient`, `Universe.ReaderIndependence.parity_synergy` e, per lo stato esplicito, `Universe.ReaderIndependence.below_product`. [I test](../tests/test_readers.py) costruiscono tre stati con gli stessi errori individuali che raggiungono i tre limiti.

La fattorizzazione del coefficiente di Bhattacharyya è classica. L'indipendenza condizionata è l'ipotesi di indipendenza forte di [Le e Olaya-Castro](https://arxiv.org/abs/1803.08936), lì espressa con l'informazione mutua condizionata. I valori della tabella riguardano la famiglia in cui i due rami hanno la stessa correlazione.
