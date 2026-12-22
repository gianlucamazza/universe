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

## Evidenza e limiti

[ReaderIndependence.lean](../Universe/ReaderIndependence.lean) dimostra `Universe.ReaderIndependence.exact_mul`, `Universe.ReaderIndependence.many`, `Universe.ReaderIndependence.marginals_insufficient`, `Universe.ReaderIndependence.parity_synergy` e, per lo stato esplicito, `Universe.ReaderIndependence.below_product`. [I test](../tests/test_readers.py) costruiscono tre stati con gli stessi errori individuali che raggiungono i tre limiti.

La fattorizzazione del coefficiente di Bhattacharyya è classica. L'indipendenza condizionata è l'ipotesi di indipendenza forte di [Le e Olaya-Castro](https://arxiv.org/abs/1803.08936), lì espressa con l'informazione mutua condizionata. I valori estremi della tabella riguardano questa famiglia a un parametro. Non è dimostrato che 324/625 sia il minimo fra tutte le distribuzioni con quei marginali.
