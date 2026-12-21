# Quando la visibilità ha un estremo superiore senza massimo

## Modello e limite

Il primo ramo normalizzato è t ⊗ |b⟩. Il secondo ramo v è arbitrario e normalizzato. Una porta W su A è controllata dal sistema e lascia intatto il resto B. Chiamiamo x la colonna di v con parola nascosta b. Il segnale è ⟨t,W x⟩ e il suo modulo quadro è al più E = ‖x‖². Una componente con parola nascosta diversa non può contribuire.

Su ℚ(i) questo limite è raggiunto **se e solo se E è la somma di due quadrati razionali**. Ogni guadagno ammissibile è razionale complesso, quindi il suo peso ha questa forma. Viceversa, dato z con |z|² = E, la costruzione del [recupero integrale](recupero-integrale.md) allinea x a z t. La stessa porta agisce sulle altre colonne. In [Lean](../Universe/AccessCeiling.lean) i teoremi `ceiling`, `realize` e `attainable_iff` operano sulla colonna in dimensione arbitraria.

Per un bersaglio della base, la migliore stringa di Pauli sposta sul bersaglio l'ampiezza più grande in modulo nella colonna. Il suo peso è quindi il massimo dei pesi individuali. E è invece la loro somma. Nel [triangolo](criterio-frammenti.md), scegliendo i siti migliori, otteniamo

| Siti accessibili | Migliore V² con flip o Pauli | Migliore V² con unitaria su ℚ(i) |
| ---------------- | ---------------------------- | -------------------------------- |
| 0 o 1            | 0                            | 0                                |
| 2                | 4/9                          | 4/9                              |
| 3                | 4/9                          | 1                                |

## Controesempio normalizzato su due qubit

Il bit basso è accessibile. Nell'ordine 00, 01, 10, 11 scegliamo

    u = (1, 0, 0, 0)
    v = (1, 1+i, 1, 0) / 2

La colonna x = (1, 1+i)/2 pesa 3/4. Un flip ottiene 1/2 di visibilità quadratica. Nessuna porta su ℚ(i) raggiunge 3/4. Infatti, eliminare i denominatori in a² + b² = 3/4 darebbe interi X,Y,Z con X² + Y² = 3 Z² e Z positivo. I quadrati modulo tre impongono che tutti e tre siano multipli di tre, producendo una discesa infinita. È il contenuto di `no_three_quarters`.

**Non esiste neppure un massimo inferiore.** Scriviamo p e q per i pesi delle due componenti dopo una porta qualunque. Se p = 0 si può tornare all'identità. Altrimenti usiamo

    k = 2(1−p)/(1+pq)
    a = 1 + qk
    b = 1 − k

Moltiplicare le due componenti per a e b produce un vettore della stessa norma, perché a²p + b²q = p + q. Il nuovo primo peso è maggiore di p. I due fattori servono a scegliere il vettore di arrivo. La trasformazione fisica è l'unitaria che allinea i vettori, costruita senza conoscere la fase ignota.

`normalized` e `example_signal` collegano le colonne ai rami completi. `normalized_no_maximum` prova che ogni porta è migliorabile. Partendo dall'identità, `approach` dà per ogni n una porta con scarto da 3/4 al più (1/2)·(1/4)ⁿ. La conclusione riguarda il campo scelto. Su ℂ la colonna normalizzata si può allineare esattamente al bersaglio.

## Riproduzione

[Python](../universe/access_ceiling.py) accetta bersagli della base, con `profile` per confrontare i repertori, `saturate` per verificare e usare un testimone z fornito e `improve` per costruire un singolo passo. La crescita dei denominatori limita l'iterazione. [I test](../tests/test_access_ceiling.py) confrontano i pesi con le stringhe esaustive e la matrice di Gram, verificano tutte le maschere del triangolo e cinque passi del controesempio. La prova universale della mancata saturazione è in Lean. L'ottimizzazione generale per due rami entangled resta aperta nel modello formale. Il certificato rimane invariato.
