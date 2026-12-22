# Registri leggibili, coerenza e stima di una fase

## Domanda e protocollo

Quanta interferenza può riapparire se restano osservatori capaci di leggere il ramo? Consideriamo il sistema bilanciato con rami ∣0⟩u e z∣1⟩v. Il fattore comune (1+i)/2 dà peso 1/2 a ciascuno. La fase z ha modulo uno. I vettori u e v sono normalizzati, finiti, in ℚ(i) e possono essere correlati fra siti. Descrivono i registri **dopo** un intervento controllato dal sistema, fissato indipendentemente da z.

- Un osservatore legge i bit di un frammento nella base del puntatore. Il suo errore e usa prior uguali. Rε è il massimo numero di frammenti disgiunti con errore al più ε, con 0 ≤ ε < 1/2.
- La visibilità recuperata dal protocollo è V = |g| con g = ⟨u,v⟩. V = 1 preserva la coerenza a meno di una fase nota. Per ripristinarla esattamente serve g = 1 o una compensazione.
- La firma S(z) del sistema è la coppia delle medie di X e Y, scritta come numero complesso. Misuriamo la separazione fra firme. Non assumiamo un numero finito di campioni sufficiente per ricostruire z.

## Teorema

Se si toccano k < Rε siti e l'errore dei lettori su frammenti intatti non aumenta, allora

    V² ≤ 4ε(1−ε)
    |S(z) − S(w)|² = V² |z − w|² ≤ 4ε(1−ε) |z − w|².

La condizione sull'errore è un'ipotesi esplicita di [budget_bound](../Universe/FragmentBudget.lean). La dimostrazione vale per ogni famiglia ammissibile, quindi basta esibirne una di taglia superiore a k. Un sito può toccare al massimo uno dei frammenti disgiunti. Per il lettore rimasto, la somma di quadrati di [Interference.gap](../Universe/Interference.lean) è il doppio di 1 − (1−2e)² − V². Inoltre S(z) = gz. Questi due passi danno il limite.

Un lettore perfetto intatto implica V = 0. Per g noto e diverso da zero, anche piccolissimo, le firme esatte identificano la fase. L'inversione amplifica l'errore assoluto di un fattore 1/V. Il risultato riguarda questa lettura del sistema. Non ottimizza su tutti i canali di recupero o su misure congiunte dei registri.

## Tentativo di falsificazione

L'ipotesi più forte V² ≤ [4ε(1−ε)]^Rε senza intervento fallisce. Distribuiamo ampiezze (4/5,3/5) e (3/5,4/5) sulle stringhe tutte zero e tutte uno. Ogni singolo sito ha errore 9/25. Per quanti siti si aggiungano, V² = 576/625, esattamente il limite per un lettore. Due siti bastano a smentire il prodotto. Si tratta di copie dello stesso esito rumoroso. La disgiunzione spaziale non garantisce indipendenza statistica.

[Python](../universe/interference.py) calcola l'errore minimo per una lettura classica raggruppando le masse e cerca una famiglia disgiunta massima. La ricerca è esponenziale. [I test](../tests/test_interference.py) confrontano i decodificatori esaustivi, le misure di Pauli, il controesempio e la stabilità sotto inversioni controllate. Lean verifica la formula algebrica della firma. Il confronto con le matrici X e Y è un controllo Python distinto.

## Confronto con la letteratura

- [Englert, 1996](https://doi.org/10.1103/PhysRevLett.77.2154) stabilisce la dualità tra visibilità e informazione sul cammino. Qui usiamo il vantaggio di un lettore specifico, anche subottimale.
- [Riedel, 2017](https://arxiv.org/abs/1608.05377) studia registrazioni ridondanti e struttura dei rami. Il nostro criterio riguarda un bit prefissato e una soglia di errore.
- [Miatto et al.](https://arxiv.org/abs/1410.2313) ottimizzano la cancellazione con accesso limitato all'ambiente. Il nostro limite usa la persistenza di un lettore e una visibilità ottenuta.
- Modi et al., [Masking quantum information is impossible](https://arxiv.org/abs/1608.01695), trattano l'informazione nascosta nelle correlazioni. Qui la fase si legge dopo il recupero, con guadagno calibrato.
- [Taylor e McCulloch](https://arxiv.org/abs/2308.04494) confrontano costi di distinzione e interferenza. Contiamo siti toccati, anche da circuiti profondi.

Il contributo proposto è una formalizzazione finita e verificabile di queste connessioni. La priorità scientifica resta da stabilire. Prima di promuovere le prove nel certificato occorrono revisione delle ipotesi, contratti e punti razionali indipendenti.
