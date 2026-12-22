# Quando un osservatore in più conta

## Criterio

Sia x l'esito degli osservatori già presenti e y quello di uno nuovo. Il limite congiunto con y non supera mai quello senza. Scende strettamente se e solo se esistono x e due esiti y, y′ con

    P₀(x,y) P₁(x,y′) ≠ P₀(x,y′) P₁(x,y)

Fissato x, il nuovo osservatore deve quindi poter cambiare il rapporto di verosimiglianza fra i rami. In caso contrario x è una statistica sufficiente. Non serve alcuna ipotesi sulle correlazioni.

## Casi

- **Copia.** Se y è funzione di x non contribuisce, per quanto sia accurato da solo.
- **Indipendente.** Contribuisce se e solo se distingue i rami e gli altri lasciano almeno un esito possibile in entrambi. Dopo un registro perfetto nessuno contribuisce più.
- **Parità.** Un osservatore inutile da solo può essere decisivo insieme a un altro. L'informazione individuale non è quindi una misura del contributo.

Il criterio riguarda il limite. V può restare sotto il limite per altre ragioni, per esempio fasi disallineate, e in quel caso un limite più stretto non implica una visibilità minore.

## Prova

«Strettamente» significa che un razionale t maggiora la somma congiunta e non quella ridotta. Se i rapporti sono costanti, le radici per eccesso di una riga si sommano in una radice valida per la riga intera. Se due esiti a, b e c, d differiscono, con D = ad − cb e M = ad + cb lo scarto sui quadrati è almeno D²/(2M). Radici razionali abbastanza fini separano allora le due somme. La prova non usa numeri reali.

## Evidenza e limiti

[ObserverContribution.lean](../Universe/ObserverContribution.lean) contiene `Universe.ObserverContribution.contribution_iff`, `Universe.ObserverContribution.monotone`, `Universe.ObserverContribution.copy_silent` e `Universe.ObserverContribution.independent_iff`. [I test](../tests/test_readers.py) confrontano il criterio con intervalli razionali su migliaia di tabelle casuali, senza discrepanze.

Il contenuto matematico è noto: è il caso di uguaglianza della disuguaglianza di elaborazione dei dati per una f-divergenza strettamente convessa, legato alla sufficienza. [Sayer e Williamson](https://arxiv.org/abs/2612.07726) studiano lo scarto in generale. La lettura come contributo di un osservatore alla perdita di interferenza è la parte propria di questa nota. La sua priorità non è stabilita.

Una [misura razionale](informazione-osservatori.md), l'informazione sul ramo I, dà al contributo un valore: l'incremento di I, che è nullo esattamente quando il criterio sopra dice che il lettore non conta. Lungo un ordine fissato gli incrementi si sommano, ma dipendono dall'ordine. La parità mostra che una misura calcolata sui singoli non può bastare.
