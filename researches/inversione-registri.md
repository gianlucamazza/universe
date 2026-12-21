# Stesse letture, recupero diverso

Per un qubit con ampiezze α e β, scriviamo il bit del sistema su due registri. Poniamo h = (1+i)/2. Chi interviene controlla il sistema e può scegliere uno solo dei due registri. La quantità da ripristinare è la matrice ridotta del sistema per ogni ingresso. Non chiediamo di riportare entrambi i registri nello stato iniziale.

| Scrittura        | Ramo 0         | Ramo 1         | Dopo una CNOT dal sistema verso un registro |
| ---------------- | -------------- | -------------- | ------------------------------------------- |
| Copie            | ∣00⟩           | ∣11⟩           | Sistema diagonale                           |
| Parità           | h(∣00⟩ + ∣11⟩) | h(∣01⟩ + ∣10⟩) | Stato iniziale del sistema                  |
| Parità con segno | h(∣00⟩ + ∣11⟩) | h(∣01⟩ − ∣10⟩) | Sistema diagonale                           |

## Perché il segno conta

Le due parità coincidono in ogni probabilità della base computazionale. Entrambe consentono di leggere il bit con XOR, ed entrambe danno I/2 a ciascun registro condizionatamente al ramo. Dopo la stessa CNOT le ampiezze della seconda codifica si cancellano nel termine incrociato. La coerenza del sistema rimane zero anche se si invertono entrambi i bit. Quindi conoscere tutte le probabilità del puntatore e poter toccare tutti i siti non garantisce neppure un segnale di fase con soli flip controllati.

Conoscendo la scrittura si può correggere il ramo 1 prima della CNOT. Sul registro sinistro si applica Z. Sul destro serve −Z perché cambia il segno di ∣0⟩. Il segno relativo tra rami è osservabile. Una fase ignota nell'ingresso torna così leggibile sul sistema quando entrambe le ampiezze sono non nulle e la fase di riferimento è nota.

## Verifica

[RecordReversal.lean](../Universe/RecordReversal.lean) riusa le codifiche di [Objectivity](../Universe/Objectivity.lean), le permutazioni di Observer e la traccia parziale simbolica. Verifica le matrici prima e dopo, i pesi e la correzione. [I test Python](../tests/test_record_reversal.py) confrontano le porte esplicite, le matrici locali condizionate, le quattro maschere di inversione e il segno sbagliato sul registro destro.

[Zurek, eq. 8](https://arxiv.org/abs/quant-ph/9805065) considera una distanza di ridondanza tramite trasformazioni locali di Pauli. Qui il confronto isola proprio la differenza tra il repertorio X e l'aggiunta di una correzione Z controllata. [Modi et al.](https://arxiv.org/abs/1608.01695) discutono l'informazione di fase assente dalle marginali. Il controllo negativo qui riguarda un circuito specifico. Non stabilisce un'impossibilità per tutti i canali.
