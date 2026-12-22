# Due registri e un criterio operativo di oggettività

Un bit di puntatore è disponibile in due copie indipendentemente leggibili se ciascuno dei due osservatori, con il solo registro assegnato, può decodificarlo senza errore per entrambi i valori. I registri sono disgiunti. Gli osservatori conoscono la codifica e non comunicano. Si tratta di un criterio per questa coppia di registri.

## Due preparazioni

Poniamo h = (1+i)/2, così |h|² = 1/2 esattamente in ℚ(i). Il sistema controlla la scrittura e resta nella base del puntatore.

| Codifica | Registri per 0 | Registri per 1 | Lettura del bit                |
| -------- | -------------- | -------------- | ------------------------------ |
| Copie    | ∣00⟩           | ∣11⟩           | ciascun registro separatamente |
| Parità   | h(∣00⟩ + ∣11⟩) | h(∣01⟩ + ∣10⟩) | XOR dei due esiti              |

Per α e β arbitrari, entrambe le codifiche danno al sistema la diagonale (|α|², |β|²) e coerenza zero. Al punto (3/5, −4i/5) la purezza è 337/625. La decoerenza completa è quindi compatibile con entrambi i casi.

Nella codifica a parità ogni singolo registro ha matrice I/2 condizionatamente a ciascun bit. Qualunque funzione di quella matrice dà la stessa risposta nei due casi. La lettura diretta del singolo bit sbaglia con probabilità 1/2 su ogni ingresso normalizzato. Con prior sbilanciato si può migliorare la previsione indovinando sempre il valore più frequente. Il registro da solo continua a non dare informazione sul bit.

## Verifica e limiti

[Objectivity.lean](../Universe/Objectivity.lean) verifica normalizzazione dei rami, matrice ridotta del sistema, supporto dei due decodificatori e impossibilità di una decodifica locale perfetta per la parità. [Python](../universe/objectivity.py) calcola il peso degli errori. [I test](../tests/test_objectivity.py) ricostruiscono le due preparazioni con circuiti separati e ampiezze simboliche.

La parità usa registri correlati. Un criterio per frammenti arbitrari, soglie di errore, stabilità temporale e selezione di un singolo esito richiedono altre ipotesi e altre prove.

Per un numero arbitrario di registri e visibilità anche positiva si veda [la separazione tra informazione globale e accessibilità locale](separazione-registri.md).
