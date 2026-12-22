# Stessa visibilità, diversa accessibilità del ramo

Estendiamo [il caso a due registri](oggettivita.md). Consideriamo m ≥ 2
qubit ambientali, due rami equiprobabili e a > b ≥ 0 razionali con
a² + b² = 1. In una coppia ortonormale E, O prepariamo i rami
u = aE + bO e v = bE + aO.

- **Copie.** E è la parola di soli zeri, O quella di soli uno.
- **Parità.** E e O sono le sovrapposizioni uniformi sulle parole di parità
  rispettivamente pari e dispari. Ogni ampiezza non nulla è
  ((1+i)/2)^(m−1), con modulo quadro 1/2^(m−1).

## Che cosa resta uguale

Il prodotto interno è 2ab in entrambi i codici. Senza agire sui registri,
il sistema ha quindi lo stesso guadagno g = 2ab e le stesse leggi di
quadratura per ogni fase, anche con una politica adattiva comune su copie
fresche. L'uguaglianza segue passo per passo perché, a storia fissata,
la media dipende dalla codifica solo attraverso g. Non si confrontano qui
ottimi su accessi parziali all'ambiente.

La lettura congiunta in base computazionale restituisce un'etichetta
con leggi (a²,b²) e (b²,a²). Data l'etichetta, la parola è uniforme sul
relativo supporto in entrambi i rami. Suddividere ogni massa tra k parole
con lo stesso rapporto lascia invariata la somma nella
[discriminazione triangolare dimezzata](informazione-osservatori.md).
Dunque I = (a²−b²)² e I + |g|² = 1. I riguarda questa lettura.

## Che cosa cambia

Nelle copie, su ogni frammento proprio non vuoto le due matrici ridotte
sono diagonali sulle parole costanti, con pesi scambiati. Basta un registro
per sbagliare con probabilità b². Nella parità, si isoli un bit escluso.
A ogni coppia di indici visibili e per ogni assegnazione degli altri bit
esclusi, sommare su quel bit scambia i due addendi passando da u a v.
Anche gli elementi fuori diagonale coincidono. Qualunque misura sul
frammento ha errore minimo 1/2.

Definiamo R come il massimo numero di frammenti disgiunti capaci di
errore ≤ b² nel riconoscere il ramo, contando anche l'intero ambiente
come possibile frammento. Si ottiene R = m per copie e R = 1 per parità.
Questo conteggio operativo non richiede indipendenza statistica né
letture non disturbanti. Per b > 0 i singoli registri nelle copie sono
informativi ma fallibili. Per a = 4/5, b = 3/5 si ha g = 24/25,
I = 49/625 e la soglia è 9/25. Per b = 0 si ritrova il caso perfetto.

## Precedenti e verifiche

La distinzione tra informazione globale e ridondanza è già presente in
[Blume-Kohout e Zurek](https://arxiv.org/abs/quant-ph/0408147).
Nella base X, a meno di una fase globale comune, i rami di parità hanno
coefficienti (a+b)/√2 e ±(a−b)/√2 sulle due parole costanti.
Sono GHZ generalizzati, coerentemente con
[Walck e Lyons](https://arxiv.org/abs/0707.4428). Non rivendichiamo priorità.

[RecordSeparation.lean](../Universe/RecordSeparation.lean) tratta la parità
per ogni numero di registri. `Universe.RecordSeparation.isometry` dà il
prodotto interno 2ab, `Universe.RecordSeparation.decoded` le leggi
dell'etichetta e `Universe.RecordSeparation.hidden` l'uguaglianza delle
matrici ridotte, elemento per elemento, quando almeno un registro è escluso.
`Universe.RecordSeparation.separation` li riunisce e
`Universe.RecordSeparation.noisy` fissa i valori 49/625 e 24/25.
`Universe.RecordSeparation.information_samples` porta I nel
[limite sui campioni](campioni-finiti.md): 4 (1 − 2ε)² ≤ n (1 − I) |z − w|².
Le ampiezze in Lean sono reali e la normalizzazione è una media. Il lato
delle copie, il conteggio R e il fatto che matrici ridotte uguali diano
errore 1/2 per ogni misura sono argomentati qui, non formalizzati.

[Python](../universe/record_separation.py) e [test](../tests/test_record_separation.py)
enumerano tutti i frammenti propri non vuoti per m da 2 a 6 e tre
coppie di ampiezze, per entrambi i codici. Il confronto delle leggi
adattive usa tre prove. La costruzione esplicita ha costo esponenziale.
