# Quante prove servono per distinguere due fasi

## Domanda

Dopo il recupero il sistema ha guadagno g e visibilità V = |g|. [Con firme esatte](limite-osservatori.md) ogni g ≠ 0 identifica la fase. Con un numero finito di prove no. Una quadratura di direzione c, con |c| = 1, dà esiti ±1 di media Re(conj(c) g z). Le direzioni 1 e i sono X e Y.

## Limite necessario

Fissiamo n quadrature in anticipo, anche diverse fra loro. Una regola qualunque decide fra due fasi z e w dagli n esiti. Sia ε il suo errore con prior uguali. Allora

    2 (1 − 2ε)² ≤ n V² |z − w|²

Servono quindi almeno 2(1 − 2ε)² / (V² |z − w|²) prove. Il limite vale anche per V = 1.

Se T maggiora V², la stessa disuguaglianza vale con T. Il [limite congiunto dei lettori](lettori-correlati.md) dà T = (∑√(P₀P₁))². Con due lettori di errore 9/25 il numero minimo di prove cresce di un fattore 625/576 se sono copie, 390625/331776 se sono indipendenti e 625/324 se non sbagliano mai insieme. Questo collega i registri rimasti al costo statistico di leggere la fase.

## Prova

Per due leggi P e Q e ogni regola di decisione, (1 − 2ε)² + s² ≤ 1 per ogni minorante s di ∑√(PQ). Lungo prove indipendenti i minoranti si moltiplicano. Per una prova ±1 con medie a e b usiamo la media armonica al posto della radice, che è razionale:

    ∑√(PQ) ≥ 1 − (a − b)² / (4 − (a + b)²)

Il passo geometrico è (a − b)² ≤ V² |z − w|² (4 − (a + b)²) / 4, per ogni direzione. Segue dall'ortogonalità di z + w e z − w quando |z| = |w|. Infine ∏(1 − κᵢ) ≥ 1 − ∑κᵢ.

## Limite sufficiente

Il punteggio, somma degli n esiti, ha media ∑mᵢ e varianza ∑(1 − mᵢ²). Per Chebyshev la probabilità di uno scarto quadratico almeno θ è al più la varianza divisa per θ. Con n prove di X e n di Y, la stima ẑ = (x̂ + i ŷ)/g ha rischio esatto

    E |ẑ − z|² = (2 − V²) / (n V²)

quindi P(|ẑ − z|² ≥ δ²) ≤ (2 − V²) / (n V² δ²). I due versi hanno la stessa scala, 1/(V² δ²).

## Evidenza e limiti della prima prova

Il rafforzamento in fondo alla nota supera i primi due limiti.

[FiniteIdentifiability.lean](../Universe/FiniteIdentifiability.lean) dimostra `Universe.FiniteIdentifiability.phase_samples`, la forma astratta `Universe.FiniteIdentifiability.samples`, e per il verso sufficiente `Universe.FiniteIdentifiability.moments` e `Universe.FiniteIdentifiability.chebyshev` su una lista di prove. [Python](../universe/sampling.py) enumera le leggi esatte. [I test](../tests/test_sampling.py) calcolano l'errore ottimale fino a cinque prove, il rischio dello stimatore a due quadrature e una strategia adattiva.

- **Costante.** La media armonica costa un fattore due. Dalla fedeltà quantistica, con [Fuchs e Caves](https://arxiv.org/abs/quant-ph/9604001), ci si aspetta 4 (1 − 2ε)² ≤ n V² |z − w|² per misure qualunque. I test lo confermano su tutti i casi enumerati. Non è formalizzato.
- **Adattività.** Lean tratta direzioni fissate in anticipo. La strategia adattiva provata nei test rispetta il limite, ma manca la prova.
- **Stimatore.** La combinazione delle due quadrature e il rischio esatto sono verificati solo in Python.
- **Misure collettive** su più copie e basi fuori dal piano X, Y non sono trattate.

La scala 1/(V² δ²) è quella attesa dall'informazione di Fisher. Il contributo è la versione esatta, senza numeri reali, e il legame con il limite dei lettori. Non rivendichiamo priorità.

## Rafforzamento: quadrature adattive e costante ottimale

[AdaptivePhase.lean](../Universe/AdaptivePhase.lean) tratta un albero di decisione
di profondità n. La direzione dipende dal prefisso degli esiti, mediante la
stessa strategia deterministica sotto entrambe le ipotesi e su copie fresche.
Posto κ = V² |z − w|² / 4 e W = 2ε, dimostra

```text
(1 − W)² ≤ 1 − (1 − κ)^n ≤ nκ
```

La costante 4 del limite lineare è ottimale uniformemente: per n = 1,
z = 1, w = −1 e g = 3/5 nella direzione X, W = 2/5 e (1 − W)² = κ = 9/25.
Il testimone è `Universe.AdaptivePhase.sharp_example`.

La prova non introduce radici. Dopo una quadratura scriviamo le due ampiezze
ruotate come a + ix e b + iy, con modulo quadratico E = V².
Si ha 1 − 2κ − ab = 1 − E + xy; la differenza tra
(1 − a²)(1 − b²) e il suo quadrato è (1 − E)(x − y)².
Il prodotto delle masse di errore e successo si propaga lungo le due
biforcazioni dell'albero (`combine`, `risk_product`).
`adaptive_sharp` e `adaptive_samples` concludono con il limite moltiplicativo
e quello lineare. La prova non estende ancora il risultato a misure collettive,
a POVM generali o a copie correlate.

Il programma `adaptive_phase_budget` calcola l'errore ottimale per una
strategia fissata e il maggiorante razionale, usando la stessa direzione
per ogni storia in entrambe le leggi. I test includono saturazione, fase
nascosta, protocollo vuoto e strategia dipendente dalla storia.
