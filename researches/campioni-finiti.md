# Quante prove servono per distinguere due fasi

## Domanda

Dopo il recupero il sistema ha guadagno g e visibilità V = |g|. [Con firme esatte](limite-osservatori.md) ogni g ≠ 0 identifica la fase. Con un numero finito di prove no. Una quadratura di direzione c, con |c| = 1, dà esiti ±1 di media Re(conj(c) g z). Le direzioni 1 e i sono X e Y.

## Limite necessario

Ogni prova misura una copia fresca con una quadratura. La direzione può dipendere dagli esiti precedenti, con la stessa strategia sotto entrambe le ipotesi. Una regola qualunque decide fra due fasi z e w dagli n esiti. Sia ε il suo errore con prior uguali e κ = V² |z − w|² / 4. Allora

    (1 − 2ε)² ≤ 1 − (1 − κ)ⁿ ≤ n κ

cioè 4 (1 − 2ε)² ≤ n V² |z − w|². Servono quindi almeno 4 (1 − 2ε)² / (V² |z − w|²) prove. Il limite vale anche per V = 1.

La costante 4 non si migliora: con una prova, z = 1, w = −1, g = 3/5 e la direzione X l'errore ottimale è ε = 1/5 e (1 − 2ε)² = κ = 9/25.

Se T maggiora V², la stessa disuguaglianza vale con T. Il [limite congiunto dei lettori](lettori-correlati.md) dà T = (∑√(P₀P₁))². Con due lettori di errore 9/25 il numero minimo di prove cresce di un fattore 625/576 se sono copie, 390625/331776 se sono indipendenti e 625/324 se non sbagliano mai insieme. Questo collega i registri rimasti al costo statistico di leggere la fase.

## Prova

Per due leggi P e Q e ogni regola di decisione, (1 − 2ε)² + B² ≤ 1, con B = ∑√(PQ). Per una prova ±1 con medie a e b

    B² = (1 + ab + √((1 − a²)(1 − b²))) / 2

Scriviamo le ampiezze ruotate conj(c) g z e conj(c) g w come a + ix e b + iy. Hanno modulo quadratico V², e 4κ = (a − b)² + (x − y)². Allora 1 − 2κ − ab = 1 − V² + xy, e

    (1 − a²)(1 − b²) − (1 − V² + xy)² = (1 − V²)(x − y)² ≥ 0

Dunque B² ≥ 1 − κ per ogni direzione. La prova in Lean non estrae radici. Propaga il prodotto delle masse di errore e di successo lungo le due biforcazioni dell'albero degli esiti e ottiene (1 − 2ε)² ≤ 1 − (1 − κ)ⁿ. Infine (1 − κ)ⁿ ≥ 1 − nκ.

Una prima prova, per direzioni fissate in anticipo, sostituisce la radice con la media armonica, ∑√(PQ) ≥ 1 − (a − b)² / (4 − (a + b)²), e perde un fattore due: 2 (1 − 2ε)² ≤ n V² |z − w|².

## Limite sufficiente

Il punteggio, somma degli n esiti, ha media ∑mᵢ e varianza ∑(1 − mᵢ²). Per Chebyshev la probabilità di uno scarto quadratico almeno θ è al più la varianza divisa per θ. Con n prove di X e n di Y e guadagno noto, la [stima](stima-fase.md) ẑ = (x̂ + i ŷ)/g ha rischio esatto

    E |ẑ − z|² = (2 − V²) / (n V²)

quindi P(|ẑ − z|² ≥ δ²) ≤ (2 − V²) / (n V² δ²). I due versi hanno la stessa scala, 1/(V² δ²).

## Evidenza

- [AdaptivePhase.lean](../Universe/AdaptivePhase.lean): `Universe.AdaptivePhase.adaptive_sharp` per il limite moltiplicativo, `Universe.AdaptivePhase.adaptive_samples` per quello lineare con un maggiorante T qualunque, `Universe.AdaptivePhase.sharp_example` per l'uguaglianza.
- [MixedStrategies.lean](../Universe/MixedStrategies.lean): gli stessi due limiti per le strategie casuali.
- [FiniteIdentifiability.lean](../Universe/FiniteIdentifiability.lean): la prima prova, `Universe.FiniteIdentifiability.phase_samples` e la forma astratta `Universe.FiniteIdentifiability.samples`; per il verso sufficiente `Universe.FiniteIdentifiability.moments` e `Universe.FiniteIdentifiability.chebyshev`.
- [PhaseEstimator.lean](../Universe/PhaseEstimator.lean): il rischio dello stimatore, `Universe.PhaseEstimator.phase_risk`, e la coda `Universe.PhaseEstimator.phase_tail`.
- [Python](../universe/sampling.py) enumera le leggi esatte, anche adattive. [I test](../tests/test_sampling.py) calcolano l'errore ottimale fino a cinque prove; [altri test](../tests/test_adaptive_phase.py) provano saturazione, fase nascosta, protocollo vuoto e una strategia che dipende dalla storia.

## Limiti

- **Strategie casuali.** Una strategia casuale è una miscela di deterministiche, e (1 − 2ε)² è convessa in ε, quindi il limite resta: `Universe.MixedStrategies.mixed_sharp` e `Universe.MixedStrategies.mixed_samples`, per miscele finite con pesi razionali estratte all'inizio. Una scelta casuale a ogni passo si riduce a questo caso; la riduzione non è formalizzata.
- **Misure.** Solo quadrature nel piano X, Y su copie fresche e indipendenti. Restano fuori basi fuori dal piano, POVM generali, misure collettive su più copie e copie correlate. Le [misure collettive](misure-collettive.md) trattano gli effetti qualunque su una copia e su due.
- **Stimatore.** Il rischio è esatto per guadagno noto. Non è dimostrato che lo stimatore sia ottimale. Il caso di [guadagno ignoto](guadagno-ignoto.md) è trattato a parte.

La scala 1/(V² δ²) è quella attesa dall'informazione di Fisher, e la costante 4 è quella attesa dalla fedeltà quantistica di [Fuchs e Caves](https://arxiv.org/abs/quant-ph/9604001). Il contributo è la versione esatta, senza numeri reali, e il legame con il limite dei lettori. Non rivendichiamo priorità.

La [robustezza dei decodificatori](robustezza-decodificatori.md) ricava il maggiorante T direttamente da un limite certificato all'errore del decoder dei registri inaccessibili, senza assumere lettori indipendenti.
