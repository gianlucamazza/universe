# Quando la visibilità ha un estremo superiore ma nessun massimo

## Un taglio esatto per due rami entangled

Ordiniamo le parole come 00, 01, 10, 11. Il bit basso è accessibile. Posto h = (1+i)/2, scegliamo

    u = (h, 0, 0, h)
    v = (1/3, 0, 0, (2+2i)/3).

Entrambi hanno norma uno e rango di Schmidt due. I ridotti sul bit nascosto hanno pesi (1/2,1/2) e (1/9,8/9). La loro differenza impedisce il recupero integrale. I supporti coincidono, quindi quel bit non distingue perfettamente i rami. Un guadagno calibrato non nullo permette l'identificazione della fase. Rimangono in vigore le ipotesi distinte sulla [presenza di più lettori](limite-osservatori.md).

La [matrice incrociata](limiti-visibilita.md) è diagonale con entrate (1−i)/6 e 2/3. Per una porta W con diagonale a, b,

    V²(W) = |a(1−i)/6 + 2b/3|²
    r(q) = (9/2)(q − 1/2).

**Teorema.** Data una soglia razionale q, esiste una matrice unitaria W su ℚ(i) che soddisfa V²(W) > q se e solo se r(q) < 0 oppure r(q)² < 2. In termini reali il supremo è 1/2 + 2√2/9, circa 0,8142696805273545. Ogni porta su ℚ(i) ammette un miglioramento stretto. Su ℂ basta scegliere a = (1+i)/√2 e b = 1.

Per il limite superiore, |a| e |b| non superano uno. Espandendo il quadrato, r(V²) è al più la parte reale di a(1−i)conj(b), il cui modulo al quadrato è al più due. Nessun razionale ha quadrato due, per discesa sugli interi. Per superare q scegliamo W = diag(z(t),1), dove

    z(t) = (1−t²+2it)/(1+t²)
    r(V²(W)) = Re z(t) + Im z(t).

Per r(q) ≤ 1 scegliamo t = 1/3 e otteniamo 7/5 come valore di r. Altrimenti usiamo t = r(q)−1. Il margine su r(q) moltiplicato per 1+t² è esattamente t(2−r(q)²), positivo per le soglie ammissibili. Questo dà una porta migliore anche prendendo q uguale alla visibilità quadratica di una porta arbitraria.

[Lean](../Universe/VisibilityCut.lean) dimostra normalizzazione, limite stretto, unitarietà della porta, costruzione per ogni soglia, equivalenza e assenza di massimo. Il teorema `cut` usa solo razionali. L'espressione con la radice è l'interpretazione reale. La [routine Python](../universe/visibility_search.py) `beat_threshold` implementa questa costruzione per la coppia fissata. Le stringhe di Pauli arrivano a 13/18.

## Ricerca per rami arbitrari

Per piccoli registri si può cercare un intervallo verificabile anche senza conoscere il valore ottimo. Esempio riproducibile dalla radice del progetto

```python
from fractions import Fraction as Q
from universe.ring import g
from universe.visibility_search import search

h = g(Q(1, 2), Q(1, 2))
u = (h, g(), g(), h)
v = (g(Q(1, 3)), g(), g(), g(Q(2, 3), Q(2, 3)))
cert = search(u, v, 1)
b = cert.verify(u, v, 1)
assert Q(1, 2) < b.lower
assert (b.lower - Q(1, 2)) ** 2 < Q(8, 81) < (b.upper - Q(1, 2)) ** 2
assert 0 < b.gap < Q(1, 10**18)
```

1. Posto D = conj(G) elemento per elemento, il guadagno è tr(D†W). L'[iterazione polare di Newton](https://eprints.maths.manchester.ac.uk/694/1/high86p.pdf) propone una matrice Z, con arrotondamenti diadici intermedi e piccole traslazioni iniziali se D è singolare.
2. Scegliamo una fase razionale α per cui Z+αI è invertibile. Prendiamo la parte antihermitiana S di (Z−αI)(Z+αI)⁻¹. La trasformata di Cayley α(I+S)(I−S)⁻¹ dà una porta razionale esattamente unitaria.
3. Per cercare i fattori prendiamo come H la parte hermitiana di W†D. Se necessario aggiungiamo un multiplo positivo dell'identità. Per H = L diag(d) L† positiva definita, scegliamo Y = L e X = D(L†)⁻¹ diag(1/d). Allora D = X diag(d) Y† esattamente. Le colonne di X e Y sono i vettori del certificato. Se i tentativi falliscono, si usano direttamente D e I con pesi unitari.
4. Il [verificatore](../universe/visibility_bounds.py) ricalcola G dai dati originali e controlla la porta e i fattori. Il limite superiore proviene dal teorema generale di fattorizzazione. Il parametro `bits` regola la ricerca. L'errore effettivamente certificato è al più `gap`. Una differenza positiva fra i limiti da sola non esclude un massimo.

## Perché ci sono certificati arbitrariamente stretti

Argomento analitico in dimensione finita, esterno alla formalizzazione. Su ℂ la decomposizione ai valori singolari D = UΣV† dà |tr(D†W)| ≤ ∑σ e l'uguaglianza per W = UV†. È la stessa quantità che compare nella [fedeltà delle riduzioni](https://cs.uwaterloo.ca/~watrous/TQI/TQI.3.pdf) con la convenzione senza quadrato. Una fase razionale permette di evitare il polo della trasformata di Cayley. Approssimando le entrate della corrispondente matrice antihermitiana con razionali di Gauss e imponendo la simmetria esatta, si ottengono porte razionali convergenti a W.

Per i limiti superiori, i costi della fattorizzazione al passo 3 sono tr(D H⁻¹ D†) e tr(H). Con H = (D†D+δI)^(1/2) e δ positivo, diventano ∑σ²/√(σ²+δ) e ∑√(σ²+δ). Entrambi tendono a ∑σ anche in presenza di valori singolari nulli. Per ogni δ fissato si possono approssimare le entrate di H con razionali di Gauss conservando hermitianità e positività definita. L'inversa è continua in quel punto e la ricostruzione di D rimane esatta. Questo mostra l'esistenza di certificati arbitrariamente stretti. La procedura finita di ricerca può fermarsi prima di raggiungere la precisione desiderata.

I [test Python](../tests/test_visibility_search.py) confrontano le due strade indipendenti, includendo il caso con ottimo 576/625, accessi non contigui e matrici singolari. Lean non formalizza l'algoritmo di ricerca, la convergenza o l'argomento analitico generale. Le prove sono esterne al certificato 2.0.
