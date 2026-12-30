# Il taglio razionale generale per due parole accessibili

Il criterio della [nota sull'ottimo](ottimo-due-dimensioni.md) decide se la
porta unitaria su ℚ(i) raggiunge il massimo complesso. Resta una domanda
diversa: se la porta ottima non esiste su ℚ(i), si possono superare tutte
le soglie strettamente inferiori? Potrebbe altrimenti esistere un massimo
razionale più basso.

## Teorema

Sia G una matrice incrociata 2×2 su ℚ(i), F la sua norma di Frobenius
al quadrato e D=|det G|². Per ogni soglia razionale q,

    q < F oppure (q−F)² < 4D
      ↔ esiste W unitaria su ℚ(i) con |Σ Wᵢⱼ Gᵢⱼ|² > q.

Il primo membro è esattamente il taglio inferiore stretto di F+2√D,
scritto senza radici reali. Il limite superiore proviene da
`Universe.VisibilityOptimum.upper`; il verso di esistenza è
costruttivo e comprende G=0, rango uno e rango due, con determinante
arbitrario. Di conseguenza il supremo reale è F+2√D. Un massimo
razionale (non necessariamente dichiarato uguale al limite) esiste
**se e solo se** D=δ² per δ razionale non negativo e F+2δ è norma
quadra di un numero gaussiano razionale. Se una delle condizioni
fallisce, ogni porta razionale può essere migliorata strettamente.

Per due stati puri con due parole accessibili, la matrice è quella
dei [certificati incrociati](limiti-visibilita.md), con qualsiasi
dimensione nascosta. Il teorema riguarda una porta globale sul
sottosistema accessibile, non un circuito di profondità fissata.

## Costruzione esatta

**Separatore di quadrati.** Dati 0≤q<h, poni k=1+(2q+3)/(h−q) e
z=⌊√⌊k²q⌋⌋, dove la seconda radice è quella intera di un naturale.
Allora z²≤k²q<(z+1)² e z≤k(q+1). Ne segue

    r=(z+1)/k > 0
    q < r² < h.

Infatti (z+1)²≤k²q+2k(q+1)+1<k²h. Nessun algoritmo di ricerca
delle porte o confronto numerico con radici irrazionali.

**Supporto razionale della sfera.** Per un vettore razionale
v=(a,b,c,d), con 0<r e r²<|v|², si può assumere a≥0 (altrimenti
si cambia il segno di v e poi del risultato). Poni s=r+a, L=b²+c²+d²,
t=s²+L. Il punto stereografico

    p=((s²−L)/t, 2sb/t, 2sc/t, 2sd/t)

ha norma quadra esattamente uno e
(v·p−r)t=s(|v|²−r²)>0. Se c=d=0, anche le ultime due coordinate
di p sono zero: la stessa formula vale sul cerchio.

**Porta.** Si scelga una fase gaussiana razionale ω di norma uno
con H=F+2 Re(ω det G)>q. Se q<F basta ω=±1 con proiezione non
negativa; altrimenti il separatore di quadrati e il supporto sul
cerchio applicati a det G forniscono ω. Per q<0 basta l'identità.
Ora definisci

    A=conj(G₀₀)+ω G₁₁
    B=conj(G₁₀)−ω G₀₁.

La norma quadra della coppia (A,B) è H. Si separa q da H con r²
e si applica il supporto della sfera alle quattro coordinate reali
di A,B, ottenendo x,y∈ℚ(i) con |x|²+|y|²=1 e
Re(x conj(A)+y conj(B))>r. Completa la prima colonna con

    W = [[x, −ω conj(y)], [y, ω conj(x)]].

Le colonne sono ortonormali. La parte reale del guadagno è proprio
Re(x conj(A)+y conj(B)), dunque il suo modulo quadro è maggiore
di r²>q. Ogni scelta è razionale, a parte la radice intera esatta
del separatore. Non si introduce un assioma di densità.

## Conseguenze e limiti

| G                              | Supremo di V² | Esistenza del massimo su ℚ(i) |
| ------------------------------ | ------------- | ----------------------------- |
| diag(12/25,12i/25)             | 576/625       | sì                            |
| diag((1−i)/6,2/3)              | 1/2+2√2/9     | no                            |
| [[(1+i)/4,−1/4],[1/4,(1−i)/4]] | 3/4           | no                            |
| [[1+i,1],[0,0]]                | 3             | no (rango uno)                |

Gli ultimi tre casi hanno porte che battono qualsiasi soglia
razionale strettamente inferiore al rispettivo supremo; non esiste
un massimo più basso. Una soglia uguale al supremo, quando
razionale, non può essere **superata** nemmeno se il massimo è
raggiunto: il test di raggiungibilità non è il test stretto.

La costruzione è una soluzione esatta del problema di soglia, non
una sintesi efficiente di circuiti elementari. Gli interi possono
diventare grandi a precisioni elevate. Chiedere direttamente
una tolleranza desiderata è preferibile a sostituire ripetutamente
la soglia con il valore dell'ultima porta, perché i denominatori
possono crescere rapidamente. Non sono state dimostrate stime di
complessità bit ottimali, né la generalizzazione a più di due parole.
La crescita è misurata, non dimostrata, nella
[nota sulla completezza dei certificati](completezza-certificati.md).

## Evidenze e anteriorità

Il modulo Lean `Universe.RationalCut` formalizza
`square_between`, `sphere_support`, `circle_support`,
`phase_for`, `complete_unitary`, `first_norm`, `projection`,
`beat`, `cut`, `maximum_iff`, `no_maximum` e `branches_cut`.
La prova usa esplicitamente le formule dei testimoni e l'ordine
di ℚ, non la continuità in ℝ o la densità come assioma.
Il [codice Python](../universe/visibility_rational_cut.py) implementa
le stesse formule (non è codice estratto da Lean).
[I test](../tests/test_visibility_rational_cut.py) controllano
624 vettori della sfera, 150 matrici generiche, soglie con scala
fino a 10³⁰, matrici singolari e nulle, entrambi gli ostacoli
aritmetici, e l'azione indipendente della porta su rami normalizzati.

Il risultato analitico sottostante è noto. La norma traccia e il
massimo su unitarie complesse sono standard (si veda il
[teorema di Uhlmann, Watrous](https://johnwatrous.com/wp-content/uploads/TQI.pdf)).
La densità delle unitarie su ℚ(i) in U(n,ℂ) è esplicitamente
dimostrata da Eric Schmutz, [Rational Points on the Unit Sphere (2008)](https://doi.org/10.2478/s11533-008-0038-4).
Non rivendichiamo tale risultato come nuovo. Il contributo del
progetto è il criterio aritmetico composito e il testimone
diretto di soglia a due parole nel kernel razionale, senza
dipendenze da radici reali o analisi numerica. Nessuna promozione
automatica nel certificato 2.0.

## Direzione in dimensione arbitraria

Il [criterio polare](massimo-razionale.md) si estende a dimensione arbitraria.
I [certificati Python](polare-razionale.md) richiedono la radice normalizzata.

Per distinguere il criterio aritmetico dai risultati classici sulle radici matriciali si veda il [confronto bibliografico](spectral-prior-art.md).
