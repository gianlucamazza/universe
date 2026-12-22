# Che cosa aggiungono le misure collettive

## Domanda

Il [limite dei campioni finiti](campioni-finiti.md) vale per quadrature nel piano X, Y, una per copia, scelte anche in modo adattivo. Restavano fuori i test generali su una copia, le misure che agiscono insieme su più copie e le copie correlate. Un test qualunque distingue due fasi meglio di una quadratura? E un test collettivo su due copie meglio di due quadrature?

## Modello

Una copia è il qubit ρ(a) = [[1, conj(a)], [a, 1]] / 2, con coerenza a = g z e V = |g|. Un test a due esiti è un effetto E, con 0 ≤ E ≤ I. Accetta con probabilità Tr(ρ E). Per due ipotesi a e b la somma dei due errori è

    W = 1 − Tr(ρ(a) E) + Tr(ρ(b) E)

cioè W = 2ε a prior uguali. Una quadratura di direzione c è l'effetto (I + Re(c) X + Im(c) Y)/2. Due copie indipendenti sono ρ(a) ⊗ ρ(a). Un test collettivo è un effetto 4×4 qualunque, anche non prodotto. Gli elementi sono razionali di Gauss.

## Risultati

**Una copia.** Per ogni effetto razionale e ogni coppia a, b

    4 (1 − W)² ≤ |a − b|²

Con a = g z e b = g w il secondo membro è V² |z − w|². È lo stesso limite delle quadrature con n = 1. Un test generale a due esiti non aggiunge nulla. Qui non serve |a| = |b|.

**Due copie.** Se |a| = |b|, per ogni effetto collettivo

    16 (1 − W)² ≤ |a − b|² (4 + |a + b|²)

Con κ = V² |z − w|² / 4 diventa

    (1 − W)² ≤ κ (1 + V² − κ)

Il limite adattivo con n = 2 era (1 − W)² ≤ 1 − (1 − κ)² = κ (2 − κ). Quello collettivo è più stretto di κ (1 − V²). Quindi il limite già dimostrato per le quadrature vale per ogni misura collettiva su due copie, e così la forma lineare 4 (1 − W)² ≤ 2 V² |z − w|². I due limiti coincidono solo per stati puri, V = 1.

**Il limite è raggiunto, anche senza misure collettive.** Punto di controllo: g = (3 + i)/4, z = 1, w = (4 − 3i)/5, quindi a = (3 + i)/4, b = (3 − i)/4, V² = 5/8 e κ = 1/16.

| Strategia                                       | 1 − W                      | (1 − W)²       |
| ----------------------------------------------- | -------------------------- | -------------- |
| Una copia, quadratura Y (ottima)                | 1/4                        | 16/256         |
| Due copie, direzioni fissate (migliore trovata) | 201/676, circa 0,297       | meno di 23/256 |
| Due copie, quadrature adattive                  | 5/16                       | 25/256         |
| Due copie, effetto collettivo ottimo            | 5/16                       | 25/256         |
| Limite adattivo già noto, n = 2                 | non razionale, circa 0,348 | 31/256         |

L'effetto collettivo ottimo è il proiettore sul vettore (3 − 5i, 4, 4, 3 + 5i)/10. La strategia adattiva misura prima Y. Poi misura la direzione (3 + 4i)/5 se l'esito è +1 e (−3 + 4i)/5 se è −1. Dà lo stesso W = 11/16. Su questo punto la misura collettiva non aggiunge nulla alle quadrature adattive. Il vecchio limite, 31/256, non era stretto.

La riga delle direzioni fissate è una ricerca esatta su 16 direzioni razionali, non un teorema.

**Stati antipodali.** Con b = −a il limite su due copie è (1 − W)² ≤ |a|², lo stesso di una copia. Per g = 3/5, z = 1, w = −1 vale W = 2/5 con una copia e con due. La seconda copia non serve a prior uguali.

**Un punto non razionale.** Per g = 3/5, z = 1, w = (3 + 4i)/5 il limite collettivo è (1 − W)² ≤ 1449/15625. Non è un quadrato razionale. Una strategia adattiva razionale dà 1 − W = 2472/8125, con quadrato fra 1446/15625 e 1449/15625.

**Moduli diversi.** Senza |a| = |b| la forma lineare con costante 2 è falsa. Con a = 1, b = 0 e l'effetto prodotto «entrambe le copie danno +1 lungo X» si ha W = 1/4, quindi 4 (1 − W)² = 9/4 > 2 |a − b|² = 2. Il [guadagno ignoto](guadagno-ignoto.md) mostra lo stesso fenomeno per le quadrature.

**Copie correlate.** Il limite usa l'indipendenza delle copie. Due esempi con marginali uguali alle copie di coerenza ±3/5:

- Coppia entangled. Gli stati congiunti sono i proiettori sui vettori (3, 1, 1, 3) e (1, −3, −3, 1). Sono ortogonali: W = 0, contro (1 − W)² ≤ 9/25 per copie indipendenti.
- Miscela classica nella base X. Sotto la prima ipotesi 3/5 su (+, +), 1/5 su (+, −) e 1/5 su (−, +). Sotto la seconda 1/5 su (+, +) e 4/5 su (−, −). Basta misurare X su ogni copia e accettare la seconda ipotesi se entrambe danno −1: W = 1/5 e (1 − W)² = 16/25, sopra 9/25 e sopra il limite adattivo 369/625.

Quindi con copie correlate il numero di prove non limita l'errore: conta lo stato congiunto.

## Prova

Per una copia 1 − W = Re((a − b) e), dove e è l'elemento fuori diagonale di E. Positività di E e di I − E danno 4 |e|² ≤ 1. Poi Cauchy–Schwarz.

Per due copie sia Δ = ρ(a) ⊗ ρ(a) − ρ(b) ⊗ ρ(b), con δ = a − b e σ = a + b. Se |a| = |b|, Δ ha rango due:

    8 Δ = |v⟩⟨u| + |u⟩⟨v|,   u = (conj(δ), 0, 0, δ),   v = (conj(σ), 2, 2, σ)

I due vettori sono ortogonali, con |u|² = 2 |δ|² e |v|² = 2 |σ|² + 8. Quindi 8 (1 − W) = 2 Re⟨u, E v⟩. Per un effetto e due vettori ortogonali vale 4 |⟨u, E v⟩|² ≤ |u|² |v|². La prova usa la forma quadratica di E e di I − E solo sulle combinazioni s u + t v. Non servono autovalori né radici.

Sulla carta, con numeri reali, la strategia adattiva che raggiunge il limite è generale. La prima quadratura è lungo a − b. La seconda è lungo (a − b) ± |a − b| (a + b)/2, con il segno del primo esito. Le direzioni sono razionali solo in casi particolari, per esempio a, b = c ± i d con 1 + c² quadrato razionale.

## Evidenza e limiti

- [CollectiveMeasurements.lean](../Universe/CollectiveMeasurements.lean), una copia: `Universe.CollectiveMeasurements.single_copy`, la forma di fase `Universe.CollectiveMeasurements.single_copy_phase`, il legame con le quadrature `Universe.CollectiveMeasurements.quadEffect_valid` e `Universe.CollectiveMeasurements.quadEffect_accept`, l'uguaglianza `Universe.CollectiveMeasurements.single_attained`.
- Due copie: `Universe.CollectiveMeasurements.collective_two`, poi `Universe.CollectiveMeasurements.collective_phase`, `Universe.CollectiveMeasurements.collective_sharp` e `Universe.CollectiveMeasurements.collective_samples`. Il passo centrale è `Universe.CollectiveMeasurements.compress`. Per gli stati antipodali `Universe.CollectiveMeasurements.antipodal`.
- Punti di controllo: `Universe.CollectiveMeasurements.collective_attained` con `Universe.CollectiveMeasurements.best_effect`, `Universe.CollectiveMeasurements.adaptive_attains`, `Universe.CollectiveMeasurements.antipodal_point` con `Universe.CollectiveMeasurements.bothPlus_effect`, `Universe.CollectiveMeasurements.bracket_point`, `Universe.CollectiveMeasurements.unequal_modulus`.
- Copie correlate: `Universe.CollectiveMeasurements.entangled_copies` con `Universe.CollectiveMeasurements.twinPlus_effect`, e `Universe.CollectiveMeasurements.classical_copies` con `Universe.CollectiveMeasurements.bothMinus_effect`. Ogni proiettore di rango uno è un effetto: `Universe.CollectiveMeasurements.proj_effect`.
- [Python](../universe/collective_measurements.py) costruisce stati, effetti e strategie con aritmetica esatta. [I test](../tests/test_collective_measurements.py) provano i due limiti su effetti casuali, somme scalate di proiettori razionali, e verificano la decomposizione di Δ, i punti di controllo e una famiglia di 60 coppie dove proiettore ottimo e strategia adattiva raggiungono entrambi il limite.

Limiti:

- **Effetti.** In Lean un effetto su due copie è una matrice con forma quadratica fra 0 e la norma su ogni vettore razionale di Gauss. L'ermiticità non è richiesta: W dipende solo dalla parte hermitiana. Non è dimostrato che il prodotto di due quadrature soddisfi questa definizione in generale, solo per gli effetti dei punti di controllo.
- **Adattive e collettive.** L'uguaglianza fra ottimo adattivo e ottimo collettivo è un teorema solo sul punto di controllo. In generale è un calcolo sulla carta, verificato dai test dove le direzioni sono razionali. Non è dimostrato che direzioni fissate in anticipo facciano peggio.
- **Più di due copie.** Per n > 2 il limite collettivo non è formalizzato. La decomposizione di rango due è speciale per n = 2.
- **Più di due esiti.** Si trattano solo test a due esiti. Per decidere fra due ipotesi bastano: ogni POVM seguito da una regola di decisione si riduce a un effetto. La riduzione non è formalizzata.
- **Stima.** Si confrontano due fasi. Nulla qui riguarda la [stima della fase](stima-fase.md) con misure collettive.
- **Copie correlate.** I due esempi mostrano che il limite può cadere. Non c'è un limite generale in funzione della correlazione.

Sono risultati standard. Il limite per un effetto è quello di Helstrom, 1 − W ≤ ‖ρ − σ‖₁ / 2. La forma 1 − (1 − κ)ⁿ segue dalla moltiplicatività della fedeltà e dalla disuguaglianza di Fuchs e van de Graaf, per ogni misura collettiva su copie indipendenti. Che misure locali adattive raggiungano l'ottimo collettivo è noto per stati puri ([Acín e altri](https://arxiv.org/abs/quant-ph/0410097)); per stati misti di un qubit il confronto è in [Higgins e altri](https://arxiv.org/abs/1012.3525). Il contributo è la versione esatta su razionali di Gauss, senza radici né autovalori, e i punti razionali di controllo. Non rivendichiamo priorità.
