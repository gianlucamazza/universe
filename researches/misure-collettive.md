# Che cosa aggiungono le misure collettive

## Domanda

Il [limite dei campioni finiti](campioni-finiti.md) vale per quadrature nel piano X, Y, una per copia, scelte anche in modo adattivo. Restavano fuori i test generali su una copia, le misure che agiscono insieme su più copie e le copie correlate. Un test qualunque distingue due fasi meglio di una quadratura? E un test collettivo su due copie meglio di due quadrature? Che cosa cambia con n copie, o con più di due esiti?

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

## Più copie e più esiti

**n copie, uguale modulo.** Sia κ = |a − b|² / 4. Se |a| = |b| ≤ 1, per ogni effetto congiunto su n copie indipendenti

    (1 − W)² ≤ 1 − (1 − κ)ⁿ

È lo stesso secondo membro del limite adattivo dei [campioni finiti](campioni-finiti.md), ora per ogni misura congiunta. Ne segue la forma lineare

    4 (1 − W)² ≤ n |a − b|²

Con a = g z e b = g w è 4 (1 − W)² ≤ n V² |z − w|². Le misure collettive non cambiano il numero di copie necessario. Per n = 2 il limite di sopra, κ (1 + V² − κ), resta più stretto: coincide con questo solo per stati puri.

**n copie, modulo qualunque: limite telescopico.** Senza |a| = |b| il primo limite dimostrato è

    4 (1 − W)² ≤ n² |a − b|²

cioè 1 − W ≤ n |a − b| / 2. Una copia alla volta si sostituisce ρ(a) con ρ(b); ogni passo costa al più |a − b| / 2. Il punto a = 1, b = 0 con «entrambe le copie danno +1 lungo X» ha 4 (1 − W)² = 9/4: sopra 2 |a − b|² = 2, sotto 4 |a − b|² = 4.

**n copie, modulo qualunque: limite con la fedeltà.** Siano A = |a|² e B = |b|², entrambi al più 1. Per ogni razionale λ ≥ 0 con λ² (1 − A) ≤ 1 − B sia

    f = (1 + Re(conj(a) b) + λ (1 − A)) / 2

Allora per ogni effetto congiunto su n copie indipendenti

    (1 − W)² ≤ 1 − fⁿ

Non serve |a| = |b|. La fedeltà di una copia è F = (1 + Re(conj(a) b) + √((1 − A)(1 − B))) / 2, in generale non razionale. Il numero f è un suo minorante razionale: λ (1 − A) ≤ √((1 − A)(1 − B)). Se λ² (1 − A) = 1 − B allora f = F. Se a è puro, A = 1, ogni λ dà f = F = (1 + Re(conj(a) b)) / 2. Negli altri casi λ è un taglio razionale dal basso di √((1 − B)/(1 − A)) e f si avvicina a F quanto si vuole. Il teorema usa solo f. Che f sia sotto F è dimostrato nella nota sulla [fedeltà congiunta](fedelta-congiunta.md), con i tagli razionali della radice.

Con λ = 1 e B ≤ A:

    1 − f = |a − b|² / 4 + (A − B) / 4

Per |a| = |b| è κ: si ritrova il limite di uguale modulo. Scambiando a e b se serve, per ogni coppia nel disco

    4 (1 − W)² ≤ n (|a − b|² + ||a|² − |b|²|)

È il limite lineare in n per (1 − W)², cioè 1 − W cresce al più come √n. Sul punto a = 1, b = 0, n = 2 dà (1 − W)² ≤ 3/4, contro 9/16 dell'effetto di sopra e 1 del limite telescopico.

| a, b con B ≤ A         | 1 − f con λ = 1 | 1 − F             |
| ---------------------- | --------------- | ----------------- |
| 1, 0                   | 1/2             | 1/2               |
| 3/5, 0                 | 9/50            | 1/10, con λ = 5/4 |
| (−3 + i)/5, 1/4        | 11/40           | 1/5, con λ = 5/4  |
| 1/2, 1/3               | 1/24            | circa 0,00842     |
| (3 + i)/4, (−1 + 2i)/5 | 27/80           | circa 0,25114     |

Nelle ultime due righe F non è razionale: con λ di denominatore 10⁶ il minorante f dista da F meno di 10⁻⁶.

**Il termine ||a|² − |b|²| serve.** Sia a = 1, b = 1 − 1/n, con n copie e il proiettore su |+⟩ⁿ. Allora 1 − W = 1 − (1 − 1/(2n))ⁿ ≥ 1/3 per ogni n ≥ 1, mentre n |a − b|² = 1/n. Quindi nessuna costante C dà 4 (1 − W)² ≤ C n |a − b|² per moduli diversi. La ragione è che vicino a uno stato puro 1 − F è lineare, non quadratica, nella distanza.

**Più di due esiti.** Una misura ha elementi E₁, …, Eₘ non negativi con somma I. Una regola assegna a ogni esito una delle due ipotesi. La somma degli errori è quella dell'effetto a due esiti

    E = somma degli Eₖ su cui si decide a

ed E è un effetto, perché I − E è la somma degli altri elementi. Quindi tutti i limiti valgono per misure con un numero qualunque di esiti: su una copia, su due copie anche correlate, su n copie. Punto di controllo su una copia: metà del tempo Y e metà X, quattro esiti, dà W = 7/8 per a = (3 + i)/4, b = (3 − i)/4, sopra l'ottimo 3/4.

**Tre copie.** Per a = 3/5, b = −3/5 si misura X su ogni copia e si vota a maggioranza: otto esiti, W = 26/125, quindi 1 − W = 99/125. Supera 3/5, che è il limite con una e con due copie. Resta sotto il limite (1 − W)² ≤ 1 − (16/25)³ = 11529/15625. La terza copia serve, la seconda no.

Su questo punto 99/125 è l'ottimo: nessun effetto congiunto su tre copie fa meglio. Le coerenze sono reali, quindi ρ(a) e ρ(b) sono diagonali nella base X e le tre copie sono due leggi di probabilità sulle otto parole. L'ottimo è la loro distanza in variazione, raggiunta dal voto a maggioranza. Qui misure locali fissate, adattive e collettive danno lo stesso valore, e il limite 11529/15625 non è raggiunto: (99/125)² = 9801/15625.

**Stati puri, tre copie.** Per |a| = |b| = 1 il limite 1 − (1 − κ)ⁿ è il quadrato dell'ottimo di Helstrom, raggiunto da un proiettore nel piano di ψ(a)ⁿ e ψ(b)ⁿ con coefficienti in generale non razionali. Per a = 1, b = i, n = 3 il limite è 7/8, che non è un quadrato razionale: nessun effetto razionale di Gauss lo raggiunge. I proiettori razionali su ψ(1)³ + t (1 + i) ψ(i)³ danno

    1 − W = 7 (1 − 2t²) / (8 (1 − t + 2t²))

| t      | 1 − W         | 7/8 − (1 − W)²    |
| ------ | ------------- | ----------------- |
| 0      | 7/8           | circa 0,109       |
| 1/8    | 217/232       | 7/53824           |
| 4/31   | 6503/6952     | circa 1,4 · 10⁻⁷  |
| 31/240 | 194873/208328 | circa 1,6 · 10⁻¹⁰ |

Il massimo è in t = 2 − √14/2, non razionale. Il limite è quindi l'estremo superiore, non un massimo, sugli effetti razionali.

**Adattive e collettive su due copie.** Sia |a| = |b|, r = |a − b| e m = √(1 + |a + b|² / 4). Se r e m sono razionali, le direzioni

    prima: (a − b) / r        seconda: ((a − b) ± r (a + b) / 2) / (r m)

sono razionali di modulo uno, con il segno del primo esito. La strategia decide a se il secondo esito è +1. Allora

    1 − W = r m / 2,   16 (1 − W)² = |a − b|² (4 + |a + b|²)

È il limite collettivo. La strategia è una misura collettiva a quattro esiti, quindi il suo effetto è un effetto su due copie, e nessun altro effetto fa meglio. Sotto questa ipotesi l'ottimo adattivo e l'ottimo collettivo coincidono. Punto di controllo: a, b = 5/12 ± i/2, r = 1, m = 13/12, direzioni i e (±5 + 12i)/13, W = 11/24.

## Prova

Per una copia 1 − W = Re((a − b) e), dove e è l'elemento fuori diagonale di E. Positività di E e di I − E danno 4 |e|² ≤ 1. Poi Cauchy–Schwarz.

Per due copie sia Δ = ρ(a) ⊗ ρ(a) − ρ(b) ⊗ ρ(b), con δ = a − b e σ = a + b. Se |a| = |b|, Δ ha rango due:

    8 Δ = |v⟩⟨u| + |u⟩⟨v|,   u = (conj(δ), 0, 0, δ),   v = (conj(σ), 2, 2, σ)

I due vettori sono ortogonali, con |u|² = 2 |δ|² e |v|² = 2 |σ|² + 8. Quindi 8 (1 − W) = 2 Re⟨u, E v⟩. Per un effetto e due vettori ortogonali vale 4 |⟨u, E v⟩|² ≤ |u|² |v|². La prova usa la forma quadratica di E e di I − E solo sulle combinazioni s u + t v. Non servono autovalori né radici.

Per la strategia adattiva: la prima media è ±r/2. La seconda quadratura ha medie (±r/2 + s)/m dopo l'esito +1 e (±r/2 − s)/m dopo −1, con s = |a + b|² / 4 e m² = 1 + s. La differenza delle due leggi sugli esiti con secondo esito +1 è (r/4)(1 + m) + (r/4)(m − 1) = r m / 2. Le direzioni sono razionali solo in casi particolari, per esempio a, b = c ± i d con 1 + c² quadrato razionale.

**n copie.** Non servono autovalori, radici né purificazioni. Sia δ = a − b e

    S = [[1, −conj(δ)/2], [−δ/2, 1]]

Se |a| = |b| valgono due identità razionali: S ρ(a) S = (1 − κ) ρ(b) e Tr(ρ(a) S) = 1 − κ. Il blocco

    Γ = [[ρ(a), ρ(a) S], [S ρ(a), S ρ(a) S]]

è non negativo: ρ(a) = (|x⟩⟨x| + (1 − |a|²) |e⟩⟨e|) / 2 con x = (1, a) ed e = (0, 1), e Γ è la stessa somma con (x, S x) e (e, S e). Su n copie i quattro blocchi sono potenze tensoriali. Contrarre una copia alla volta conserva la positività, quindi per ogni effetto E la matrice 2×2 delle tracce è non negativa. Con P e Q le probabilità di accettare, F = (1 − κ)ⁿ e y la traccia del blocco misto:

    |y|² ≤ F P Q,   |F − y|² ≤ F (1 − P)(1 − Q)

La seconda viene da I − E. Da qui F ≤ 1 − (P − Q)² con sola aritmetica razionale. È la disuguaglianza di Fuchs e van de Graaf con la fedeltà moltiplicativa; la radice della fedeltà non compare mai, perché S contiene tutto tranne il fattore 1/√(1 − κ).

Per il limite telescopico i blocchi della prima copia, contratti con ρ(b) sulle altre, formano un effetto di una copia. Il limite di una copia dà il passo, l'induzione dà n passi.

**Moduli diversi.** Sia adj(ρ) l'aggiunta classica, con ρ adj(ρ) = det(ρ) I, e

    S = ρ(b) + λ adj(ρ(a))

Per matrici 2×2 vale X Y X = Tr(X Y) X − det(X) adj(Y). Ne seguono, senza ipotesi su a e b,

    Tr(ρ(a) S) = f,   S ρ(a) S + μ adj(ρ(a)) = f ρ(b),   μ = ((1 − B) − λ² (1 − A)) / 4

Se μ ≥ 0 il blocco [[ρ(a), ρ(a) S], [S ρ(a), f ρ(b)]] è il blocco Γ di prima più un termine non negativo, quindi è una somma di quattro termini di Kraus. Il resto della prova è identico: contrazione di una copia alla volta, matrice 2×2 delle tracce per E e per I − E, e la stessa aritmetica con F = fⁿ. Per λ = 1 e |a| = |b| si ha μ = 0 e S è la matrice di prima.

Per coerenze reali ρ(t) = ((1 + t)/2) |+⟩⟨+| + ((1 − t)/2) |−⟩⟨−|. La traccia contro n copie è la somma sulle parole della base X dei pesi per la forma quadratica di E sul vettore prodotto, che sta fra 0 e la norma.

## Evidenza e limiti

- [CollectiveMeasurements.lean](../Universe/CollectiveMeasurements.lean), una copia: `Universe.CollectiveMeasurements.single_copy`, la forma di fase `Universe.CollectiveMeasurements.single_copy_phase`, il legame con le quadrature `Universe.CollectiveMeasurements.quadEffect_valid` e `Universe.CollectiveMeasurements.quadEffect_accept`, l'uguaglianza `Universe.CollectiveMeasurements.single_attained`.
- Due copie: `Universe.CollectiveMeasurements.collective_two`, poi `Universe.CollectiveMeasurements.collective_phase`, `Universe.CollectiveMeasurements.collective_sharp` e `Universe.CollectiveMeasurements.collective_samples`. Il passo centrale è `Universe.CollectiveMeasurements.compress`. Per gli stati antipodali `Universe.CollectiveMeasurements.antipodal`.
- Punti di controllo: `Universe.CollectiveMeasurements.collective_attained` con `Universe.CollectiveMeasurements.best_effect`, `Universe.CollectiveMeasurements.adaptive_attains`, `Universe.CollectiveMeasurements.antipodal_point` con `Universe.CollectiveMeasurements.bothPlus_effect`, `Universe.CollectiveMeasurements.bracket_point`, `Universe.CollectiveMeasurements.unequal_modulus`.
- Copie correlate: `Universe.CollectiveMeasurements.entangled_copies` con `Universe.CollectiveMeasurements.twinPlus_effect`, e `Universe.CollectiveMeasurements.classical_copies` con `Universe.CollectiveMeasurements.bothMinus_effect`. Ogni proiettore di rango uno è un effetto: `Universe.CollectiveMeasurements.proj_effect`.
- [Python](../universe/collective_measurements.py) costruisce stati, effetti e strategie con aritmetica esatta. [I test](../tests/test_collective_measurements.py) provano i due limiti su effetti casuali, somme scalate di proiettori razionali, e verificano la decomposizione di Δ, i punti di controllo e una famiglia di 60 coppie dove proiettore ottimo e strategia adattiva raggiungono entrambi il limite.
- [CollectiveCopies.lean](../Universe/CollectiveCopies.lean), n copie di uguale modulo: `Universe.CollectiveCopies.joint_copies`, la forma di fase `Universe.CollectiveCopies.joint_sharp`, le forme lineari `Universe.CollectiveCopies.joint_samples` e `Universe.CollectiveCopies.joint_phase_samples`. Il certificato è in `Universe.CollectiveCopies.gram_tt` e `Universe.CollectiveCopies.gram_tr`; la positività in `Universe.CollectiveCopies.kraus_good`, `Universe.CollectiveCopies.gram_good`, `Universe.CollectiveCopies.phi_nonneg` e `Universe.CollectiveCopies.quad`. Le probabilità sono fra 0 e 1: `Universe.CollectiveCopies.accept_bounds`.
- Modulo qualunque: `Universe.CollectiveCopies.joint_linear`, con il passo `Universe.CollectiveCopies.swap_first` e `Universe.CollectiveCopies.contr_effect`.
- Più di due esiti. Su n copie `Universe.CollectiveCopies.povm_effect`, `Universe.CollectiveCopies.povm_error` e `Universe.CollectiveCopies.povm_copies`. Su una copia `Universe.CollectiveCopies.povmH_valid`, `Universe.CollectiveCopies.povmH_error` e `Universe.CollectiveCopies.povm_single`. Su due copie, anche correlate, `Universe.CollectiveCopies.povmM_effect`, `Universe.CollectiveCopies.povmM_error` e `Universe.CollectiveCopies.povm_two`.
- Adattive e collettive su due copie: `Universe.CollectiveCopies.adaptive_two`, `Universe.CollectiveCopies.adaptive_optimal_two` e `Universe.CollectiveCopies.adaptive_joint_two`. La strategia è una misura collettiva, con qualunque regola, per `Universe.CollectiveCopies.adaptive_povm`, con le probabilità di `Universe.CollectiveCopies.product_accept` e la somma degli errori di `Universe.CollectiveCopies.adaptive_povm_error`.
- Le due copie di questo file e le matrici 4×4 di sopra coincidono: `Universe.CollectiveCopies.ofMat_effect` e `Universe.CollectiveCopies.ofMat_error`.
- Punti di controllo: `Universe.CollectiveCopies.povm_point` con `Universe.CollectiveCopies.fourOutcomes_povm`, `Universe.CollectiveCopies.three_copies_point` con `Universe.CollectiveCopies.vote_povm` e `Universe.CollectiveCopies.rank1_nonneg`, `Universe.CollectiveCopies.linear_point`, `Universe.CollectiveCopies.adaptive_two_point`.
- [CollectiveTightness.lean](../Universe/CollectiveTightness.lean), moduli diversi: `Universe.CollectiveTightness.joint_fidelity` con `Universe.CollectiveTightness.infidelity`, poi `Universe.CollectiveTightness.joint_unequal` e la forma lineare `Universe.CollectiveTightness.joint_unequal_samples`. Il certificato è in `Universe.CollectiveTightness.cert_tt` e `Universe.CollectiveTightness.cert_tr`; la positività in `Universe.CollectiveTightness.cert_good` e `Universe.CollectiveTightness.good_add`. Punti di controllo: `Universe.CollectiveTightness.unequal_point`. Il termine in più serve: `Universe.CollectiveTightness.linear_fails`, con `Universe.CollectiveTightness.flat_effect` e `Universe.CollectiveTightness.survival_inverse`.
- Strettezza: `Universe.CollectiveTightness.three_copies_optimum` con `Universe.CollectiveTightness.real_trace`; `Universe.CollectiveTightness.pure_strict` con `Universe.CollectiveTightness.no_root`; `Universe.CollectiveTightness.pure_near`. Ogni multiplo di un proiettore di rango uno con c ⟨x, x⟩ ≤ 1 è un effetto su n copie: `Universe.CollectiveTightness.rank1_effect`, da `Universe.CollectiveTightness.cauchy`.
- [Python](../universe/collective_tightness.py) costruisce S, il blocco, i tagli razionali di λ, l'ottimo per coerenze reali e la famiglia di proiettori per stati puri. [I test](../tests/test_collective_tightness.py) provano le identità del certificato su 15 × 15 coppie, il limite su effetti casuali e misure a tre e a 2ⁿ esiti per n = 1, 2, 3 con moduli diversi, stati uguali e stato nullo, e un controllo indipendente: per ogni effetto fⁿ non supera la fedeltà classica (√(P Q) + √((1 − P)(1 − Q)))² delle due leggi sugli esiti, confrontata senza radici. Provano anche che una coppia entangled con le stesse marginali esce dal limite.
- [Python](../universe/collective_copies.py) costruisce le n copie, il blocco Γ, le misure a più esiti e la strategia adattiva come misura. [I test](../tests/test_collective_copies.py) provano i limiti su effetti casuali per n = 1, 2, 3, la riduzione su misure casuali a tre esiti, il certificato su 180 coppie di uguale modulo e i punti di controllo.

Limiti:

- **Effetti.** In Lean un effetto è una matrice con forma quadratica fra 0 e la norma su ogni vettore razionale di Gauss: 4×4 su due copie, indicizzata da liste di n bit su n copie. L'ermiticità non è richiesta: W dipende solo dalla parte hermitiana. Su una copia la forma con liste e quella hermitiana 2×2 non sono collegate da un teorema.
- **Adattive e collettive.** Su due copie l'uguaglianza fra ottimo adattivo e ottimo collettivo è un teorema quando r e m sono razionali. Altrimenti le direzioni non sono razionali e l'enunciato richiede numeri reali: resta un calcolo sulla carta. Per n = 3 l'uguaglianza è dimostrata su un solo punto, a = 3/5, b = −3/5, dove gli stati commutano e bastano misure fissate. Per coerenze reali l'uguaglianza vale per ogni n, con misure fissate: vedi la [fedeltà congiunta](fedelta-congiunta.md). Per tre copie di stati misti che non commutano c'è una separazione: sul punto (1 ± i)/2 ogni misura adattiva sta sotto 11/16 e un effetto congiunto lo supera, in `Universe.CollectiveSeparation.separation`; vedi la [separazione collettiva](separazione-collettiva.md). Su quella famiglia le direzioni fissate in anticipo raggiungono l'ottimo locale.
- **Più di due copie.** Il limite 1 − (1 − κ)ⁿ vale per ogni n ma non è l'ottimo per stati misti: per n = 2 e V < 1 il limite κ (1 + V² − κ) è più stretto, e per n = 3 sul punto ±3/5 l'ottimo è 9801/15625 contro 11529/15625. L'ottimo esatto per n > 2 è formalizzato per le coerenze reali, in `Universe.CollectiveCommuting.commuting_optimum`; per stati che non commutano c'è su tre copie un solo punto, con un maggiorante (`Universe.CollectiveSeparation.joint_spectrum`) e un effetto razionale vicino (`Universe.CollectiveSeparation.joint_near`); che il maggiorante sia l'estremo superiore sugli effetti razionali non è dimostrato. La decomposizione di rango due è speciale per n = 2.
- **Stati puri.** Che il limite sia l'ottimo di Helstrom sui complessi è teoria nota, non formalizzata. In Lean c'è un punto: 7/8 non è raggiunto e un proiettore razionale arriva a meno di 1/7000. Che la famiglia in t converga a 7/8 è un calcolo esatto in Python su quattro valori, non un teorema per ogni ε. Per tre copie il limite è un quadrato razionale solo se 1 − (1 − κ)³ = r², cioè su un punto razionale della curva y² = x³ + 1, che ha solo i punti con x = −1, 0, 2: quindi solo per stati uguali o ortogonali. Per quattro copie lo stesso segue dal teorema di Fermat su x⁴ − y⁴ = z². Sono risultati classici citati, non dimostrati qui; i test li verificano su 25 coppie.
- **Moduli diversi.** Il limite con la fedeltà usa un minorante razionale f. Che f ≤ F e che f = F quando μ = 0 sono in `Universe.CollectiveFidelity.alberti_lower` e `Universe.CollectiveFidelity.alberti_attained`, con la fedeltà nella forma di Alberti. Il limite 1 − Fⁿ stesso non è stretto per stati misti. La costante della forma lineare, |a − b|² + ||a|² − |b|²|, è quella di λ = 1: il secondo termine si sostituisce con uno quadratico, (A − B)² / (2 − A − B), in `Universe.CollectiveHarmonic.joint_harmonic_samples`; vedi la [separazione collettiva](separazione-collettiva.md). `Universe.CollectiveTightness.linear_fails` mostra solo che un termine oltre |a − b|² è necessario. Copie con coerenze diverse sono in `Universe.CollectiveHarmonic.joint_independent`.
- **Più di due esiti.** La regola è deterministica e le ipotesi sono due. Regole casuali e più di due ipotesi non sono trattate.
- **Stima.** Si confrontano due fasi. Nulla qui riguarda la [stima della fase](stima-fase.md) con misure collettive.
- **Copie correlate.** I due esempi mostrano che il limite può cadere. Un limite in funzione dello stato congiunto è in `Universe.CollectiveCorrelated.correlated_fidelity`: vedi la [fedeltà congiunta](fedelta-congiunta.md).

Sono risultati standard. Il limite per un effetto è quello di Helstrom, 1 − W ≤ ‖ρ − σ‖₁ / 2. La forma 1 − (1 − κ)ⁿ segue dalla moltiplicatività della fedeltà e dalla disuguaglianza di Fuchs e van de Graaf, per ogni misura collettiva su copie indipendenti; qui è dimostrata con un certificato razionale, per uguale modulo con la fedeltà esatta e per moduli diversi con un suo minorante razionale. L'operatore S è, a meno del fattore √F, la media geometrica che compare nella forma di Uhlmann della fedeltà; per un qubit è razionale quando lo è √((1 − A)(1 − B)). Che misure locali adattive raggiungano l'ottimo collettivo è noto per stati puri ([Acín e altri](https://arxiv.org/abs/quant-ph/0410097)); per stati misti di un qubit il confronto è in [Higgins e altri](https://arxiv.org/abs/1012.3525). Il contributo è la versione esatta su razionali di Gauss, senza radici né autovalori, il certificato S ρ(a) S = (1 − κ) ρ(b) e i punti razionali di controllo. Non rivendichiamo priorità.
