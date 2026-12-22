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

**n copie, modulo qualunque.** Senza |a| = |b| vale solo il limite telescopico

    4 (1 − W)² ≤ n² |a − b|²

cioè 1 − W ≤ n |a − b| / 2. Una copia alla volta si sostituisce ρ(a) con ρ(b); ogni passo costa al più |a − b| / 2. Il punto a = 1, b = 0 con «entrambe le copie danno +1 lungo X» ha 4 (1 − W)² = 9/4: sopra 2 |a − b|² = 2, sotto 4 |a − b|² = 4.

**Più di due esiti.** Una misura ha elementi E₁, …, Eₘ non negativi con somma I. Una regola assegna a ogni esito una delle due ipotesi. La somma degli errori è quella dell'effetto a due esiti

    E = somma degli Eₖ su cui si decide a

ed E è un effetto, perché I − E è la somma degli altri elementi. Quindi tutti i limiti valgono per misure con un numero qualunque di esiti: su una copia, su due copie anche correlate, su n copie. Punto di controllo su una copia: metà del tempo Y e metà X, quattro esiti, dà W = 7/8 per a = (3 + i)/4, b = (3 − i)/4, sopra l'ottimo 3/4.

**Tre copie.** Per a = 3/5, b = −3/5 si misura X su ogni copia e si vota a maggioranza: otto esiti, W = 26/125, quindi 1 − W = 99/125. Supera 3/5, che è il limite con una e con due copie. Resta sotto il limite (1 − W)² ≤ 1 − (16/25)³ = 11529/15625. La terza copia serve, la seconda no.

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

Per il modulo qualunque i blocchi della prima copia, contratti con ρ(b) sulle altre, formano un effetto di una copia. Il limite di una copia dà il passo, l'induzione dà n passi.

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
- [Python](../universe/collective_copies.py) costruisce le n copie, il blocco Γ, le misure a più esiti e la strategia adattiva come misura. [I test](../tests/test_collective_copies.py) provano i limiti su effetti casuali per n = 1, 2, 3, la riduzione su misure casuali a tre esiti, il certificato su 180 coppie di uguale modulo e i punti di controllo.

Limiti:

- **Effetti.** In Lean un effetto è una matrice con forma quadratica fra 0 e la norma su ogni vettore razionale di Gauss: 4×4 su due copie, indicizzata da liste di n bit su n copie. L'ermiticità non è richiesta: W dipende solo dalla parte hermitiana. Su una copia la forma con liste e quella hermitiana 2×2 non sono collegate da un teorema.
- **Adattive e collettive.** Su due copie l'uguaglianza fra ottimo adattivo e ottimo collettivo è un teorema quando r e m sono razionali. Altrimenti le direzioni non sono razionali e l'enunciato richiede numeri reali: resta un calcolo sulla carta. Per n > 2 l'uguaglianza non è trattata. Non è dimostrato che direzioni fissate in anticipo facciano peggio.
- **Più di due copie.** Il limite 1 − (1 − κ)ⁿ vale per ogni n ma non è l'ottimo per stati misti: per n = 2 e V < 1 il limite κ (1 + V² − κ) è più stretto. L'ottimo esatto per n > 2 non è formalizzato, e nessun punto con n > 2 raggiunge il limite. La decomposizione di rango due è speciale per n = 2.
- **Moduli diversi.** Senza |a| = |b| c'è solo il limite telescopico, lineare in n per 1 − W. Il limite con la fedeltà, che cresce come √n, non è formalizzato: la fedeltà non è razionale in generale. Le copie hanno tutte la stessa coerenza.
- **Più di due esiti.** La regola è deterministica e le ipotesi sono due. Regole casuali e più di due ipotesi non sono trattate.
- **Stima.** Si confrontano due fasi. Nulla qui riguarda la [stima della fase](stima-fase.md) con misure collettive.
- **Copie correlate.** I due esempi mostrano che il limite può cadere. Non c'è un limite generale in funzione della correlazione.

Sono risultati standard. Il limite per un effetto è quello di Helstrom, 1 − W ≤ ‖ρ − σ‖₁ / 2. La forma 1 − (1 − κ)ⁿ segue dalla moltiplicatività della fedeltà e dalla disuguaglianza di Fuchs e van de Graaf, per ogni misura collettiva su copie indipendenti; qui è dimostrata per uguale modulo con un certificato razionale. Che misure locali adattive raggiungano l'ottimo collettivo è noto per stati puri ([Acín e altri](https://arxiv.org/abs/quant-ph/0410097)); per stati misti di un qubit il confronto è in [Higgins e altri](https://arxiv.org/abs/1012.3525). Il contributo è la versione esatta su razionali di Gauss, senza radici né autovalori, il certificato S ρ(a) S = (1 − κ) ρ(b) e i punti razionali di controllo. Non rivendichiamo priorità.
