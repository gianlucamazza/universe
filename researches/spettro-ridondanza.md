# Quali ridondanze sono possibili a visibilità fissata?

Consideriamo due stati puri normalizzati u, v di m ≥ 1 qubit ambientali,
con prior uguali, e V = |⟨u,v⟩|. Ogni osservatore dispone di un
frammento non vuoto e può effettuare una misura binaria arbitraria sul
proprio frammento. Si valuta il suo errore medio sul ramo, senza comunicazione.
R(ε) è il massimo numero di frammenti disgiunti con errore ottimo ≤ ε.
È ammesso anche l'intero ambiente. Il massimo della famiglia vuota vale zero.
Non è richiesto che gli errori degli osservatori siano indipendenti.

## Teorema

Poniamo e = (1 − √(1 − V²))/2. Al variare dei due stati con m e V fissati,
per ogni soglia 0 ≤ ε ≤ 1/2 si ottengono esattamente i seguenti valori.

| Soglia      | Valori possibili di R(ε)  |
| ----------- | ------------------------- |
| ε < e       | 0                         |
| e ≤ ε < 1/2 | tutti gli interi da 1 a m |
| ε = 1/2     | m                         |

Per V = 1 l'intervallo centrale è vuoto. Per V = 0 comincia da zero.
Il risultato classifica un conteggio a soglia fissata. Non classifica
tutte le funzioni di accesso dei sottoinsiemi né tutti i profili simultanei
al variare della soglia.

## Limiti necessari

Scelta la fase relativa in modo che il prodotto interno sia V, per V < 1
le direzioni normalizzate di u+v e u−v sono ortogonali. Applicando a queste
due direzioni la matrice di Hadamard si ottiene una base E,O in cui
u = aE + bO, v = bE + aO con a = √(1−e), b = √e, 2ab = V.
Per un effetto che predice u, siano x,y gli elementi diagonali in E,O.
Il termine incrociato è identico nei due rami. Il doppio dell'errore è
1 − (a²−b²)(x−y) ≥ 2b², con uguaglianza per la proiezione su E.
È il limite di Helstrom per stati puri. Ogni misura locale si estende
all'ambiente con l'identità. Dunque sotto e nessun frammento basta, e
da e in poi almeno l'intero ambiente basta. Al più m frammenti disgiunti
sono non vuoti. A errore 1/2 si può indovinare sempre lo stesso ramo.
Per V = 1 gli stati coincidono a meno di fase e indovinare è ottimo.

## Costruzione per ogni r da 1 a m

Dividere i qubit in r blocchi non vuoti. E è la sovrapposizione uniforme
delle parole **pari in ogni blocco**, O di quelle **dispari in ogni blocco**.
I supporti sono disgiunti e hanno 2^(m−r) parole ciascuno. Una stessa
fase globale permette di usare ((1+i)/2)^(m−r) come ampiezza.
Usare u,v nella forma precedente. Per tutti gli r coincidono anche

- il guadagno del sistema senza interventi sui registri, 2ab, quindi le
  leggi di tutte le quadrature adattive sul sistema a fase fissata e copie fresche;
- l'[informazione congiunta](informazione-osservatori.md) in base computazionale,
  I = (a²−b²)² = 1−V², perché ciascuna delle due masse dell'etichetta è
  suddivisa uniformemente sul proprio supporto.

Un frammento contenente un blocco intero legge la sua parità con errore
b². È ottimo per il limite precedente. Se manca almeno un bit in ogni
blocco, sceglierne uno per blocco e invertirli simultaneamente nella parte
esclusa. È un'involuzione senza punti fissi che scambia E e O e conserva
l'insieme delle parole fuori dai due supporti. Per ogni coppia di indici
visibili, la somma della traccia parziale si raggruppa così in coppie
identiche nei due rami. Questo include gli elementi fuori diagonale.
Le due matrici ridotte coincidono e l'errore ottimo è 1/2.

Nell'intervallo centrale i blocchi danno quindi r frammenti sufficienti.
Ogni famiglia disgiunta di frammenti sufficienti usa almeno un blocco
distinto per membro, perciò R = r. Ad esempio, con m = 5, a = 4/5,
b = 3/5 e blocchi di dimensioni (2,2,1) si ha V = 24/25, I = 49/625,
R(9/25) = 3. Due bit presi uno da ciascuna coppia sono ciechi.

## Evidenze e limiti

[BlockRecords.lean](../Universe/BlockRecords.lean) dimostra gli ingredienti
su razionali. `Universe.BlockRecords.optimal` è il limite 2b² sul doppio
dell'errore, dati x ≤ 1 e y ≥ 0. `Universe.BlockRecords.packing_bound` e
`Universe.BlockRecords.universal_upper` limitano i frammenti disgiunti, e
`Universe.BlockRecords.spectrum` dà per ogni 1 ≤ r ≤ m una partizione in r
blocchi con esattamente r frammenti disgiunti che contengono un blocco.
`Universe.BlockRecords.hidden_pair` e `Universe.BlockRecords.blind` sono
l'identità di accoppiamento che rende uguali le tracce parziali.
[BlockStates.lean](../Universe/BlockStates.lean) lavora sullo stato. L'ampiezza
di una configurazione è a se tutti i blocchi sono pari, b se sono tutti
dispari, e l'elemento della matrice ridotta è la somma su tutte le parole
nascoste. `Universe.BlockStates.reduced_blind` dice che, se manca un bit in
ogni blocco, la matrice ridotta è la stessa nei due rami, fuori diagonale
compresa. `Universe.BlockStates.blind_error` dice che ogni peso M sulle
configurazioni visibili risponde allo stesso modo nei due rami: i due errori
sommano alla traccia, quindi l'errore è 1/2. `Universe.BlockStates.full_block_reads_layout`
è il lato positivo: un blocco tutto visibile divide la massa in a² e b²,
anche quando altri blocchi sono del tutto nascosti. Se il blocco non ha
bit visibili lo scambio delle parità avviene nella somma sulle assegnazioni
nascoste; altrimenti si inverte il primo bit visibile. `validLayout`
esclude blocchi fisici vuoti e richiede una parola visibile per ogni blocco
(eventualmente la parola vuota). `full_block_mass_layout` somma le masse
accoppiate su una lista di configurazioni.
Le ampiezze in Lean sono razionali e non normalizzate; il fattore comune è
2^(m−r).

## Ogni effetto, e la soglia come taglio

[BlockEffects.lean](../Universe/BlockEffects.lean) chiude il passaggio a un
effetto generico. Un effetto sul frammento è un peso M sulle configurazioni
visibili la cui forma quadratica sta fra zero e la norma su ogni vettore
razionale (`Universe.BlockEffects.Effect`); non si chiede nulla agli elementi.
Siano E e O le matrici ridotte dei rami (1,0) e (0,1). Sono matrici di Gram,
quindi ogni effetto risponde fra zero e la traccia
(`Universe.BlockEffects.response_bounds`). Per ogni disposizione, anche fuori
diagonale, la differenza dei due rami è (a²−b²)(E−O)
(`Universe.BlockEffects.entry_diff`): i termini incrociati in ab si cancellano.
Con `Universe.BlockEffects.trace_split` segue il limite

`Universe.BlockEffects.every_effect`: per ogni effetto, ogni disposizione e
ogni lista di configurazioni, la somma dei due errori è almeno b²(tr E + tr O).

Non compaiono più le ipotesi x ≤ 1 e y ≥ 0 di `Universe.BlockRecords.optimal`:
sono conseguenze. Se un blocco è tutto visibile, la lettura della sua parità è
un effetto e raggiunge il limite con uguaglianza
(`Universe.BlockEffects.parity_effect`, `Universe.BlockEffects.parity_attains`).
Sull'elenco completo delle configurazioni visibili le due masse coincidono,
tr E = tr O = T ≥ 1 (`Universe.BlockEffects.trace_symmetric`,
`Universe.BlockEffects.mass_pos`), la massa totale è (a²+b²)T e

`Universe.BlockEffects.whole_block`: ogni effetto ha somma degli errori almeno
2b²T e la parità del blocco la raggiunge.

`Universe.BlockEffects.blind_fragment` è il caso cieco: ogni peso sbaglia la
massa intera. I due casi esauriscono le disposizioni
(`Universe.BlockEffects.layout_dichotomy`), e
`Universe.BlockEffects.optimal_reading` li riunisce: per ogni disposizione
fisica la lettura ottima di un frammento, contro ogni effetto, è quella già
esibita. Vale per blocchi di ogni dimensione, con a e b razionali non
necessariamente normalizzati e b² ≤ a². Le matrici ridotte sono reali e
simmetriche, quindi di un effetto hermitiano su ℚ(i) conta solo la parte
reale, che è un effetto (`Universe.BlockEffects.complex_effect`).

Per due stati qualunque il limite non usa la base E,O.
`Universe.BlockEffects.two_state_bound` prende due stati di norme quadre ν, ν′
e prodotto interno g in dimensione qualunque e, di un effetto, solo la
compressione ai due stati: p = ⟨u,Eu⟩, q = ⟨v,Ev⟩, f = ⟨u,Ev⟩, con l'ipotesi
0 ≤ E ≤ 1 sulle combinazioni su + tv. Conclude
(pν′ − qν)² ≤ νν′(νν′ − |g|²), che per vettori unitari è (p−q)² ≤ 1 − V²:
il quadrato del limite di Helstrom, senza radici. Un errore ε ≤ 1/2 è quindi
possibile solo se V² ≤ 4ε(1−ε). È la riga ε < e della tabella, per ogni
coppia di stati e ogni frammento, anche quando e è irrazionale.

La soglia è un taglio dei razionali. Su un qubit, con vettori di Bloch r e r′,
`Universe.BlockEffects.qubit_cut` dice che un guadagno razionale t ≥ 0 è
raggiunto da qualche effetto esattamente quando 4t² ≤ |r−r′|²; l'effetto
(1 + (2t/|r−r′|²)(r−r′)·σ)/2 è razionale e ha guadagno t. Per stati puri
`Universe.BlockEffects.threshold_cut` è la forma in ε: l'errore ε ≤ 1/2 è
raggiunto esattamente quando V² ≤ 4ε(1−ε). Il taglio ha un massimo esattamente
quando |r−r′|² è un quadrato razionale (`Universe.BlockEffects.maximum_iff`);
altrimenti ogni effetto si può migliorare. Per |0⟩ e |+⟩ si ha V² = 1/2 e
e = (1 − √(1/2))/2 ≈ 0,1464: l'errore 3/20 è raggiunto, 7/50 no, e nessun
effetto raggiunge la soglia (`Universe.BlockEffects.irrational_point`).
Per i blocchi `Universe.BlockEffects.block_threshold` e
`Universe.BlockEffects.block_cut` danno la stessa forma: un frammento con un
blocco intero raggiunge ε ≤ 1/2 esattamente quando b² ≤ ε(a²+b²), cioè
V² ≤ 4ε(1−ε) con V = 2ab/(a²+b²). Con a e b razionali questa soglia è sempre
razionale: nella famiglia a blocchi su ℚ le soglie irrazionali non compaiono.
I punti di regressione sono `Universe.BlockEffects.single_block_point`
(blocchi (2,2,1), ultimo blocco: massa 4, somma degli errori 72/25, errore
9/25) e `Universe.BlockEffects.blind_point`.

## Il conteggio come enunciato unico

[RedundancyCount.lean](../Universe/RedundancyCount.lean) compone i due moduli
precedenti. I qubit sono gli indici da 0 a m−1, divisi in blocchi contigui di
lunghezze `ns`. Un frammento è una maschera sugli indici
(`Universe.RedundancyCount.Mask`), cioè un predicato di
`Universe.BlockRecords` (`Universe.RedundancyCount.on`).
`Universe.RedundancyCount.cut` taglia la maschera nei blocchi;
`Universe.RedundancyCount.hidden` e `Universe.RedundancyCount.visible` contano
i bit nascosti e visibili di ogni blocco e sono la disposizione di
`Universe.BlockEffects`. La matrice ridotta del frammento è scritta con ogni
bit al suo posto: `Universe.RedundancyCount.weave` ricompone la parola di un
blocco dai bit visibili e da quelli nascosti, ogni parola del blocco si
ottiene così (`Universe.RedundancyCount.weave_pick`), e
`Universe.RedundancyCount.reduced` somma sulle parole nascoste.
`Universe.RedundancyCount.reduced_entry` è il ponte: coincide con
`Universe.BlockStates.entry`, perché l'ampiezza dipende solo dalle parità.
Un blocco non ha bit nascosti esattamente quando il frammento lo contiene
(`Universe.RedundancyCount.full_iff`).

Un frammento legge a errore ε (`Universe.RedundancyCount.Reads`) se qualche
effetto sulle sue configurazioni ha somma degli errori al più 2ε volte la
massa. Con blocchi non vuoti, b² ≤ a² e a² + b² > 0:

- `Universe.RedundancyCount.reads_iff`: per ε < 1/2 il frammento legge
  esattamente quando b² ≤ ε(a²+b²) e contiene un blocco intero. Se manca un
  bit in ogni blocco nessun effetto scende sotto 1/2;
- `Universe.RedundancyCount.below_threshold`: se ε(a²+b²) < b² nessun
  frammento legge, nemmeno l'intero ambiente;
- `Universe.RedundancyCount.reads_half`: per ε ≥ 1/2 ogni frammento legge,
  senza ipotesi.

Una famiglia (`Universe.RedundancyCount.Family`) è una lista di frammenti a
due a due disgiunti, ciascuno con almeno un qubit e ciascuno che legge a
errore ε. `Universe.RedundancyCount.Count` dice che una famiglia ha r membri
e nessuna ne ha di più; il valore è unico
(`Universe.RedundancyCount.count_unique`). Il teorema è

`Universe.RedundancyCount.redundancy_count`: R(ε) = 0 se ε(a²+b²) < b²;
R(ε) = numero dei blocchi se b² ≤ ε(a²+b²), ε < 1/2 e a²+b² > 0;
R(ε) = m se ε ≥ 1/2.

I tre casi sono le tre righe della tabella per la famiglia a blocchi su ℚ,
con la soglia e = b²/(a²+b²) inclusa nel secondo. Il limite superiore del caso
centrale è `Universe.BlockRecords.packing_bound` applicato ai frammenti che
leggono; quello dell'ultimo è `Universe.BlockRecords.universal_upper`. Per
a² = b² la soglia è 1/2 e il caso centrale è vuoto.
`Universe.RedundancyCount.count_point` è l'esempio (2,2,1) con (4/5, 3/5):
R(8/25) = 0, R(9/25) = 3, R(1/2) = 5. Leggere vuol dire raggiungere l'errore
con un effetto: su ℚ l'ottimo dei blocchi è raggiunto, quindi coincide con
l'estremo inferiore.

## Due stati puri in dimensione qualunque

Per due vettori u, v di ℚ(i)ⁿ, con ν = ⟨u,u⟩, ν′ = ⟨v,v⟩ e g = ⟨u,v⟩, un
effetto è una matrice hermitiana E con 0 ≤ ⟨z,Ez⟩ ≤ ⟨z,z⟩
(`Universe.EffectsDimension.Valid`). Sul piano di u e v la forma di E è la
forma della sua compressione (`Universe.RedundancyCount.quad_comb`) e la norma
è la forma della matrice di Gram (`Universe.RedundancyCount.norm_comb`): è la
sesquilinearità che mancava. Segue

`Universe.RedundancyCount.two_state_upper`: per ogni effetto
(pν′ − qν)² ≤ νν′(νν′ − |g|²), con p = ⟨u,Eu⟩ e q = ⟨v,Ev⟩.

Il verso opposto non richiede una base ortonormale razionale del piano.
L'effetto I/2 + μ(ν′|u⟩⟨u| − ν|v⟩⟨v|) (`Universe.RedundancyCount.helstrom`) è
razionale per ogni μ razionale. È un effetto quando 4μ²νν′(νν′ − |g|²) ≤ 1
(`Universe.RedundancyCount.helstrom_valid`): per un vettore z la differenza
ν′|⟨u,z⟩|² − ν|⟨v,z⟩|² è limitata dallo stesso limite a due stati applicato
al raggio di z (`Universe.RedundancyCount.ray_gap`). Il suo guadagno è
2μνν′(νν′ − |g|²) (`Universe.RedundancyCount.helstrom_gain`). Quindi

`Universe.RedundancyCount.two_state_cut`: per t ≥ 0 razionale e vettori non
nulli, qualche effetto ha guadagno normalizzato almeno t esattamente quando
t²νν′ ≤ νν′ − |g|², cioè t² ≤ 1 − V².

`Universe.RedundancyCount.two_state_threshold` è la forma in ε: l'errore
ε ≤ 1/2 è raggiunto esattamente quando |g|² ≤ 4ε(1−ε)νν′.
`Universe.RedundancyCount.two_state_maximum` dice che il taglio ha un massimo
esattamente quando νν′(νν′ − |g|²) è un quadrato razionale. Su due qubit, per
|00⟩ contro |00⟩ + |11⟩ si ha V² = 1/2: l'errore 3/20 è raggiunto, 7/50 no, e
nessun effetto raggiunge la soglia (`Universe.RedundancyCount.bell_point`).
Vale in ogni dimensione, quindi per m qubit con n = 2^m, e per vettori non
normalizzati. `Universe.BlockEffects.qubit_cut` resta più generale su un
qubit, dove copre anche gli stati misti.

## Ampiezze date dai quadrati

[RedundancySquares.lean](../Universe/RedundancySquares.lean) toglie l'ipotesi
che a e b siano razionali. La famiglia è la stessa, che per blocchi uguali è
l'esempio del codice di Shor di Riedel citato in fondo; cambia solo il dominio
delle ampiezze. L'ipotesi di rappresentazione è scritta
nell'enunciato: le ampiezze entrano solo attraverso A = a² e B = b², razionali
con 0 ≤ B ≤ A, e attraverso il prodotto c = ab, che resta un simbolo. Nessuno
dei tre è richiesto essere il quadrato o il prodotto di razionali. La matrice
ridotta di un frammento è A·E + B·O + c·X, dove E e O sono le matrici dei rami
(1,0) e (0,1) e X è il termine misto (`Universe.RedundancySquares.reducedSq`);
per a e b razionali è la matrice ridotta
(`Universe.RedundancySquares.reduced_squares`). Lo scambio dei rami scambia A
e B e lascia c.

Il simbolo c non entra nella massa, perché X non ha diagonale
(`Universe.RedundancySquares.cross_mass`,
`Universe.RedundancySquares.symbolic_mass`), né nella somma dei due errori di
un peso (`Universe.RedundancySquares.symbolic_error`), per ogni peso e ogni
valore di c. La somma degli errori è la funzione
`Universe.RedundancySquares.errorSq` dei soli quadrati: A volte la somma degli
errori del ramo (1,0) più B volte quella del ramo (0,1). Su ampiezze razionali
coincide con `Universe.RedundancyCount.errorOf`
(`Universe.RedundancySquares.error_squares`) e i due conteggi sono lo stesso
enunciato (`Universe.RedundancySquares.count_squares`). Il teorema è

`Universe.RedundancySquares.redundancy_count_squares`: R(ε) = 0 se
ε(A+B) < B; R(ε) = numero dei blocchi se B ≤ ε(A+B), ε < 1/2 e A+B > 0;
R(ε) = m se ε ≥ 1/2.

I tre casi poggiano su `Universe.RedundancySquares.reads_iff_sq`,
`Universe.RedundancySquares.below_threshold_sq` e
`Universe.RedundancySquares.reads_half_sq`. La prova non rifà la teoria: usa
i teoremi di `Universe.BlockEffects` nei due rami (1,0) e (0,1), dove la
lettura ottima è già nota, e la linearità in A e B. La soglia B/(A+B) è
razionale anche quando a, b e V = 2ab/(a²+b²) non lo sono.
`Universe.RedundancySquares.irrational_count_point` è l'esempio con A = 2,
B = 1 e blocchi (2,2,1): nessun razionale ha quadrato 2, V = 2√2/3, la soglia
è 1/3, R(33/100) = 0, R(1/3) = 3, R(1/2) = 5.

Due limiti restano. Lean dimostra l'indipendenza da c per ogni c razionale.
Che valga per c = √(AB) irrazionale segue dal fatto che è un'identità lineare
in c a coefficienti razionali, ma i reali non sono nel nucleo e questo passo è
in prosa. Gli effetti sono pesi razionali: per pesi reali lo stesso limite
inferiore vale per continuità, perché la somma degli errori è lineare nel
peso, e l'ottimo è comunque raggiunto da un peso razionale, la parità del
blocco. Nemmeno questo è formalizzato. [I test](../tests/test_redundancy_squares.py)
coprono il primo passo con un calcolo indipendente: le ampiezze sono elementi
dell'anello ℚ[a,b]/(a²−A, b²−B), di cui ogni coppia reale con quei quadrati è
immagine omomorfa, lo stato è un vettore su tutte le parole e le matrici
ridotte sono tracce parziali. La differenza delle due matrici ridotte risulta
razionale, l'errore ottimo di ogni frammento è certificato dallo stesso
proiettore dei test razionali e il conteggio è il massimo su tutte le
maschere, per ogni composizione di m da 1 a 4 e cinque coppie (A,B), fra cui
(2,1) e (3,2). [Il codice](../universe/redundancy_squares.py) è esatto.

## Frammenti di due stati qualunque e stati misti

[MixedCut.lean](../Universe/MixedCut.lean) contiene due risultati parziali e
un controesempio. Il limite è quello di Helstrom e il caso che commuta è la
variazione totale classica: non c'è nulla di nuovo oltre alla forma senza
radici e alla prova nel nucleo.

Frammenti. Un vettore di un sistema composto è dato dalle sue fette: per ogni
parola h della parte esclusa, il vettore u_h del frammento. La matrice
ridotta è Σ_h |u_h⟩⟨u_h| e un effetto E sul frammento risponde
Σ_h ⟨u_h, E u_h⟩ (`Universe.MixedCut.respU`). È l'ipotesi di
rappresentazione: lo stato ridotto è misto ed è dato da un insieme di
vettori. Due stati sono una lista di coppie di fette
(`Universe.MixedCut.Slices`).

`Universe.MixedCut.fragment_upper`: ogni effetto sul frammento soddisfa
(pν′ − qν)² ≤ νν′(νν′ − |g|²), dove g = Σ_h ⟨u_h, v_h⟩ è il prodotto interno
dei due stati globali.

È l'estensione con l'identità che mancava, senza indici tensoriali: la forma
di una somma è la somma delle forme (`Universe.MixedCut.form2_sum`) e il
limite è `Universe.BlockEffects.two_state_bound`.
`Universe.MixedCut.fragment_necessary` e `Universe.MixedCut.fragment_threshold`
sono le forme con il guadagno e con l'errore: un errore ε ≤ 1/2 raggiunto da
un frammento richiede V² ≤ 4ε(1−ε), con V la visibilità globale. La condizione
è solo necessaria. `Universe.MixedCut.blind_pair`: su due qubit gli stati
|00⟩+|11⟩ e |10⟩+|01⟩ sono ortogonali, quindi il limite ammette una lettura
perfetta, ma le matrici ridotte di un qubit coincidono e nessun effetto
guadagna nulla. È il frammento cieco dei blocchi in piccolo.

Stati che commutano. Per due matrici diagonali di diagonali p e q in
dimensione qualunque (`Universe.MixedCut.diag`), con
`Universe.MixedCut.tv` uguale a Σ_i (p_i − q_i)⁺:

`Universe.MixedCut.diagonal_cut`: un razionale t è una differenza
raggiungibile delle due risposte esattamente quando t ≤ Σ_i (p_i − q_i)⁺.

Il limite superiore vale contro ogni effetto hermitiano, non solo diagonale
(`Universe.MixedCut.diagonal_upper`): la risposta su uno stato diagonale vede
solo la diagonale dell'effetto (`Universe.MixedCut.tr_diag`), che sta fra zero
e uno (`Universe.MixedCut.diag_entry`). Il proiettore diagonale sugli indici
con p_i ≥ q_i lo raggiunge (`Universe.MixedCut.diagonal_attained`). Il
massimo è quindi razionale e sempre raggiunto
(`Universe.MixedCut.diagonal_maximum`): per stati che commutano estremo
superiore e massimo coincidono, a differenza di due stati puri, dove serve un
quadrato razionale. `Universe.MixedCut.diagonal_threshold` è la forma in ε
per stati di uguale massa.

`Universe.MixedCut.mixed_point` unisce le due parti in dimensione tre. Per
diag(1,1,0) e diag(0,1,1), di massa due, le fette (e₀,e₂) e (e₁,e₁) sono due
stati globali con queste matrici ridotte e prodotto interno 1. Il limite a due
stati ammette il guadagno normalizzato 3/4, perché (3/4)² ≤ 1 − 1/4. Nessun
effetto lo raggiunge: il taglio è la variazione totale, il massimo è 1/2 ed è
raggiunto. Il limite attraverso il prodotto interno non è il taglio degli
stati misti, nemmeno quando commutano.

[I test](../tests/test_mixed_cut.py) confrontano le fette con il calcolo
globale, dove l'effetto è esteso con l'identità su n·k parole e la matrice
ridotta è la somma dei proiettori, su vettori ed effetti casuali; per gli
stati diagonali confrontano il taglio con il massimo su tutti i proiettori
diagonali e con effetti hermitiani casuali. [Il codice](../universe/mixed_cut.py)
è esatto.

## Stati misti che non commutano

[SpectralCut.lean](../Universe/SpectralCut.lean) tratta due stati misti
qualunque in dimensione qualunque. L'ottimo è la somma degli autovalori
positivi di ρ − σ, radici di un polinomio caratteristico di grado n, e in
generale non è razionale. Sono dimostrati il taglio esatto quando la
differenza ha una decomposizione spettrale razionale, due limiti razionali
certificati quando non ce l'ha, e un esempio in cui i due limiti si
avvicinano senza incontrarsi. La dualità usata è quella debole della
programmazione semidefinita per il limite di Helstrom; non c'è nulla di nuovo
oltre alla forma senza radici e alla prova nel nucleo.

Rappresentazione. Un operatore hermitiano è una lista di pesi reali e vettori
di ℚ(i)ⁿ, Σ c|u⟩⟨u| con i vettori non normalizzati
(`Universe.SpectralCut.Ens`, `Universe.SpectralCut.op`). La sua risposta a un
effetto E è Σ c⟨u, E u⟩ (`Universe.SpectralCut.resp`), cioè Tr(E Σ c|u⟩⟨u|)
(`Universe.SpectralCut.resp_tr`). Una lista rappresenta il guadagno g di due
stati quando g(E) è la sua risposta per ogni E
(`Universe.SpectralCut.Splits`). Vale per due matrici con ρ = σ + Σ c|u⟩⟨u|
elemento per elemento (`Universe.SpectralCut.splits_matrix`), per due stati
dati come liste (`Universe.SpectralCut.splits_pair`), per le fette di un
frammento (`Universe.SpectralCut.slices_splits`) e per due stati diagonali
(`Universe.SpectralCut.diag_splits`). Due liste con la stessa matrice
rappresentano lo stesso guadagno (`Universe.SpectralCut.splits_of_op`).

Limite superiore. `Universe.SpectralCut.certificate_upper`: ogni effetto
guadagna al più Σ c⁺⟨u, u⟩ (`Universe.SpectralCut.bound`), per vettori
qualunque.

La lista è un certificato duale: A = Σ c⁺|u⟩⟨u| è positivo, domina la
differenza, e la sua traccia è il limite. La prova usa solo
0 ≤ ⟨u, E u⟩ ≤ ⟨u, u⟩ termine per termine. Ogni effetto dà un limite
inferiore, e i due racchiudono il taglio
(`Universe.SpectralCut.cut_bracket`).

Taglio esatto. Se i vettori sono non nulli e ortogonali a due a due
(`Universe.SpectralCut.Orth`), la lista è una decomposizione spettrale
razionale con autovalori c⟨u, u⟩ e proiettori razionali |u⟩⟨u|/⟨u, u⟩.

`Universe.SpectralCut.spectral_cut`: un razionale t è un guadagno
raggiungibile esattamente quando t ≤ Σ λ⁺, la somma degli autovalori
positivi.

Il proiettore sugli autovettori di autovalore non negativo
(`Universe.SpectralCut.accept`) è razionale. È un effetto per la
disuguaglianza di Bessel, dimostrata nel nucleo togliendo a un vettore la sua
componente lungo ciascun autovettore (`Universe.SpectralCut.bessel`,
`Universe.SpectralCut.residual_norm`, `Universe.SpectralCut.accept_valid`), e
raggiunge il certificato (`Universe.SpectralCut.accept_resp`). Il massimo è
quindi razionale e raggiunto, e il limite inferiore di questo effetto coincide
con il limite superiore del certificato
(`Universe.SpectralCut.spectral_maximum`). Che `accept` sia idempotente è verificato
solo dai test; Lean dimostra che è un effetto. Un proiettore razionale di rango
maggiore di uno si scrive con una base ortogonale razionale della sua
immagine; questo passaggio è in prosa. Il caso che commuta è un corollario:
`Universe.SpectralCut.commuting_cut` ridimostra
`Universe.MixedCut.diagonal_cut` con la lista dei livelli
(`Universe.SpectralCut.levels`, `Universe.SpectralCut.levels_orth`,
`Universe.SpectralCut.levels_bound`).

Frammenti. Gli stati ridotti di un frammento sono le liste delle fette, con
peso 1 e −1 (`Universe.SpectralCut.signed`).
`Universe.SpectralCut.fragment_spectral_cut`: se una lista ortogonale ha la
matrice della differenza dei due stati ridotti, il taglio del frammento è la
somma dei suoi autovalori positivi. Il guadagno è la differenza non normalizzata
delle risposte, e non c'è un esempio in Lean. La lista delle fette da sola è un
certificato, ma il suo limite è la massa del primo stato.

`Universe.SpectralCut.rational_point`: in dimensione tre,
ρ = |e₀+e₁⟩⟨e₀+e₁| + |e₀⟩⟨e₀| + |e₂⟩⟨e₂| e
τ = |e₀−e₁⟩⟨e₀−e₁| + |e₀⟩⟨e₀| + |e₂⟩⟨e₂| hanno rango pieno e traccia 4 e non
commutano. La differenza ha autovettori razionali e₀ ± e₁ con autovalori ±2:
il taglio è t ≤ 2 e il massimo è raggiunto da un proiettore razionale. Rango,
traccia e commutatore sono verificati dai test, non in Lean.

Senza decomposizione razionale. Con σ = 2|e₁⟩⟨e₁| + |e₀⟩⟨e₀| + |e₂⟩⟨e₂|, anche
di rango pieno e traccia 4, la differenza ρ − σ ha autovalori ±√2 e 0
(`Universe.SpectralCut.rho`, `Universe.SpectralCut.sigma`); anche qui rango, traccia e
autovalori sono verificati dai test, non in Lean.

- `Universe.SpectralCut.root_two_cut`: un razionale t è un guadagno
  raggiungibile esattamente quando t ≤ 0 oppure t² ≤ 2. Il guadagno è quello
  dei due stati puri e₀+e₁ ed e₁, di norme 2 e 1
  (`Universe.SpectralCut.gain_two_state`), e il taglio segue da
  `Universe.RedundancyCount.two_state_cut`.
- `Universe.SpectralCut.root_two_no_maximum`: nessun effetto razionale è
  ottimo. Da un guadagno g si passa a (2g+2)/(g+2), che è maggiore e ha
  ancora quadrato sotto 2, perché g² ≠ 2
  (`Universe.VisibilityCut.irrational`).
- `Universe.SpectralCut.root_two_no_spectral`: nessuna lista ortogonale
  razionale rappresenta la differenza, altrimenti il massimo sarebbe
  raggiunto.
- `Universe.SpectralCut.root_two_certificates`: per ogni razionale t > 0 con
  t² ≥ 2 c'è un certificato razionale di limite al più t, e per ogni t con
  t² ≤ 2 un effetto razionale di guadagno almeno t.
- `Universe.SpectralCut.root_two_never_meet`: nessun certificato razionale ha
  un limite raggiunto da un effetto razionale, altrimenti quell'effetto
  sarebbe un massimo (`Universe.SpectralCut.certificate_upper`).

I certificati sono espliciti (`Universe.SpectralCut.cert`,
`Universe.SpectralCut.cert_splits`, `Universe.SpectralCut.cert_bound`). Con D
la differenza e c > 0 razionale, D = ((D+c)² − (D−c)²)/(4c): le colonne di
D+c con peso 1/(4c) e quelle di D−c con peso −1/(4c), nel piano e₀, e₁, sono una lista che
rappresenta D, e il suo limite è 1/c + c/2. Le terze colonne, ±c·e₂, si cancellano nella
matrice e sono omesse: incluse, aggiungerebbero c/4 al limite. Il limite 1/c + c/2 che scende a √2 per c → √2. I due
limiti certificati si chiudono su √2 e non si incontrano
(`Universe.SpectralCut.root_two_never_meet`): con c = 577/408 e
l'effetto di guadagno 1393/985 la distanza è sotto 10⁻⁵.

Che i certificati razionali scendano fino all'estremo superiore per ogni
coppia di stati razionali non è dimostrato: qui è dimostrato per questa
coppia. In generale servirebbe approssimare con razionali la parte positiva
di ρ − σ, cioè un argomento di densità sugli autovettori, che il nucleo non
ha.

[I test](../tests/test_spectral_cut.py) costruiscono famiglie ortogonali con
Gram-Schmidt razionale senza normalizzare, controllano l'equazione agli
autovalori, confrontano il limite con l'enumerazione di tutti i proiettori
spettrali e con effetti casuali, e decidono la validità degli effetti con
l'eliminazione di [effects_dimension.py](../universe/effects_dimension.py),
che il modulo non usa. Per la coppia senza decomposizione verificano che
D³ = 2D, il guadagno contro quello dei due stati puri, e i certificati per
cinque valori di c; il guadagno, calcolato dal prodotto delle matrici, ha
quadrato minore di 2 su 568 proiettori razionali su rette e piani di vettori a
entrate intere piccole e su quattrocento effetti casuali, il che non dimostra
nulla sugli altri. [Il codice](../universe/spectral_cut.py) è esatto.

Resta in prosa o non dimostrato:

- il conteggio con ampiezze irrazionali sui reali. Lean lo enuncia attraverso
  i quadrati razionali, con il prodotto ab come simbolo e pesi razionali; il
  passaggio ai reali è descritto sopra e non è formalizzato. Quadrati
  irrazionali non sono trattati. L'ostruzione è concreta: con A o B
  irrazionali gli elementi della matrice ridotta A·E + B·O + c·X e la soglia
  B/(A+B) stanno in un campo ordinato più grande di ℚ, mentre somme,
  disuguaglianze ed effetti del nucleo sono scritti su `Rat` e il nucleo non
  ha un'interfaccia di campo ordinato su cui ridimostrarli. Un enunciato con
  A e B racchiusi fra razionali direbbe solo che il conteggio razionale è lo
  stesso ai due estremi; non riguarderebbe il modello irrazionale e non è
  stato scritto;
- il taglio per due stati misti che non commutano quando la differenza non ha
  una decomposizione spettrale razionale. Per la coppia della sezione
  precedente il taglio è dimostrato; in generale sono dimostrati solo i due
  limiti certificati, e non che si chiudano. Per n = 2 c'è un solo radicale
  quadratico e il taglio è `Universe.BlockEffects.qubit_cut`. Manca una
  decisione del segno delle radici del polinomio caratteristico, oppure
  l'assenza di scarto di dualità sui razionali;
- il taglio locale esatto di un frammento proprio di due stati puri qualunque.
  È lo stesso problema, perché gli stati ridotti sono misti qualunque. Sono
  dimostrati il limite necessario `Universe.MixedCut.fragment_upper`, il
  fatto che non è sufficiente, il taglio esatto con una decomposizione
  spettrale razionale (`Universe.SpectralCut.fragment_spectral_cut`) e i due
  limiti certificati senza di essa. Per la famiglia a blocchi il caso locale è
  chiuso da `Universe.RedundancyCount.reads_iff`;
- il legame fra le fette e gli indici tensoriali: che Σ_h ⟨u_h, E u_h⟩ sia la
  risposta dell'effetto esteso con l'identità è la definizione di traccia
  parziale ed è verificato solo dai test;
- il cambio di base da u+v e u−v e l'uguaglianza delle due invarianti (2ab e
  I = 1−V²) al variare di r, verificate solo dai test;
- la tabella iniziale al variare di tutte le coppie di stati con m e V
  fissati. Lean dimostra i valori realizzati dalla famiglia a blocchi e i
  limiti universali; non l'enunciato sui reali.

[I test](../tests/test_redundancy_count.py) non usano la disposizione: lo
stato è un vettore su tutte le parole, le matrici ridotte sono tracce
parziali con ogni bit al suo indice, e l'errore ottimo di ogni frammento è
certificato da un proiettore che commuta con la differenza delle due matrici
ridotte e la separa in parte positiva e negativa. Il conteggio è il massimo
per enumerazione su tutte le maschere, per ogni composizione di m da 1 a 4,
quattro coppie di ampiezze ed errori sul bordo (soglia, soglia ± 10⁻⁶, 1/2,
1/2 − 10⁻⁶), con copie contro parità e blocchi disuguali a m = 5.
[Il codice](../universe/redundancy_count.py) è esatto.

[I test](../tests/test_block_effects.py) confrontano i limiti con effetti
razionali casuali su undici disposizioni e quattro coppie di ampiezze, e il
taglio con vettori di Bloch casuali; [il codice](../universe/block_effects.py)
è esatto.

[I test](../tests/test_block_records.py) verificano le 31 composizioni ordinate
per m da 1 a 5 con (1,0) e (4/5,3/5). Calcolano le matrici ridotte esatte,
l'errore della lettura computazionale e il massimo disgiunto per enumerazione.
[Il codice](../universe/block_records.py) usa razionali di Gauss e ha
costo esponenziale. La prova in questa nota comprende anche ampiezze reali.

Il problema della ridondanza è precedente a questa costruzione, si vedano
[Blume-Kohout e Zurek](https://arxiv.org/abs/quant-ph/0408147) e
[Riedel](https://arxiv.org/abs/1608.05377). Il singolo blocco è legato
agli [stati GHZ generalizzati](https://arxiv.org/abs/0707.4428).
La famiglia non è nuova. Una porta di Hadamard su ogni qubit porta lo
stato a blocchi in a[|0…0⟩+|1…1⟩]^⊗r + b[|0…0⟩−|1…1⟩]^⊗r, che per blocchi
uguali è lo stato del codice di Shor dell'Eq. (8) e dell'Appendice C di
Riedel, dove si conta un record per blocco
([test](../tests/test_redundancy_count.py), `test_hadamard_gives_ghz_blocks`).
Non abbiamo trovato altrove il conteggio con soglia d'errore, contro ogni
effetto e con blocchi disuguali: si veda la
[ricerca bibliografica](../papers/prior-art-redundancy.md).
La soglia qui riguarda l'errore binario, senza vincoli geometrici,
dinamici o di non disturbo. Non si rivendica priorità scientifica.

Con più qubit per osservatore si può classificare anche [quali gruppi leggono il ramo](accesso-registri.md).

Per il confronto binario di due stati misti ridotti si vedano i [limiti razionali per una misura congiunta](effect-bracket.md).
