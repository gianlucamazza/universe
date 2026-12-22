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

Resta in prosa:

- la costruzione con r blocchi quando e è irrazionale. Richiede ampiezze
  reali a = √(1−e), b = √e. La prova è la stessa perché ogni passaggio è
  un'identità o una disuguaglianza polinomiale in a e b, ma Lean la enuncia
  solo su ℚ;
- il conteggio R(ε) = r come enunciato unico. `Universe.BlockRecords.spectrum`
  conta i frammenti che contengono un blocco e
  `Universe.BlockEffects.optimal_reading` dà l'errore ottimo di ogni
  disposizione; i due non sono composti, perché il primo descrive i frammenti
  come predicati sugli indici e il secondo come liste di ampiezze;
- il legame fra `Universe.BlockEffects.two_state_bound` e un effetto su
  vettori in dimensione n, cioè la sesquilinearità che dà p, q e f, e
  l'estensione di un effetto del qubit al piano generato da due stati di m
  qubit. `Universe.BlockEffects.qubit_cut` è enunciato per m = 1;
- il cambio di base da u+v e u−v e l'uguaglianza delle due invarianti (2ab e
  I = 1−V²) al variare di r, verificate solo dai test.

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
La soglia qui riguarda l'errore binario, senza vincoli geometrici,
dinamici o di non disturbo. Non si rivendica priorità scientifica.

Con più qubit per osservatore si può classificare anche [quali gruppi leggono il ramo](accesso-registri.md).
