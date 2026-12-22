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

Resta in prosa l'enunciato a V qualunque, perché e è in generale
irrazionale, e il passaggio dal limite `optimal` a un effetto generico:
che i suoi elementi diagonali soddisfino x ≤ 1 e y ≥ 0. Anche il conteggio
R(ε) = r non è un enunciato unico in Lean: `spectrum` conta i frammenti che
contengono un blocco, e il legame con l'errore passa da `reduced_blind` e
`full_block_reads`, non composti.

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
