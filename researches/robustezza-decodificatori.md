# Dai decodificatori imperfetti ai campioni di fase

## Ipotesi e quantità distinte

Due rami a prior uguali hanno leggi congiunte normalizzate P,Q su un
insieme finito di esiti dei registri superstiti. Le masse sono non
negative; le correlazioni sono arbitrarie. Un decodificatore binario
d(x) identifica il ramo, con errore medio

`e_d = (Σ_{d(x)=1} P(x) + Σ_{d(x)=0} Q(x))/2`.

L'errore di Bayes e_B è il minimo di e_d sui decodificatori. Non è
l'errore ε di discriminazione di due fasi. V è il modulo del guadagno
d'interferenza compatibile con i registri immutabili che rimangono
inaccessibili alla procedura di recupero. Si suppone che i contributi
complessi G(x) soddisfino |G(x)|² ≤ P(x)Q(x), e V = |ΣG(x)|.
Non si assume che il guadagno massimo sia effettivamente ottenibile
con le porte disponibili.

## Teorema

Per l'informazione triangolare I della
[nota precedente](informazione-osservatori.md),

`(1−2e_d)² ≤ I(P,Q)`, quindi `V² ≤ 1−I ≤ 4e_d(1−e_d)`.

Per provarlo, siano s=P+Q e b=(P−Q)/(P+Q), con b=0 quando s=0.
Sia σ(x)=+1 se d(x)=0, −1 altrimenti. Allora
Σ sσb = 2(1−2e_d), Σ s = 2 e Σ sb² = 2I.
Cauchy–Schwarz pesata dà il primo limite, e la complementarità
`Universe.ObserverInformation.visibility_information` dà il secondo.
Se sappiamo soltanto e_d ≤ δ ≤ 1/2, la monotonia di 4δ(1−δ) permette
di usare V² ≤ T=4δ(1−δ). Il limite vale per qualsiasi decodificatore
comune, anche quello ottenuto da un singolo frammento di un registro
congiunto. Un decodificatore peggiore del caso può essere invertito,
ma un semplice limite superiore sul suo errore oltre 1/2 non basta.

Per e_B, 1−2e_B è la distanza di variazione totale. La disuguaglianza
sull'affinità B = Σ√(PQ) è anche una conseguenza della relazione
classica tra affinità e variazione totale; il limite tramite I può
essere più stretto. Il contributo del progetto è il collegamento
formale, nell'identico modello razionale, con il vincolo sui campioni.

![Un decodificatore del ramo con errore e limita la visibilità a 4e(1 − e)](../papers/figures/decodificatore.svg)

## Conseguenza per l'identificabilità di fase

Siano z,w due fasi unitarie, n copie fresche, guadagno fisso g e
ε il rischio medio della decisione di fase. Le quadrature possono
dipendere dagli esiti precedenti; la scelta è comune alle due ipotesi.
Vale anche per miscele finite di strategie deterministiche con pesi
razionali indipendenti dall'ipotesi. Dal limite dei
[campioni finiti](campioni-finiti.md),

`4(1−2ε)² ≤ n · 4δ(1−δ) · |z−w|²`.

Se ε è un obiettivo ≤ 1/2, questo fornisce un numero di copie
necessario, non sufficiente; se il denominatore è zero, ogni obiettivo
strettamente sotto 1/2 è impossibile. Per esempio, con un decodificatore
congiunto certificato al massimo all'1% di errore, fasi opposte
(|z−w|²=4) e obiettivo di errore di fase del 10%, il limite lineare
richiede almeno 17 copie. Non riguarda misure collettive generali,
copie correlate o un guadagno ignoto.

## Parità con errore non nullo e marginali fissati

Si parta dalle due leggi speculari di parità disgiunta dei
[tre lettori](tre-lettori.md).
Per un errore individuale di base a, siano P0,Q0 quelle leggi.
Poniamo P=(1−δ)P0+δQ0 e Q=(1−δ)Q0+δP0. Per qualsiasi legge di partenza,
il mescolamento simmetrico ha

- errore del medesimo decoder δ+(1−2δ)a se a era il suo errore iniziale;
- informazione I(P,Q)=(1−2δ)² I(P0,Q0).

La seconda identità deriva dal fatto che P+Q=P0+Q0 e
P−Q=(1−2δ)(P0−Q0). Non richiede supporti disgiunti.

Per il decoder di parità inizialmente perfetto, e_B=e_d=δ per
0≤δ≤1/2. Le leggi sono proporzionali in ogni classe di parità:
B=2√(δ(1−δ)), quindi B²=4δ(1−δ)=1−I.
Per mantenere l'errore di ogni lettore uguale a e, scegliamo
a=(e−δ)/(1−2δ), per 0≤δ≤e≤1/2 e δ<1/2. Allora 0≤a≤1/2
e δ+(1−2δ)a=e. Nel caso δ=e=1/2 si può prendere a=0.
I lettori aggiuntivi copiano il terzo bit.

Per e=9/25, restando fissi tutti i marginali individuali:

| Errore congiunto di Bayes | B² esatto |
| ------------------------- | --------- |
| 0                         | 0         |
| 1/100                     | 99/2500   |
| 9/25                      | 576/625   |

La costruzione realizza ogni valore intermedio del maggiorante B²
sul dominio reale, non garantisce la realizzabilità di ogni valore di
V con le operazioni accessibili. Su ℚ le leggi sono esatte, mentre
√(δ(1−δ)) può non essere razionale. Quando δ(1−δ)=r² con r razionale, il teorema Lean `mixture_sharp` costruisce contributi compatibili G(x)=r(P0(x)+Q0(x)) che saturano il limite. La realizzazione generale degli stati razionali con il guadagno ottimo è un problema separato.
In particolare un mescolamento delle leggi dei rami non equivale alla
dimostrazione di una specifica dinamica rumorosa quantistica.
La nota sui [canali di rumore](canali-rumore.md) mostra che un bit flip
su un registro copia produce esattamente questo mescolamento.

Una perturbazione arbitraria delle leggi perfette in distanza di
variazione totale ≤η per ciascun ramo dà errore del decoder originale
≤η; per η≤1/2 segue lo stesso limite V²≤4η(1−η). Questo è un argomento
matematico in prosa: non è una stima dell'errore sulle porte fisiche.

## Più di tre lettori

[ParityReaders.lean](../Universe/ParityReaders.lean) estende la famiglia a n
lettori, uno per bit; il lettore i decide il ramo con il proprio bit.
`Universe.ParityReaders.mixed_family` è la parte comune, su un insieme finito
qualunque: mescolare con peso δ due leggi normalizzate a supporti disgiunti,
lette senza errore da un decodificatore congiunto, porta ogni decodificatore
di errore a all'errore δ+(1−2δ)a, il congiunto a δ, che per δ ≤ 1/2 è ottimo,
e l'informazione a (1−2δ)².

Per n dispari la legge di base del ramo l mette massa 1−2a sulla parola l…l
e ripartisce 2a in parti uguali sulle 2^(n−1) parole di parità l
(`Universe.ParityReaders.base`). Per n = 3 è la legge precedente. La parità di
tutti i bit non sbaglia (`Universe.ParityReaders.base_parity`) e ogni lettore
sbaglia con probabilità a (`Universe.ParityReaders.base_single`), perché metà
delle parole di una classe di parità ha un dato valore di un dato bit
(`Universe.ParityReaders.class_bit`).
`Universe.ParityReaders.noisy_parity_odd` e
`Universe.ParityReaders.fixed_marginal_parity_odd` sono la famiglia e la sua
forma a marginali fissati per 2k+3 lettori, con gli stessi enunciati del caso
di tre.

Per n pari la parità di tutti i bit non può fare lo stesso.
`Universe.ParityReaders.even_parity_obstruction`: se i due rami vivono su
parole di parità opposta, gli errori dei lettori, ciascuno con il proprio bit
e con polarità qualunque, sommano almeno a 1/2. L'errore medio è almeno
1/(2n) e non tutti gli errori possono essere piccoli; con due lettori la
media è almeno 1/4. La ragione è di conteggio: secondo la parità delle
polarità, o ogni parola pari discorda con esse in qualche bit, o ogni parola
dispari concorda con esse in qualche bit, e quel lettore sbaglia. Un lettore
in più che copia il primo bit (`Universe.ParityReaders.copy`,
`Universe.ParityReaders.copy_wrong`) dà invece la famiglia per 2k+4 lettori
(`Universe.ParityReaders.noisy_parity_even`), letta dalla parità degli altri
2k+3. I due casi insieme:

`Universe.ParityReaders.fixed_marginal_parity_readers`: per ogni n ≥ 3 e
0 ≤ δ ≤ e ≤ 1/2 esistono due leggi normalizzate sulle parole di n bit e un
decodificatore congiunto tali che ogni lettore sbaglia esattamente con
probabilità e, il congiunto con probabilità δ, nessun decodificatore fa
meglio e I = (1−2δ)².

Agli estremi: δ = 0 dà un decodificatore congiunto perfetto e I = 1;
δ = e = 1/2 dà I = 0. `Universe.ParityReaders.five_readers_point` è la riga
centrale della tabella, con cinque lettori: e = 9/25, δ = 1/100, I = (49/50)².

Per n pari la famiglia costruita non è simmetrica nei lettori, perché due bit
sono sempre uguali, e il decodificatore congiunto non è la parità di tutti i
bit. Quali errori individuali uguali siano compatibili con la parità di tutti
gli n bit è nella sezione seguente. I decodificatori dei lettori sono il bit o
la sua negazione; un lettore non ha altro. [I test](../tests/test_parity_readers.py) verificano
la famiglia per n da 3 a 8 su una griglia di (e, δ), con l'errore di Bayes
calcolato parola per parola come controllo indipendente e, per tre lettori,
con tutti i 256 decodificatori; l'ostruzione è verificata per enumerazione su
tutte le leggi di una griglia e tutte le polarità, per due e quattro lettori,
dove il limite è raggiunto. [Il codice](../universe/parity_readers.py) è
esatto. Leggere un bit con la parità di più registri è una costruzione
classica; non si rivendica alcuna novità.

## Numero pari di lettori e parità di tutti i bit

[EvenReaders.lean](../Universe/EvenReaders.lean) caratterizza gli errori
individuali uguali compatibili con la parità di tutti i bit quando i lettori
sono n = 2k+2. W è la massa sbagliata della parità, cioè il doppio del suo
errore δ; m è la massa sbagliata di un lettore, il doppio del suo errore e.

L'ipotesi è che la parità di tutti i bit sia un decodificatore ottimo: nessun
decodificatore ha massa sbagliata minore. Equivale a Q ≤ P sulle parole pari
e P ≤ Q sulle dispari (`Universe.EvenReaders.optimal_iff_pointwise`). Un verso
è `Universe.EvenReaders.optimal_pointwise`: si cambia la decisione su una sola
parola. Il viceversa è la regola di Bayes,
`Universe.EvenReaders.pointwise_optimal`: su ogni parola la parità paga la
minore delle due masse.

`Universe.EvenReaders.even_optimal_obstruction`: con la parità ottima, per
ogni polarità dei lettori le loro masse sbagliate sommano almeno a
1 + (n−1)W.

La prova conta, parola per parola, i lettori che sbagliano
(`Universe.EvenReaders.tally`, `Universe.EvenReaders.row_tally`). Una parola
con c discordanze dalle polarità costa P·c + Q·(n−c). Se le polarità sono
pari, su una parola pari il costo è almeno nQ, perché Q ≤ P; su una dispari è
almeno Q + (n−1)P, perché P ≤ Q e una parola dispari di lunghezza pari ha un
bit concorde. La somma dei due minoranti è 1 + (n−1)W. Con polarità dispari i
ruoli di P e Q si scambiano. La normalizzazione serve, la non negatività no.
Per W = 0 è `Universe.ParityReaders.even_parity_obstruction`.

L'ottimalità non si può togliere. Senza di essa vale solo
`Universe.EvenReaders.even_noisy_obstruction`: per due leggi qualunque le
masse sbagliate dei lettori sommano almeno a 1 − W. Con due lettori, P sulla
parola 00 e Q con massa W su 11 e (1−W)/2 su 01 e su 10, la parità sbaglia con
massa W e i lettori sommano a 1 − W, sotto 1 + W; ma la parità non è ottima,
perché decidere il primo ramo solo su 00 non sbaglia mai. Questo esempio è
verificato dai test parola per parola, per cinque valori di W; con Q di massa
W su 1…1 e (1−W)/n su ciascuna parola con un solo zero lo è anche per quattro e
sei lettori. Non è in Lean.

Il limite con la parità ottima è raggiunto con errori uguali. La prima legge
mette massa 1−λ sulla parola 0…0 e λ su 1…1 (`Universe.EvenReaders.lawP`); la
seconda è uniforme sulle n parole con un solo zero
(`Universe.EvenReaders.lawQ`, `Universe.EvenReaders.hole`). La parità di tutti
i bit non sbaglia (`Universe.EvenReaders.witness_parity`) e ogni lettore ha
massa sbagliata λ + 1/n (`Universe.EvenReaders.witness_single`). La mistura di
`Universe.ParityReaders.mixed_family` dà
`Universe.EvenReaders.noisy_parity_even_all`: per 0 ≤ δ ≤ 1/2 ogni lettore ha
massa sbagliata 2δ + (1−2δ)(λ + 1/n), la parità di tutti i bit ha massa 2δ ed
è ottima, e I = (1−2δ)².

`Universe.EvenReaders.even_parity_errors_iff`: per n = 2k+2 e 0 ≤ W ≤ 1
esistono due leggi normalizzate sulle parole di n bit, con la parità di tutti
i bit ottima di massa sbagliata W e ogni lettore, per qualche polarità, di
massa sbagliata m, esattamente quando 1 + (n−1)W ≤ nm e
1 + (n−1)W ≤ n(2−m).

In errori: δ + (1−2δ)/(2n) ≤ e ≤ 1 − δ − (1−2δ)/(2n). Il secondo limite è il
primo con tutte le polarità invertite. Per n dispari, n ≥ 3, basta δ ≤ e ≤ 1/2
(`Universe.ParityReaders.fixed_marginal_parity_odd`); per n pari lo scarto
(1−2δ)/(2n) non si può eliminare e tende a zero con n.
`Universe.EvenReaders.four_readers_point`: con quattro lettori ed errore
congiunto 1/100, l'errore individuale 53/400 è raggiunto e 13/100 no.

Non è trattato il caso in cui i lettori hanno errori diversi: è dimostrato
solo il limite sulla somma. [I test](../tests/test_even_readers.py)
verificano la famiglia per n da 2 a 8 con l'errore di Bayes calcolato parola
per parola; l'ostruzione è verificata per enumerazione su tutte le coppie di
leggi con masse multiple di 1/4 su due lettori e tutte le polarità, dove il
limite è raggiunto per ogni W della griglia, e su leggi casuali con la parità
ottima fino a sei lettori. Che il minimo errore uguale sia quello della
formula è verificato per enumerazione delle coppie di leggi invarianti per
permutazione dei bit con la parità ottima, con masse delle classi multiple di
1/12 su due lettori e di 1/6 su quattro: una ricerca finita, non una
dimostrazione. [Il codice](../universe/even_readers.py) è esatto.
Non si rivendica alcuna novità.

## Evidenze e anteriorità

Il modulo Lean `Universe.DecoderRobustness` formalizza
`decoder_information`, `decoder_visibility`, `error_ceiling`,
`readers_ceiling`, `decoder_samples`, `decoder_mixed_samples`,
`mix_normalized`, `mix_nonneg`, `mixture_wrong`,
`mixture_information`, `mixture_sharp` e un esempio razionale di saturazione del
limite su contributi compatibili a errore 1/5. La specializzazione
alla famiglia di parità a marginali fissati è
`Universe.RedundancyCount.fixed_marginal_parity`, per tre lettori: per
0 ≤ δ ≤ e ≤ 1/2 esiste un errore di base a con (1−2δ)a = e−δ tale che ogni
lettore sbaglia esattamente con probabilità e, la parità congiunta con
probabilità δ, nessun decodificatore fa meglio e I = (1−2δ)².
`Universe.RedundancyCount.noisy_parity` è la stessa famiglia con a libero e
`Universe.RedundancyCount.disjoint_information` dice che leggi normalizzate a
supporti disgiunti hanno I = 1. Per più di tre lettori si veda la sezione
precedente. La continuità sul dominio reale e l'argomento in variazione
totale restano in prosa. Il codice Python verifica esattamente leggi e
decodificatori, anche ai bordi e con errori asimmetrici; i test finiti
non sono sostituti del teorema.

- Englert (1996), [Fringe Visibility and Which-Way Information](https://doi.org/10.1103/PhysRevLett.77.2154):
  la complementarità visibilità-informazione di cammino è nota.
- Fuchs e van de Graaf (1999), [Cryptographic Distinguishability Measures](https://arxiv.org/abs/quant-ph/9712042):
  confronto tra errore di identificazione, distanza e affinità.
- Le e Olaya-Castro (2019), [Strong Quantum Darwinism and Strong Independence](https://arxiv.org/abs/1803.08936)
  e [risposta del 2021](https://arxiv.org/abs/2101.10756):
  l'oggettività richiede accesso ridondante e non perturbativo, non
  semplicemente un decoder collettivo accurato. La parità è un
  controllo di informazione congiunta, non di oggettività locale.

Nessuna rivendicazione di nuova legge fisica: l'originalità della
famiglia ad errore individuale fissato e della composizione con il
limite adattivo sui campioni resta da confrontare con la letteratura.
