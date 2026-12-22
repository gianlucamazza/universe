# Tre lettori: il limite congiunto può annullarsi a qualunque errore individuale

Si considerino due rami equiprobabili, m lettori binari e distribuzioni
congiunte P,Q. Ogni lettore sbaglia con probabilità e in **ciascuno** dei
rami, 0 ≤ e ≤ 1/2. Le correlazioni sono libere. Chiamiamo
B = Σ √(P(x)Q(x)) il coefficiente che maggiora la visibilità V dopo il
recupero, quando questi registri rimangono inaccessibili.

La domanda riguarda il minimo del **maggiorante B²** tra leggi
compatibili, non il minimo della visibilità fisicamente ottenibile.
Una legge con B > 0 può comunque avere guadagno nullo.

## Risultato: bastano tre lettori

Per m ≥ 3 il minimo di B² è zero per ogni e ammesso. Basta la
seguente legge a tre bit; la parola nel ramo 1 è il complemento di
quella nel ramo 0.

| Parità          | Ramo 0        | Ramo 1        | Massa per parola non nulla |
| --------------- | ------------- | ------------- | -------------------------- |
| Parola costante | 000           | 111           | 1 − 3e/2                   |
| Altre parole    | 011, 101, 110 | 100, 010, 001 | e/2                        |

Le masse sono non negative e sommano a uno. In ciascun ramo esattamente
due delle tre parole non costanti sbagliano un determinato bit, quindi
la probabilità d'errore del bit è 2(e/2) = e. La parità dei tre bit
identifica sempre il ramo. I supporti sono disgiunti, perciò B = 0 e
l'[informazione congiunta](informazione-osservatori.md) I = 1.
Qualunque guadagno compatibile con queste leggi è zero. Nel modello delle
quadrature su copie fresche, l'errore medio di discriminazione di due fasi
equiprobabili è 1/2 per ogni numero di copie e ogni strategia adattiva
deterministica. Se i registri sono accessibili, la situazione può cambiare.

Per aggiungere lettori si replica il terzo bit in siti fisici distinti.
I nuovi lettori sono correlati perfettamente a quel bit. Ogni lettura
singola resta invariata e la parità dei primi tre basta. Con e > 0,
nessuna delle tre coppie originarie ha supporti disgiunti.

Questa costruzione è speculare fra i rami. Non richiede l'asimmetria
delle correlazioni che può migliorare il limite con due lettori.
Il massimo di B², invece, è 4e(1−e) per qualsiasi m ≥ 1:
raggruppando gli esiti per un singolo bit, Cauchy–Schwarz dà
B ≤ Σ_bit √(P(bit)Q(bit)) = 2√(e(1−e)).
Copie perfettamente correlate di un unico bit raggiungono il limite.
Le leggi di copie e quelle di parità hanno gli stessi marginali ma
possono produrre limiti radicalmente diversi.

Il quadro degli estremi a marginali simmetrici fissati diventa quindi:

| Numero di lettori | Minimo di B²      | Massimo di B² |
| ----------------- | ----------------- | ------------- |
| 1                 | 4e(1−e)           | 4e(1−e)       |
| 2                 | min(4e², e(1−2e)) | 4e(1−e)       |
| ≥ 3               | 0                 | 4e(1−e)       |

Il caso a due lettori deriva da `Universe.LeastJointBound.least_bound` e
dalle distribuzioni estreme di [indipendenza-lettori](indipendenza-lettori.md).
Per e = 9/25 il minimo del maggiorante passa da 63/625 su due lettori
a zero su tre, mentre il massimo rimane 576/625. Il quadro riguarda
le distribuzioni congiunte e consente correlazioni arbitrarie,
senza vincoli di preparazione locale o dinamica.

## Stati espliciti su ℚ(i)

Per e = 9/25, la massa della parola costante è 23/50,
quella di ogni altra parola ammessa 9/50. In ciascun ramo si usano
le ampiezze 6/10 + 3i/10 e 1/10 sulla parola costante, con due
distinti valori di un bit ancillare non letto. Su ciascuna delle tre altre
parole si pone (3+3i)/10. Le norme quadrate danno esattamente
23/50 e 9/50. Gli stati sono normalizzati e ortogonali.

Per ogni e razionale, una massa p/q positiva (p,q interi, q > 0)
si può realizzare con due numeri gaussiani razionali: per il
[teorema dei quattro quadrati di Lagrange](https://mathworld.wolfram.com/LagrangesFour-SquareTheorem.html),
pq = a²+b²+c²+d² per interi a,b,c,d, quindi
p/q = |(a+bi)/q|² + |(c+di)/q|². Basta un bit ancillare per
distinguere i due contributi. Per massa zero si usano due ampiezze zero.
Per e reale le radici quadrate reali delle masse bastano senza ancilla.
In Lean la costruzione è in `Universe.StateRealization.realizable_iff`, con i
testimoni in ingresso; il teorema di Lagrange vi resta un'ipotesi, come spiega la
[nota sulla realizzabilità](realizzabilita-audit.md).

[Python](../universe/triple_readers.py) realizza anche la decomposizione
a quattro quadrati mediante ricerca esaustiva, destinata a piccoli
denominatori, e materializza stati vettoriali di dimensione esponenziale.
[I test](../tests/test_triple_readers.py) verificano 2600 coppie
numeratore/denominatore (denominatori fino a 100), stati gaussiani
razionali con 3, 4 e 6 lettori, casi limite e leggi adattive esatte.
La possibilità di altri e razionali segue dal teorema aritmetico citato,
non dai test finiti.

## Portata e anteriorità

Il risultato è un'estensione del problema dei
[lettori correlati](indipendenza-lettori.md). Il punto è l'estremo
a marginali fissati: aggiungendo un terzo lettore può sparire qualunque
limite positivo inferiore sul maggiorante congiunto, anche se le leggi
sono speculari. Ciò non implica che tutti i sistemi di tre osservatori
abbiano guadagno nullo.

La codifica mediante parità è nota e connessa alla condivisione di
segreti classici. La rilevanza delle correlazioni nel
Quantum Darwinism è già discussa da
[Le e Olaya-Castro](https://arxiv.org/abs/1803.08936).
La formulazione con gli estremi a errore fissato richiede ulteriore
verifica di anteriorità. Nessuna rivendicazione di nuova fisica.

## Estensione a lettori eterogenei

Si veda [classificazione a marginali fissati](lettori-eterogenei.md):
errori distinti, miscela a errore congiunto prescritto e caso di due lettori.
