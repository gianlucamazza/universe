# Lettori binari eterogenei: classificazione a marginali fissati

## Enunciato e perimetro

Siano P e Q due leggi condizionate a rami equiprobabili su m bit. Il lettore i
ha errore simmetrico e_i in [0, 1/2], cioè P(X_i=1)=Q(X_i=0)=e_i.
Non si assume indipendenza condizionata. Definiamo B = Σ√(PQ),
D = (1/2)Σ min(P,Q) (errore congiunto di Bayes). L'informazione
triangolare I del repository è Σ(P−Q)²/(2(P+Q)), con 0/0 posto a zero.

**Teorema (m ≥ 3).** Il minimo di B² è zero; il massimo è
4e₀(1−e₀), dove e₀ è il più piccolo degli eᵢ. Inoltre per ogni δ in [0,e₀]
esistono leggi con gli stessi marginali, D=δ, B²=4δ(1−δ) e
I=(1−2δ)². Ne segue che l'intero intervallo reale di B² è realizzabile.
Per e_i e δ razionali la costruzione ha masse razionali; ciò non implica
che ogni B² razionale ammetta tale parametrizzazione razionale.

## Prova costruttiva

Per tre bit, se gli errori a,b,c soddisfano le disuguaglianze triangolari,
poniamo la massa di P su 000, 011, 101, 110 rispettivamente uguale a
1−(a+b+c)/2, (b+c−a)/2, (a+c−b)/2, (a+b−c)/2.
Se a>b+c, poniamo invece la massa su 000, 100, 110, 101 uguale
a 1−a, a−b−c, b, c. Gli altri casi dominanti si ottengono permutando
i bit. Tutte le masse sono nonnegative, assommano a uno e realizzano
i marginali. Q è la riflessione bit per bit di P; in ciascun caso il
supporto riflesso è disgiunto. Per m>3 si aggiungono bit condizionalmente
indipendenti con gli errori prescritti, mantenendo la disgiunzione.

Per il parametro δ<1/2 si applica tale costruzione agli errori
a_i=(e_i−δ)/(1−2δ), ancora in [0,1/2], ottenendo A,C disgiunte.
Le leggi P=(1−δ)A+δC e Q=δA+(1−δ)C hanno i marginali richiesti.
Poiché A C=0 punto per punto, min(P,Q)=δ(A+C),
√(PQ)=√(δ(1−δ))(A+C) e P+Q=A+C. Sommando si ottengono le tre
identità dichiarate. Per δ=1/2 tutti gli e_i sono 1/2: basta A,C
concentrate su parole complementari.

Per qualunque altra coppia, raggruppare gli esiti per il bit più
affidabile e applicare Cauchy–Schwarz a ogni fibra dà
B ≤ 2√(e₀(1−e₀)). La famiglia con δ=e₀ realizza il limite.
L'intervallo completo segue dalla continuità monotona di 4δ(1−δ).

## Il caso di due lettori

Per 0≤a≤b≤1/2 tutte le coppie sono parametrizzate da t,u in [0,a]:
P=(1−a−b+t,b−t,a−t,t) e Q=(u,a−u,b−u,1−a−b+u).
B è concava in (t,u), per concavità della media geometrica, quindi
ammette un minimo in un vertice del rettangolo. I quattro valori di B²
sono 4ab, due volte a(1−2a)+2a√((1−a−b)(b−a)), e 4a(1−b).
L'ultimo non migliora 4ab. Pertanto il minimo è

min(4ab, a(1−2a)+2a√((1−a−b)(b−a))).

Il massimo segue dallo stesso limite marginale ed è realizzabile
mediante un canale comune, indipendente dal ramo, che degrada il bit
più affidabile. Per un lettore il valore è fisso. Per due lettori ogni
valore intermedio reale è realizzabile per continuità sul rettangolo.
Il codice confronta i minimi senza arrotondare le radici.

La formalizzazione non usa numeri reali: per ogni v razionale nonnegativo,
`Universe.TwoUnequalReaders.least_cut` dimostra che v è un minorante
certificato per tutte le tabelle ammissibili se e solo se v²≤4ab e
esistono due razionali nonnegativi x,y con x²≤a(1−a−b),
y²≤a(b−a) e v≤x+y. È il taglio razionale del minimo, non la
promessa che ogni radice sia razionale. La completezza delle tabelle è
`Universe.TwoUnequalReaders.law_complete`; la riduzione ai quattro
vertici segue dalla concavità geometrica formalizzata in
`Universe.TwoUnequalReaders.geometric_mix` e
`Universe.TwoUnequalReaders.corner_iff`.

## Evidenze e limiti

- Python: `universe/unequal_readers.py` costruisce tabelle esatte, stati
  a supporto disgiunto con un'ancilla privata, e i vertici a due lettori.
  I test controllano griglie razionali, degenerazioni, errori congiunti,
  informazione, intervalli di affinità e lettori aggiuntivi.
- [PR Lean complementare #61](https://github.com/gianlucamazza/universe/pull/61): modulo `Universe/UnequalReaders.lean`.
  Dimostra le quattro costruzioni a tre lettori, l'estensione dei
  supporti, l'errore esatto del decoder di miscela e la sua ottimalità,
  nonché il taglio inferiore razionale e il limite superiore via decoder.
  La classificazione a due lettori è formalizzata come taglio razionale
  nella nuova libreria `Universe/TwoUnequalReaders.lean` e verificata
  anche su griglie di correlazioni interne in Python.
- Sono risultati su leggi classiche condizionate e sulla loro affinità,
  non un'equivalenza con il massimo di una porta razionale su ogni
  possibile stato quantistico. Non assumono dinamica locale, copie
  indipendenti, spectrum broadcast structure o accesso alle ancille.
- L'originalità scientifica non è stabilita: distinguere la particolare
  classificazione a errori eterogenei dai risultati classici di
  data processing, segreti condivisi e disuguaglianze di affinità.

### Riferimenti di contesto

- Fuchs e van de Graaf, [Cryptographic Distinguishability Measures](https://arxiv.org/abs/quant-ph/9712042): affinità e distinguibilità.
- Le e Olaya-Castro, [Strong Quantum Darwinism and Strong Independence](https://arxiv.org/abs/1803.08936): l'informazione collettiva non coincide con l'oggettività dei frammenti.
- de Oliveira, Ishii e Lin, [Robust Aggregation of Correlated Information](https://arxiv.org/abs/2106.00088): a marginali noti e legge congiunta ignota, con stato binario, l'esperimento congiunto meno informativo è il supremo di Blackwell dei marginali. Per due lettori simmetrici è il lettore migliore, quindi il massimo 4e₀(1−e₀) non è nuovo.
- Börgers, Hernando-Veciana e Krähmer, [When are Signals Complements or Substitutes?](https://mpra.ub.uni-muenchen.de/29124/) (J. Econ. Theory 148, 2013): classificano le stesse leggi congiunte di due segnali binari, con stato binario, secondo il valore dell'informazione. Non danno estremi dell'affinità.
- La forma chiusa del minimo per due lettori non è stata trovata: si veda la [ricerca bibliografica](../papers/prior-art-readers.md).
- La concavità della media geometrica e Cauchy–Schwarz sono gli ingredienti classici della prova. Questi riferimenti non costituiscono una ricerca esaustiva delle formule a marginali eterogenei.
