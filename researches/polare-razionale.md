# Ottimo razionale in dimensione arbitraria: proposta di teorema

## Enunciato candidato

Sia G una matrice quadrata su Q(i) (la matrice incrociata di Universe) e
C=Gᵀ. Indichiamo con H=(C†C)^(1/2) la radice hermitiana positiva,
T=tr H e t=T². Allora il supremo di |tr(UC)|² sulle porte unitarie a
coefficienti in Q(i) è t. Esiste una porta razionale che lo raggiunge
**se e solo se t è somma di due quadrati razionali**.

Questo enunciato comprende il caso singolare e G=0. Nel caso 2×2
`t = ||G||_F² + 2|det G|`, e recupera il criterio precedente.
Il passaggio di discesa algebrica qui sotto è una dimostrazione matematica
proposta per revisione esterna, non ancora un teorema Lean incondizionato.

## 1. Supremo e forma di uguaglianza

Per la SVD complessa C=LΣV†, |tr(UC)|=|Σ_j σ_j(V†UL)\_jj|≤Σ_j σ_j=T.
L'uguaglianza è possibile: U=VL†. Se T>0, l'uguaglianza richiede che
ciascun elemento diagonale corrispondente a σ_j>0 abbia modulo uno e la
stessa fase ζ. Per unitarietà le relative colonne sono ζ volte le
colonne canoniche, quindi UC=ζH. Le colonne nel nullo non sono vincolate.

Le unitarie gaussiane razionali sono dense nelle unitarie complesse:
per quelle senza autovalore −1 la trasformata di Cayley dà una matrice
antihermitiana. Si approssimano esattamente i coefficienti indipendenti
con razionali gaussiani, mantenendo l'antihermitianità; l'inversa di
Cayley è razionale, unitaria e continua. Le matrici senza autovalore −1
sono a loro volta dense per piccoli sfasamenti globali. Per continuità
il supremo razionale coincide con quello complesso.

Se U è razionale e raggiunge il supremo, c=tr(UC) appartiene a Q(i)
e t=|c|². Necessità immediata, indipendente dalla dimensione.

## 2. Lemma di discesa algebrica

Se C≠0 e t è razionale, la matrice normalizzata R=H/T appartiene a Q(i).

Sia A=C†C; le sue radici caratteristiche distinte λ_j sono reali
nonnegative, con molteplicità m_j. In un campo di spezzamento K su Q(i)
del polinomio caratteristico di A valutato in x², definiamo
s_j=√λ_j ≥0; T=Σ_j m_j s_j appartiene a K. Il campo è finito,
normale e separabile. Per ogni automorfismo σ di K su Q(i), le λ_j
sono permutate con le loro molteplicità. Perciò σ(s_j) è uno dei
due segni della radice positiva della λ permutata.
Poiché σ(T)²=t=T², σ(T)=±T. La somma pesata delle radici con segni
raggiunge dunque in valore assoluto la somma di tutte quelle positive.
Per uguaglianza nella disuguaglianza triangolare, tutti i segni sulle
radici non nulle sono uguali allo stesso ε=σ(T)/T.

Il proiettore spettrale P_j è il polinomio in A

`P_j = ∏_{k≠j} (A−λ_k I)/(λ_j−λ_k)`.

Gli automorfismi permutano i P_j nello stesso modo delle λ_j, perché
A ha coefficienti in Q(i). Quindi σ(H)=σ(Σ_j s_j P_j)=εH.
Segue σ(H/T)=H/T. Essendo fissati da tutto il gruppo di Galois,
i coefficienti di R appartengono al campo base Q(i).
Il ragionamento include gli autovalori ripetuti e lo zero.

## 3. Sufficienza costruttiva

Se t=|c|² con c in Q(i) e t>0, (cR)†(cR)=t R²=C†C.
Le due famiglie di colonne hanno la stessa matrice di Gram. Il
teorema di estensione unitaria razionale già presente nel progetto,
`Universe.RationalRecovery.full_iff`, produce una U razionale con
UC=cR, anche se C è singolare. Poiché tr R=1, tr(UC)=c e l'ottimo
è raggiunto. Per C=0 ogni unitario è ottimo.

Un certificato finito usa R hermitiana positiva a traccia uno,
t razionale e tR²=C†C. La positività si verifica con un LDL razionale
anche in presenza di pivot nulli. La decomposizione R=Σ d_j l_j l_j†
con d_j>0 dà C=Σ d_j(cU†l_j)l_j†; in convenzione G=Cᵀ i termini
del limite di Universe sono x_j=l_j, y_j=cU†l_j.
I costi sono uno e t. Il limite superiore vale quindi t e la porta
esibita raggiunge t. Nessun arrotondamento è necessario.

## 4. Evidenze e lacune

- Python: `universe/visibility_polar.py` verifica il certificato,
  decide la rappresentabilità a due quadrati, costruisce la porta
  e verifica indipendentemente fattorizzazione, unitarietà, guadagno
  e coincidenza fra limite inferiore e superiore. Il verificatore comune
  controlla matrici arbitrarie senza il limite fisico 1; il limite resta
  applicato esclusivamente all’API per rami normalizzati.
- Lean: [PR #63](https://github.com/gianlucamazza/universe/pull/63), modulo separato `Universe/VisibilityPolar.lean`, verifica
  rappresentazione matriciale, raggiungimento della traccia con
  Gram uguali, ottimalità con fattorizzazione e ostruzione della norma.
  Il criterio formale è condizionato all'esistenza dei testimoni;
  non formalizza ancora la SVD, la densità via Cayley, il lemma di
  Galois o la costruzione generale LDL.
- Non è ancora implementata l'estrazione automatica di R e t da G
  arbitraria. Un certificato invalido è distinto dall'ostruzione
  aritmetica verificata. La ricerca di due quadrati è esaustiva,
  ma non ottimizzata per grandi denominatori.
- Il risultato riguarda l'ottimo unitario nel modello, non
  l'implementabilità di una specifica porta con risorse fisiche finite.

## 5. Confronto con la letteratura e prossima revisione

- Higham, [Functions of Matrices, cap. 8](https://doi.org/10.1137/1.9780898717778.ch8):
  decomposizione polare complessa e caso singolare.
- Schmutz, [Rational Points on the Unit Sphere](https://doi.org/10.2478/s11533-008-0038-4):
  densità razionale degli unitari.
- L'estensione di isometrie è della famiglia dei teoremi di Witt;
  il progetto include una costruzione esplicita sul campo Q(i).
- Il lemma di discesa proposto e la sua applicazione al criterio di
  raggiungimento vanno cercati anche nella letteratura su radici di
  matrici, forme hermitiane, norme nucleari e algoritmi algebrici.
  La ricerca preliminare non stabilisce priorità o originalità.

Prima di promuovere il risultato al certificato 2.0: revisione
indipendente del lemma, ricerca di controesempi con radici algebriche
e molteplicità, formalizzazione del passaggio spettrale e del campo
di spezzamento, poi estrazione di almeno un punto nuovo in entrambi
i motori. Non modificare la release candidate finché questi gate
non siano soddisfatti.
