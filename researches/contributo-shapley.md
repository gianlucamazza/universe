# Un contributo che non dipende dall'ordine

## Domanda

L'[informazione sul ramo](informazione-osservatori.md) I misura quanto un
gruppo di lettori distingue i due rami. L'incremento di I quando arriva un
lettore dipende da chi è arrivato prima. Cerchiamo un contributo di ogni
lettore che non dipenda dall'ordine. Copie e parità devono risultare
diverse: le prime ridondanti, la seconda sinergica.

## Il valore di Shapley non basta

Siano N i lettori e v(S) l'informazione I delle letture congiunte dei
lettori in S, con v(∅) = 0. Il valore di Shapley φᵢ è la media, su tutti
gli ordini d'arrivo, dell'incremento portato dal lettore i.

Con due lettori φ₁ = ½ v(1) + ½ (v(12) − v(2)). Per due copie perfette
v(1) = v(2) = v(12) = 1 e φ₁ = φ₂ = 1/2. Per la parità perfetta
v(1) = v(2) = 0, v(12) = 1 e di nuovo φ₁ = φ₂ = 1/2. Il valore di Shapley
divide il totale in modo equo, ma non dice come i lettori si combinano.

L'oggetto indipendente dall'ordine è quindi una coppia: il valore e i
dividendi.

## Definizioni

Il dividendo di una coalizione è l'inversione di Möbius di v:

```text
d(S) = Σ_{T ⊆ S} (−1)^(|S|−|T|) v(T)        v(S) = Σ_{T ⊆ S} d(T)
```

Per un lettore d(i) = v(i). Per una coppia d(12) = v(12) − v(1) − v(2).
Il valore di Shapley divide ogni dividendo in parti uguali fra i membri:

```text
φᵢ = Σ_{S ∋ i} d(S) / |S|
```

In Lean una coalizione è una maschera booleana. Il valore è definito con
la ricorsione sull'ultimo arrivato: con probabilità 1/|S| il lettore i
arriva per ultimo e aggiunge v(S) − v(S∖i); altrimenti arriva per ultimo
un altro lettore j e i conserva il suo valore in S∖j. È la media sugli
ordini, raggruppata secondo l'ultimo arrivato.

## Risultati

Per ogni gioco v e ogni numero di lettori:

- **Efficienza.** I valori dei lettori di S sommano a v(S) − v(∅).
- **Simmetria.** Due lettori intercambiabili hanno lo stesso valore.
- **Lettore nullo.** Chi non cambia mai v ha valore zero.
- **Non negatività.** Se togliere un lettore non aumenta mai v, ogni
  valore è ≥ 0.
- **Dividendi.** La ricorsione sull'ultimo arrivato e la divisione dei
  dividendi in parti uguali danno lo stesso numero.

Per i lettori, v è l'informazione I. Togliere un lettore fonde esiti, e
fondere esiti non aumenta I. Dunque I è monotona e ogni φᵢ è ≥ 0. Con
leggi normalizzate v(∅) = 0 e i valori sommano all'informazione
congiunta. Con due lettori il dividendo della coppia soddisfa

```text
d(12) ≥ −min(v(1), v(2))
```

La ridondanza non supera ciò che uno dei due legge da solo.

L'incremento ordinato di `Universe.ObserverInformation.contribution` è
l'addendo di un singolo ordine. Con due lettori il valore del secondo è
la media fra la sua informazione da solo e quell'incremento, che è una
somma di varianze condizionate.

## Esempi esatti

Errore individuale 9/25 in entrambi i rami, cioè masse 16/25 e 9/25.

**Copie e parità, due lettori.** Stessa informazione congiunta, stessi
valori, dividendi opposti.

| Legge  | v(1), v(2) | v(12)  | φ₁ = φ₂ | d(12)   |
| ------ | ---------- | ------ | ------- | ------- |
| Copie  | 49/625     | 49/625 | 49/1250 | −49/625 |
| Parità | 0          | 49/625 | 49/1250 | +49/625 |

**[Tre lettori correlati](tre-lettori.md).** Ogni lettore da solo ha
v = 49/625, ogni coppia 49/400, i tre insieme 1. I dividendi delle coppie
valgono −343/10000, quello della terna 8677/10000. Ogni φᵢ = 1/3. Le
coppie sono leggermente ridondanti; quasi tutta l'informazione sta nella
terna.

**Due copie e un indipendente.** I lettori 1 e 2 sono lo stesso bit
rumoroso, il lettore 3 è indipendente.

| Coalizione | v      | d            |
| ---------- | ------ | ------------ |
| 1, 2, 3    | 49/625 | 49/625       |
| 12         | 49/625 | −49/625      |
| 13, 23     | 49/337 | −2401/210625 |
| 123        | 49/337 | +2401/210625 |

I valori sono φ₁ = φ₂ = 23569/631875 e φ₃ = 44737/631875. Le due copie
si dividono una parte; l'indipendente pesa quasi il doppio di ciascuna.
Qui il dividendo della terna è positivo senza alcuna sinergia: corregge
solo il doppio conteggio delle coppie. Il segno si legge come ridondanza
o sinergia solo per le coppie.

Una copia non è un lettore nullo. Arrivata dopo l'originale non aggiunge
nulla. Arrivata prima aggiunge ciò che avrebbe aggiunto l'originale. Il
valore di Shapley divide quella parte a metà.

## Evidenza e limiti

[ShapleyReaders.lean](../Universe/ShapleyReaders.lean) dimostra, per ogni
gioco e ogni numero di lettori, `Universe.ShapleyReaders.efficiency`,
`Universe.ShapleyReaders.symmetry`, `Universe.ShapleyReaders.null`,
`Universe.ShapleyReaders.nonneg`, `Universe.ShapleyReaders.mobius` e
`Universe.ShapleyReaders.shapley_share`. Per l'informazione dei lettori
dimostra `Universe.ShapleyReaders.coarse`,
`Universe.ShapleyReaders.info_drop`,
`Universe.ShapleyReaders.info_blank`,
`Universe.ShapleyReaders.info_full`,
`Universe.ShapleyReaders.reader_nonneg`,
`Universe.ShapleyReaders.reader_efficiency` e
`Universe.ShapleyReaders.readers_share`. Per due lettori
`Universe.ShapleyReaders.pair_bridge` e
`Universe.ShapleyReaders.pair_value` collegano il valore all'incremento
ordinato e `Universe.ShapleyReaders.pair_dividend` dà il limite inferiore
del dividendo. Gli esempi sono
`Universe.ShapleyReaders.copies_parity`,
`Universe.ShapleyReaders.triple_values` e
`Universe.ShapleyReaders.mixed_values`.

`Universe.ShapleyReaders.two` e `Universe.ShapleyReaders.three` scrivono
il valore come media esplicita sui due e sui sei ordini. Per più di tre
lettori la media esplicita su tutte le permutazioni non è formalizzata:
in Lean il valore è la ricorsione sull'ultimo arrivato, che coincide con
la divisione dei dividendi per ogni numero di lettori.
[Python](../universe/shapley_readers.py) calcola il valore in tre modi,
compresa la media su tutte le permutazioni, e i
[test](../tests/test_shapley_readers.py) li confrontano su leggi razionali
casuali fino a quattro lettori, insieme a efficienza, simmetria, lettore
nullo e monotonia.

I lettori in Lean sono binari. Gli esempi usano il solo errore 9/25. La
simmetria richiede che i due lettori siano intercambiabili in ogni
coalizione che non li contiene.

## Che cosa è noto

Il valore è quello di Shapley (1953). I dividendi sono quelli di Harsanyi
e l'inversione è quella di Möbius sul reticolo dei sottoinsiemi. Tutta
l'algebra è standard nella teoria dei giochi cooperativi. Qui è applicata
all'informazione di questo modello. Non rivendichiamo priorità.

Il dividendo della coppia ha la forma dell'informazione d'interazione.
La decomposizione dell'informazione parziale di
[Williams e Beer](https://arxiv.org/abs/1004.2515) separa ridondanza e
sinergia come quantità distinte e non negative. In quel quadro
l'informazione d'interazione è la loro differenza. Il dividendo della
coppia ha lo stesso limite: ridondanza e sinergia presenti insieme si
compensano.

La misura è la discriminazione triangolare dimezzata, non l'informazione
mutua di Shannon. Segni e valori sono specifici di questa misura.

## Che cosa resta aperto

- Una decomposizione che separi ridondanza e sinergia quando coesistono.
- Il significato dei dividendi di ordine tre o più.
- Il legame fra i valori φᵢ e la visibilità recuperabile: V² + I ≤ 1
  vale per la coalizione intera, non lettore per lettore.
- Lettori con più di due esiti e la media esplicita sugli ordini per ogni
  numero di lettori, in Lean.
