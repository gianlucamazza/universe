# Informazione razionale sul ramo

Per leggi congiunte P e Q normalizzate, a prior uguali, definiamo

```text
I(P,Q) = (1/2) Σ (P−Q)²/(P+Q)
```

il termine è zero se entrambe le masse sono zero. È metà della discriminazione
triangolare, una misura f-divergence nota. È la varianza del bias
a posteriori del ramo: 0 per leggi identiche, 1 per supporti disgiunti.

Un lettore Y aggiunto ai lettori X ha contributo I(X,Y)−I(X), che è
esattamente la somma delle varianze condizionate del bias. In particolare,
il contributo è non negativo e si annulla se e solo se tutti i rapporti
P:Q a X fissato coincidono, anche in presenza di masse nulle.
La catena di incrementi per un ordine dato telescopa; gli incrementi
dipendono dall'ordine e non sono una misura intrinseca indipendente dagli
altri lettori. Copie e parità sono i controlli di ridondanza e sinergia.

Il legame con la recuperabilità è

```text
V² + I(P,Q) ≤ 1
```

per le leggi dei lettori superstiti, con qualunque correlazione. La prova
usa crediti PQ/(P+Q) e Cauchy–Schwarz sulle somme dei guadagni.
Il maggiorante 1−I è direttamente riutilizzabile nel limite dei campioni
finiti; non è necessariamente il valore esatto della visibilità.
Per il lettore simmetrico di errore 9/25, I = 49/625 e
V² = 576/625 è raggiungibile da rami di ampiezze (4/5,3/5) e (3/5,4/5).

[ObserverInformation.lean](../Universe/ObserverInformation.lean) dimostra
`Universe.ObserverInformation.row_identity`,
`Universe.ObserverInformation.contribution`,
`Universe.ObserverInformation.monotone`,
`Universe.ObserverInformation.zero_iff`,
`Universe.ObserverInformation.visibility_information` e
`Universe.ObserverInformation.readers_visibility`.
[Python](../universe/observer_information.py) usa frazioni esatte e
confronta il criterio dello zero con `informative` su leggi razionali
enumerate. Nessuna ipotesi d'indipendenza condizionata.

La misura non è entropia di von Neumann né informazione mutua di Shannon;
il risultato non costituisce una rivendicazione di nuova fisica.

Lo [spettro della ridondanza](spettro-ridondanza.md) descrive quali conteggi di frammenti disgiunti sono compatibili con la stessa visibilità.

Il [caso di tre lettori a errore fissato](tre-lettori.md) costruisce leggi speculari con I = 1 per ogni errore individuale comune, senza indipendenza condizionata.

Il [valore di Shapley con i dividendi](contributo-shapley.md) dà a ogni lettore un contributo che non dipende dall'ordine e distingue copie e parità con il segno del dividendo.
