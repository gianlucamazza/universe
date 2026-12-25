# Quali gruppi leggono il ramo?

Due rami ambientali puri equiprobabili u,v hanno sovrapposizione reale
V in [0,1), dopo una scelta di fase. Poniamo e = (1−√(1−V²))/2,
a = √(1−e), b = √e. Per il [limite globale](spettro-ridondanza.md)
si può scrivere u = aE+bO, v = bE+aO con E,O ortonormali. Per ogni
coalizione è ammessa qualsiasi misura binaria congiunta sui suoi registri.

## Classificazione a dimensioni locali libere

Fissiamo e ≤ ε < 1/2. Le famiglie dei gruppi con errore ottimo ≤ ε
sono esattamente le famiglie monotone non costanti su un insieme finito
di osservatori, se si può scegliere la dimensione locale. L'intero gruppo
raggiunge e, il gruppo vuoto indovina, e un gruppo più grande può ignorare
i registri in più. Sotto e nessun gruppo basta. A 1/2 bastano tutti.
Per V = 1 si può soltanto indovinare.

Per il converso, elenchiamo i gruppi minimi M. Creiamo un blocco di |M|
qubit per ciascuno, uno per membro del gruppo. Un osservatore che ricorre
in d gruppi riceve d qubit distinti. Non condividiamo fisicamente un qubit
tra blocchi. Gli osservatori irrilevanti possono avere un registro fisso.
Come nella costruzione a blocchi, E e O sono uniformi sulle parole con
tutte le parità rispettivamente pari e dispari. Un blocco completo legge
l'etichetta e raggiunge e. Altrimenti manca almeno un bit in ogni blocco.
Invertendone uno per blocco nella traccia parziale si scambiano E e O,
lasciando invariato ogni elemento ridotto passando da u a v.
L'errore è quindi 1/2 anche per misure collettive sul gruppo.

A V fissata, il guadagno del sistema è sempre V e la lettura globale
computazionale ha I = 1−V² in queste costruzioni. La ridondanza è il
massimo numero di gruppi minimi disgiunti: si può restringere ciascun
gruppo sufficiente a un minimo contenuto senza perdere la disgiunzione.
Ad esempio AB, AC, BC danno tre blocchi ma ridondanza uno. Le dimensioni
possono crescere esponenzialmente nel numero di gruppi incidenti.

## Due su tre: dimensione uniforme minima per il profilo esatto

Richiediamo errore 1/2 per ogni singolo e **esattamente e** per ogni
coppia, senza ulteriori sistemi esclusi dallo stato puro globale.
La minima dimensione comune è tre, per ogni V < 1.

1. Per ogni singolo, la differenza delle ridotte di u e v è
   (a²−b²) volte quella di E e O. La cecità implica quindi ridotte
   identiche anche per E e O.
2. Sulla coppia complementare, un effetto D che raggiunge e ha
   x = ⟨E|D|E⟩ = 1 e y = ⟨O|D|O⟩ = 0, estendendo D con l'identità.
   Infatti il doppio dell'eccesso di errore è (a²−b²)(1−x+y).
   Per positività di D e 1−D si ha DE = E e DO = 0. Ogni operatore L
   sul singolo commuta con D, quindi ⟨O|L|E⟩ = ⟨O|LD|E⟩ = 0.
3. Il singolo ha così la stessa ridotta per ogni sovrapposizione normalizzata
   di E e O. Sono le condizioni di correzione della perdita di quel registro
   per il sottospazio generato da E,O. Con tre qubit questo è impossibile,
   come discusso in [Cleve, Gottesman e Lo, p. 2](https://arxiv.org/pdf/quant-ph/9901025#page=2).
4. Prendiamo le prime due parole del loro codice a tre qutrit:
   E uniforme su 000,111,222 e O su 012,120,201.
   Ogni coppia ha supporti computazionali disgiunti, ogni singolo ha
   ridotta identità/3 e termini incrociati nulli. Le combinazioni u,v
   raggiungono il profilo richiesto.

Questa esclusione dei qubit non vale automaticamente per una soglia
rilassata ε > e o se si permette informazione residua ai singoli.

## Precedenti e verifiche

L'organizzazione per gruppi minimi riprende la forma normale disgiuntiva
delle [funzioni monotone di Benaloh e Leichter](https://viterbi-web.usc.edu/~shanghua/teaching/Fall2014-476/BenalohLeichter.pdf).
Qui si distingue un'etichetta binaria. Il recupero di uno stato quantistico
arbitrario richiede ulteriori condizioni, discusse da
[Gottesman](https://arxiv.org/abs/quant-ph/9910067). La connessione con i
registri ridondanti si confronta con [Riedel](https://arxiv.org/abs/1608.05377).
La priorità della formulazione a V fissata non è accertata.

[AccessRecords.lean](../Universe/AccessRecords.lean) dimostra
`Universe.AccessRecords.hidden_entry`: per un gruppo che non contiene
nessun gruppo minimo, la traccia parziale sui bit mancanti è la stessa nei
due rami. `Universe.AccessRecords.matching` identifica la ridondanza con il
massimo numero di gruppi minimi disgiunti. `Universe.AccessRecords.equality_case`
e `Universe.AccessRecords.diagonal_transfer` sono i passi 2 e 1
dell'argomento due su tre. `Universe.BlockStates.bridge` identifica quella
traccia con la somma sulle parole nascoste dello stato a blocchi, quando
ogni osservatore possiede bit distinti. La classificazione delle famiglie
monotone e la dimensione minima tre non sono formalizzate.

[Python](../universe/access_records.py) e [test](../tests/test_access_records.py)
enumerano le 18 famiglie non costanti su tre osservatori, tutti gli otto
gruppi e due coppie di ampiezze. Confrontano matrici ridotte, errore della
lettura computazionale e ridondanza. Per i qutrit verificano tre coppie
di ampiezze eliminando il fattore comune 1/√3. L'impossibilità per tre
qubit usa il risultato esterno citato, non un test numerico.

## Letteratura

La costruzione per una famiglia monotona qualunque non è nuova. È lo schema
classico di condivisione di un segreto per una formula monotona di Benaloh e
Leichter, [Generalized secret sharing and monotone functions](https://doi.org/10.1007/0-387-34799-2_3)
(CRYPTO '88, LNCS 403, 27–35): lo stesso valore a ogni ingresso di un OR,
addendi che sommano al segreto agli ingressi di un AND, e più quote a chi
compare in più termini. Qui il segreto è un bit, la somma è la parità e le
quote sono qubit. Che ogni struttura d'accesso generale sia realizzabile
risale a Ito, Saito e Nishizeki, Secret sharing scheme realizing general
access structure (Globecom '87, 99–102). I due lavori non sono stati letti:
dati e descrizione vengono da fonti secondarie, elencate nella
[ricerca bibliografica](../papers/prior-art-redundancy.md).
