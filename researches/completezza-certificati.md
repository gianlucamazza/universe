# Completezza dei certificati del limite superiore, con due parole

Un [certificato](limiti-visibilita.md) è una fattorizzazione della matrice
incrociata, Gᵢⱼ = Σₖ dₖ conj(xₖᵢ) yₖⱼ con pesi positivi. Dà il limite A·B per
ogni porta (`Universe.VisibilityBounds.upper`). Restava aperto se i certificati
razionali arrivino vicino all'estremo superiore quanto si vuole. Con due parole
accessibili sì, e in forma esplicita. Le ultime sezioni aggiungono un limite
dimostrato sulla grandezza dei testimoni e la completezza per due classi con un
numero qualsiasi di parole: le matrici diagonali e quelle di rango uno.

## Teorema

Sia G una matrice 2×2 su ℚ(i), F = Σ |Gᵢⱼ|² e D = |det G|². L'estremo superiore
dei guadagni è F + 2√D ([taglio razionale](taglio-razionale.md)).

- `Universe.CertificateCut.certificate`: per ogni razionale s > 0 con D ≤ s²
  esiste una fattorizzazione razionale di G di costo al più F + 2s.
- `Universe.CertificateCut.cut`: per ogni razionale q,

      F < q e 4D < (q − F)²   ↔   una fattorizzazione razionale costa meno di q.

  Il primo membro è il taglio superiore stretto di F + 2√D, senza radici.

- `Universe.CertificateCut.sound`: il costo di un certificato non sta mai nel
  taglio inferiore `Universe.RationalCut.Below`.
- `Universe.CertificateCut.no_gap`: per q₁ < q₂ razionali, una porta su ℚ(i)
  supera q₁ oppure un certificato costa meno di q₂.
- `Universe.CertificateCut.disjoint`: i due tagli non si sovrappongono.
- `Universe.CertificateCut.branches_cut`: lo stesso per due rami con due parole
  accessibili e un numero qualsiasi di parole nascoste.
- `Universe.CertificateCut.irrational_bracket`: per la matrice di estremo
  1/2 + 2√2/9 una porta supera 81/100 e un certificato ferma ogni porta a 102/125.

Insieme a `Universe.RationalCut.cut`: l'estremo superiore dei guadagni e
l'estremo inferiore dei costi sono lo stesso numero reale, descritto dai due
tagli. È la forma esatta, su ℚ(i) e per due parole, dell'uguaglianza fra il
massimo sulle unitarie e la norma traccia.

Gli enunciati non dicono che un certificato raggiunga l'estremo. Se q è
esattamente F + 2√D, razionale, non sta in nessuno dei due tagli: nessuna porta
lo supera e nessun certificato costa meno. Che un certificato costi esattamente
F + 2√D non è deciso qui, ed è una domanda diversa dal raggiungimento da parte
di una porta.

## Costruzione

Su ℂ il costo minimo si ottiene da P = √(G G†): la fattorizzazione costa
tr(P)·tr(P⁻¹ G G†). In dimensione due √H è proporzionale a H + √D, con
H = G G†. Si sostituisce √D con un razionale s:

    P = G G† + s
    Δ = det P = D + sF + s²
    N = s G + det G · conj(cof G) = Δ P⁻¹ G

I termini sono quattro (`Universe.CertificateCut.terms`): le due colonne di G,
coniugate, con peso 1/Δ, e i due vettori di base con peso s/Δ. Per ciascun x si
prende y = x N. Allora

    Σₖ dₖ conj(xₖᵢ) yₖⱼ = (P N)ᵢⱼ / Δ = Gᵢⱼ
    A = (F + 2s)/Δ
    B = 2D + sF
    A·B − (F + 2s) = (F + 2s)(D − s²)/Δ

(`Universe.CertificateCut.terms_cross`, `Universe.CertificateCut.cost_x`,
`Universe.CertificateCut.cost_y`). Quindi A·B ≤ F + 2s esattamente quando
D ≤ s². Scrivere P come somma di quattro termini di rango uno evita la
decomposizione LDL e ogni radice: l'unica divisione è per Δ > 0. Per il taglio
si sceglie s con D < s² < ((q − F)/2)², con il separatore di quadrati
`Universe.RationalCut.square_between`.

Lean verifica le tre identità come identità polinomiali nelle otto coordinate
razionali di G e in s. Vale per ogni G, anche nulla o singolare.

## Python

[`universe/certificate_cut.py`](../universe/certificate_cut.py) costruisce i
termini con le stesse formule. [I test](../tests/test_certificate_cut.py)
ricostruiscono la matrice e i costi con frazioni, senza il codice del pacchetto,
passano i termini al verificatore di `universe/visibility_bounds.py` insieme a
una porta del taglio inferiore, e controllano che l'intervallo fra porta e
certificato sia più stretto di 3·10⁻ᵏ per k = 1, 6, 30 su cinque matrici, che
alla soglia uguale all'estremo non ci sia né porta né certificato, che su 120
matrici casuali i due tagli siano disgiunti e senza intervallo, e che nessuna
delle 1440 unitarie a entrate in ℤ[i]/5 superi il costo.

## Grandezza dei testimoni: una misura

Per la porta di `Universe.RationalCut.cut` e per il certificato di
`Universe.CertificateCut.cut`, che passano dal separatore di quadrati, non c'è
nessun limite dimostrato. Quella che segue è una misura,
fatta con [`universe/witness_size.py`](../universe/witness_size.py): si chiede
una porta sopra F + 2√D − 10⁻ᵏ e un certificato sotto F + 2√D + 2·10⁻ᵏ, e si
contano i bit del più grande numeratore o denominatore.

| k   | raggiunto, porta | certificato | irrazionale, porta | certificato | ostruito, porta | certificato | rango uno, porta | certificato |
| --- | ---------------- | ----------- | ------------------ | ----------- | --------------- | ----------- | ---------------- | ----------- |
| 10  | 679              | 155         | 701                | 157         | 75              | 145         | 76               | 137         |
| 20  | 1277             | 288         | 1303               | 280         | 133             | 277         | 142              | 269         |
| 40  | 2473             | 554         | 2486               | 550         | 274             | 543         | 269              | 535         |
| 80  | 4865             | 1085        | 4887               | 1074        | 540             | 1075        | 542              | 1067        |
| 160 | 9648             | 2148        | 9629               | 2138        | 1071            | 2138        | 1072             | 2130        |

Le quattro matrici sono quelle della tabella del
[taglio razionale](taglio-razionale.md). Su questo intervallo la crescita è
lineare in k: circa 60 bit per cifra decimale per la porta nei primi due casi,
circa 6,7 negli altri due, e circa 13,3 per il certificato in tutti. In unità
di log₂(1/ε) sono circa 18, 2 e 4.

Una lettura dei numeri, controllata sui casi misurati e non dimostrata in
generale: il separatore di quadrati restituisce un razionale con qualche
multiplo di log₂(1/ε) bit e il punto stereografico eleva al quadrato. Nei primi
due casi la costruzione compone i due passi due volte, prima per la fase ω e poi
per la colonna, e la seconda volta parte da una fase già grande: a k = 40 la
fase ha circa 550 bit. Negli altri due la fase è ω = 1: per il rango uno perché
D = 0, per la matrice ostruita perché det G è reale e positivo e il punto
stereografico è esattamente (1, 0). Nel caso raggiunto det G = 144i/625 e la
formula restituisce una fase a 550 bit benché ω = −i basti. I numeri dipendono
quindi dalle formule scelte, non dal problema, e non dicono nulla sulla
grandezza minima di una porta a precisione data.
[I test](../tests/test_witness_size.py) fissano i valori misurati e un involucro
lineare sull'intervallo 1–120 cifre, come regressione e non come teorema.

## Grandezza dei testimoni: un limite dimostrato

Il limite è dimostrato per una costruzione diversa, che sostituisce il
separatore di quadrati con una radice intera. Sia G con entrate in ℤ[i]/g e
numeratori limitati in valore assoluto da H ≥ 1, e sia N ≥ 1 un intero. Ogni
matrice su ℚ(i) ha questa forma, con g il denominatore comune. Un razionale ha
altezza al più B se è un rapporto p/q di interi con |p| ≤ B e 0 < q ≤ B
(`Universe.WitnessBound.Height`); la frazione ridotta non è più grande
(`Universe.WitnessBound.height_reduced`).

- `Universe.WitnessBound.small_certificate`: esistono σ ≥ 0 con σ² ≤ D e una
  fattorizzazione di G di costo al più F + 2σ + 2/N, in cui ogni peso e ogni
  coordinata ha altezza al più 137 g⁴ H⁴ N²
  (`Universe.WitnessBound.certificateBound`).
- `Universe.WitnessBound.small_gate`: esistono una porta unitaria W su ℚ(i) e
  razionali ρ, r ≥ 0 con D < (ρ + 1/N)², F + 2ρ < (r + 1/N)² e r² ≤ V²(W), in
  cui ogni coordinata di W ha altezza al più 504 · 252³ · H¹⁴ N⁸
  (`Universe.WitnessBound.gateBound`, `Universe.WitnessBound.gateBound_eq`). Il
  limite non dipende da g.

Letti sui reali: σ ≤ √D, quindi il certificato costa al più F + 2√D + 2/N;
ρ > √D − 1/N e r > √(F + 2ρ) − 1/N, quindi V ≥ r > √(F + 2ρ) − 1/N con
F + 2ρ > F + 2√D − 2/N. Dalle clausole segue, senza radici, che fra
guadagno e costo restano meno di (4 + 2r)/N + 1/N². In bit, il certificato ne
chiede al più 2 log₂ N + 4 log₂(gH) + 9 e la porta al più
8 log₂ N + 14 log₂ H + 34: lineari nel numero di cifre, con costanti esplicite.

**Costruzione.** Con d = g⁴ D intero e m = ⌊N √d⌋ da `Nat.sqrt`
(`Universe.WitnessBound.root`), il certificato è quello di
`Universe.CertificateCut.terms` con s = (m + 1)/(g² N) e σ = m/(g² N). La
porta usa due volte il punto stereografico (`Universe.WitnessBound.pointX`,
`Universe.WitnessBound.pointY`): prima per la fase ω, con ρ = m/(g² N), poi per
la colonna, con r la radice intera di F + 2 Re(ω det G) al denominatore g V N,
dove V è il denominatore di ω. Il punto stereografico dipende solo dalla
direzione del vettore, quindi un vettore con numeratori interi limitati da Z dà
coordinate di altezza al più 7 Z² (`Universe.WitnessBound.point_lattice`). I
numeratori sono seguiti con un reticolo ℤ[i]/κ chiuso per somma, prodotto e
coniugio (`Universe.WitnessBound.Lattice`).

**Python.** [`universe/witness_bound.py`](../universe/witness_bound.py) esegue
le stesse formule. [I test](../tests/test_witness_bound.py) ricontrollano ogni
clausola dei due enunciati con frazioni scritte nel file di test, su cinque
matrici fisse e 150 casuali, quasi tutte non diagonali, e misurano quanto i
limiti sono stretti. Bit del più grande intero prodotto e, fra parentesi, del
limite dimostrato, per N = 10ᵏ:

| k   | raggiunto, certificato | porta    | irrazionale, certificato | porta       | ostruito, certificato | porta       | rango uno, certificato | porta       |
| --- | ---------------------- | -------- | ------------------------ | ----------- | --------------------- | ----------- | ---------------------- | ----------- |
| 10  | 86 (107)               | 1 (349)  | 71 (92)                  | 289 (327)   | 75 (82)               | 213 (299)   | 67 (74)                | 61 (299)    |
| 20  | 152 (173)              | 1 (615)  | 142 (159)                | 540 (593)   | 141 (148)             | 413 (565)   | 133 (140)              | 131 (565)   |
| 40  | 285 (306)              | 1 (1147) | 275 (292)                | 1088 (1124) | 274 (281)             | 810 (1096)  | 266 (273)              | 265 (1096)  |
| 80  | 551 (572)              | 1 (2210) | 529 (557)                | 2149 (2187) | 540 (547)             | 1605 (2159) | 532 (539)              | 535 (2159)  |
| 160 | 1082 (1104)            | 1 (4336) | 1074 (1089)              | 4262 (4313) | 1072 (1079)           | 3203 (4285) | 1064 (1071)            | 1052 (4285) |

Il limite del certificato è stretto a meno di un fattore costante, sotto 2³²
nei casi misurati. L'esponente 8 della porta è raggiunto nel caso irrazionale;
negli altri la crescita è più lenta, come N⁶ nel caso ostruito e come N² per il
rango uno. Nel caso raggiunto det G = 144i/625 ha radice esatta e la porta ha
entrate 0, ±1, ±i per ogni N. Rispetto alla costruzione misurata sopra, i
certificati sono più piccoli in tutti i casi, circa 6,6 bit per cifra invece di
13,3. Le porte sono più piccole in tre casi su quattro e più grandi nel caso
ostruito, circa 20 bit per cifra invece di 6,7: lì la vecchia formula trova la
fase esatta ω = 1, la nuova tiene il denominatore non ridotto V.

Che cosa il limite non dice: vale per queste formule. Non è un limite inferiore
e non dice quanto è piccola la più piccola porta a precisione data. Per la
costruzione del separatore di quadrati resta solo la misura.

## Più di due parole: matrici diagonali

Per una matrice incrociata diagonale `diag g`, con un numero qualsiasi di
parole, la completezza dei certificati è dimostrata nel nucleo. L'estremo
superiore è (Σ |gᵢ|)², con tante radici quante sono le parole, ed è descritto da
due tagli razionali: `Universe.DiagonalWords.Below` chiede razionali rᵢ ≥ 0 con
rᵢ² ≤ |gᵢ|² e q < (Σ rᵢ)², `Universe.DiagonalWords.Above` chiede razionali
sᵢ ≥ 0 con |gᵢ|² ≤ sᵢ² e (Σ sᵢ)² < q.

- `Universe.DiagonalWords.beat`, `Universe.DiagonalWords.cut`: q sta sotto se e
  solo se una porta su ℚ(i) lo supera. La porta è diagonale, di fasi razionali.
- `Universe.DiagonalWords.certificate`, `Universe.DiagonalWords.certificate_cut`:
  q sta sopra se e solo se una fattorizzazione razionale costa meno. Ha un
  termine per parola: x = eᵢ, y = (gᵢ/sᵢ) eᵢ, peso sᵢ.
- `Universe.DiagonalWords.no_gap`: per q₁ < q₂ una porta supera q₁ oppure un
  certificato costa meno di q₂. `Universe.DiagonalWords.disjoint`: i tagli non
  si sovrappongono.
- `Universe.DiagonalWords.Example.bracket`: per diag(1, 1+i, 2), di estremo
  (3 + √2)², una porta supera 97/5 e un certificato ferma ogni porta sotto 98/5.

I tagli sono esistenziali negli rᵢ e negli sᵢ, non formule chiuse nelle entrate:
una forma chiusa chiederebbe n − 1 radicali annidati. Il criterio del massimo
per le stesse matrici è nella [nota sul massimo](massimo-razionale.md). In
Python [`universe/diagonal_words.py`](../universe/diagonal_words.py) decide il
lato di una soglia raddoppiando il denominatore;
[i test](../tests/test_diagonal_words.py) lo confrontano con un oracolo a tre
radici per elevamenti al quadrato ripetuti, con radici intere scritte nel file
di test e con 10368 unitarie monomiali, e rifiutano le matrici non diagonali.

Per il rango uno, in ogni dimensione, l'estremo è il razionale t = |x|²|y|²: il
certificato di un solo termine costa esattamente t (`Universe.RankOne.certificate`) e
con almeno due parole ogni razionale sotto t è superato da una porta
(`Universe.RankOne.cut`). Anche lì non c'è intervallo: con almeno due parole un
certificato di costo al più q esiste se e solo se t ≤ q
(`Universe.RankOne.certificate_cut`, `Universe.RankOne.no_gap`). Il taglio è non
stretto perché il costo t è raggiunto. Con al più una parola la porta identità raggiunge t
(`Universe.RankOne.attained_small`, `Universe.RankOne.cut_small`); lì il taglio dei
certificati non è enunciato.

## Che cosa non è fatto

- **Più di due parole, matrici qualunque.** Oltre le diagonali e il rango uno
  la completezza resta aperta nel nucleo. La costruzione a due parole usa che
  in dimensione due √H è un polinomio di primo grado in H con coefficienti in
  ℚ(√D). In dimensione n servono n − 1 quantità irrazionali, o
  un'approssimazione razionale di √H con un controllo esplicito dell'errore. Il
  nucleo non ha né l'una né l'altra, e non ha nemmeno l'enunciato dell'estremo
  senza numeri reali: per n = 2 è il taglio F + 2√D, per le diagonali è il
  taglio a n radici, per n generale è la somma dei valori singolari. Non è stato
  cercato un controesempio, perché sui reali non può esistere: per P razionale,
  definita positiva e vicina a √(G G†), la fattorizzazione costruita da P costa
  tr(P)·tr(G† P⁻¹ G), che tende al quadrato della norma traccia. È un argomento
  in prosa, non formalizzato; manca la sua versione razionale con testimoni
  espliciti.
- **Limiti di grandezza per il separatore di quadrati.** Per le formule di
  `Universe.RationalCut.cut` e `Universe.CertificateCut.cut` la grandezza è solo
  misurata. Il limite dimostrato vale per la costruzione con radici intere. Non
  c'è nessun limite inferiore, né per i testimoni diagonali o di rango uno.
- **Criterio generale senza Mathlib.** `descent/` usa il teorema spettrale su
  ℂ per la radice di C†C, gli automorfismi di una chiusura algebrica per la
  discesa a ℚ(i) e la topologia delle unitarie per la densità. Il nucleo non ha
  numeri reali, né campi oltre ℚ e ℚ(i), né autovalori. Portare il criterio nel
  nucleo significa prima enunciare t = (tr √(C†C))² come taglio razionale in
  ogni dimensione, poi rifare discesa e densità con soli polinomi. Questo è
  fatto per n = 2 (`Universe.RationalCut.cut` e questa nota), per le matrici
  diagonali e per il rango uno in ogni dimensione; i frammenti sono elencati
  nella [nota sul massimo](massimo-razionale.md). Per una matrice qualunque con
  n ≥ 3 no.

## Portata

Che il massimo di |tr(WM)| sulle unitarie sia la norma traccia, e che la norma
traccia sia il minimo di ‖X‖‖Y‖ sulle fattorizzazioni, è algebra lineare
standard; per due rami è il [teorema di Uhlmann](https://cs.uwaterloo.ca/~watrous/TQI/TQI.3.pdf).
Qui c'è la versione su ℚ(i) per due parole, per le matrici diagonali e per il
rango uno, con testimoni razionali espliciti da entrambi i lati e senza radici.
Il punto stereografico e la radice intera sono strumenti elementari. Nessuna
rivendicazione di novità. I risultati restano fuori dal certificato di versione.

Follow-up: [general certificate completeness](general-certificate-completeness.md)
proves the strict upper-threshold construction in arbitrary rank.
