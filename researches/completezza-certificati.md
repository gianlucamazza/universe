# Completezza dei certificati del limite superiore, con due parole

Un [certificato](limiti-visibilita.md) è una fattorizzazione della matrice
incrociata, Gᵢⱼ = Σₖ dₖ conj(xₖᵢ) yₖⱼ con pesi positivi. Dà il limite A·B per
ogni porta (`Universe.VisibilityBounds.upper`). Restava aperto se i certificati
razionali arrivino vicino all'estremo superiore quanto si vuole. Con due parole
accessibili sì, e in forma esplicita.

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

Non c'è nessun limite dimostrato sulla grandezza della porta di
`Universe.RationalCut.cut` né del certificato. Quella che segue è una misura,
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

## Che cosa non è fatto

- **Più di due parole.** La costruzione usa che in dimensione due √H è un
  polinomio di primo grado in H con coefficienti in ℚ(√D). In dimensione n
  servono n − 1 quantità irrazionali, o un'approssimazione razionale di √H con
  un controllo esplicito dell'errore. Il nucleo non ha né l'una né l'altra, e
  non ha nemmeno l'enunciato dell'estremo senza numeri reali: per n = 2 è il
  taglio F + 2√D, per n generale è la somma dei valori singolari.
- **Limiti di grandezza.** Solo misurati. Una prova richiederebbe di seguire
  numeratori e denominatori attraverso `Universe.RationalCut.square_between` e
  i due punti stereografici; non è stata tentata.
- **Criterio generale senza Mathlib.** `descent/` usa il teorema spettrale su
  ℂ per la radice di C†C, gli automorfismi di una chiusura algebrica per la
  discesa a ℚ(i) e la topologia delle unitarie per la densità. Il nucleo non ha
  numeri reali, né campi oltre ℚ e ℚ(i), né autovalori. Portare il criterio nel
  nucleo significa prima enunciare t = (tr √(C†C))² come taglio razionale in
  ogni dimensione, poi rifare discesa e densità con soli polinomi. Per n = 2
  questo è fatto, da `Universe.RationalCut.cut` e da questa nota. Per n ≥ 3 no.

## Portata

Che il massimo di |tr(WM)| sulle unitarie sia la norma traccia, e che la norma
traccia sia il minimo di ‖X‖‖Y‖ sulle fattorizzazioni, è algebra lineare
standard; per due rami è il [teorema di Uhlmann](https://cs.uwaterloo.ca/~watrous/TQI/TQI.3.pdf).
Qui c'è la versione su ℚ(i) per due parole, con testimoni razionali espliciti da
entrambi i lati e senza radici. Nessuna rivendicazione di novità. I risultati
restano fuori dal certificato di versione.
