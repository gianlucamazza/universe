# Il teorema dei quattro quadrati nel nucleo

La [nota sulla realizzabilità](realizzabilita-audit.md) lasciava un'ipotesi: che ogni
naturale sia somma di quattro quadrati interi. `Universe.StateRealization.lagrange_iff`
la prendeva come argomento. Ora è dimostrata nel nucleo, senza Mathlib e senza
assiomi oltre i tre standard.

## Enunciati

- `Universe.FourSquares.lagrange`: per ogni naturale n esistono interi a, b, c, d
  con a² + b² + c² + d² = n.
- `Universe.FourSquares.statement`: è l'enunciato
  `Universe.StateRealization.Lagrange`, non più un'ipotesi.
- `Universe.FourSquares.rational_iff`: un razionale è somma di quattro quadrati
  razionali se e solo se non è negativo.
- `Universe.FourSquares.realizable_iff`: una legge di registri razionale è
  realizzata da uno stato su ℚ(i) con un bit ancillare non letto se e solo se le
  masse non sono negative. Nessuna ipotesi.
- `Universe.FourSquares.normalized_state`: se inoltre le masse sommano a uno su
  una lista di parole, lo stato è normalizzato su quella lista.

Il bit ancillare resta necessario: `Universe.StateRealization.ancilla_needed` non
cambia. Resta distinta anche la domanda sulle porte, che dipende da due quadrati.

## Prova

È la discesa classica, scritta senza definire i numeri primi. L'induzione è forte
su n, e la tesi è nota per ogni numero più piccolo.

**Divisori.** Se n ha un divisore g con 1 < g < n, allora g e n/g sono più
piccoli di n e l'identità di Eulero (`Universe.StateRealization.euler`,
`Universe.FourSquares.four_mul`) dà il prodotto. Questo copre anche i pari
maggiori di due. Resta n = 2k + 1 senza divisori propri: è l'unico punto in cui
la primalità entra, e basta in questa forma.

**Un multiplo piccolo.** I quadrati di 0, …, k sono distinti modulo n
(`Universe.FourSquares.distinct`): se x² ≡ y² con x < y ≤ k, allora n divide
(y − x)(y + x); il massimo comun divisore di n e y − x divide n ed è minore di n,
quindi è uno, e n dividerebbe y + x < n. I valori x² e −1 − y² sono allora
2k + 2 residui modulo 2k + 1 e due coincidono
(`Universe.FourSquares.pigeon`, il principio dei cassetti per induzione). Non
possono essere due dello stesso tipo, quindi x² + y² + 1 = m n con 0 < m < n
(`Universe.FourSquares.multiple`).

**Discesa.** Sia m N somma di quattro quadrati, con m > 0
(`Universe.FourSquares.descend`). Si scrivono le radici come aᵢ = rᵢ + m qᵢ con
−m ≤ 2rᵢ ≤ m. La somma dei rᵢ² è m r con 0 ≤ r ≤ m e

    r N = (r + Σ rᵢqᵢ)² + tre quadrati espliciti nei rᵢ, qᵢ.

L'identità è quella di Eulero applicata a (aᵢ) e al coniugato di (rᵢ), divisa
per m²; Lean la verifica come identità polinomiale. Se r = 0 tutti i rᵢ sono
nulli; se r = m tutti valgono ±m/2. In entrambi i casi m divide N, e per m > 1
è un divisore proprio, escluso. Altrimenti 0 < r < m e si ripete
(`Universe.FourSquares.descent`), fino a m = 1.

**Razionali.** Per p = n/d ≥ 0, i quattro quadrati di n·d divisi per d
(`Universe.StateRealization.clear`).

La prova usa solo l'aritmetica di `Nat` e `Int` della libreria di Lean, con
`Nat.Coprime.dvd_of_dvd_mul_left` per il lemma di Euclide. `Audit.lean` la
controlla con gli altri teoremi del nucleo.

## Python

[`universe/four_squares.py`](../universe/four_squares.py) esegue la stessa
discesa e restituisce i quattro interi, i quattro razionali o le due ampiezze di
ℚ(i). Non è codice estratto da Lean. La divisione per tentativi costa la radice
del numero e la ricerca del multiplo piccolo è lineare nel più grande fattore
primo: per numeri grandi non è un algoritmo utilizzabile.

[I test](../tests/test_four_squares.py) controllano la somma per ogni naturale
sotto 4000 e per campioni più grandi, il passo di discesa su primi fino a
1000003, i divisori contro un conteggio indipendente e il multiplo piccolo per
ogni primo dispari sotto 400. Una ricerca esaustiva indipendente trova i numeri
sotto 400 che non sono somma di tre quadrati: su di essi i quattro interi
restituiti sono tutti non nulli.

## Che cosa non è fatto

- Nessun limite sulla grandezza dei quattro interi oltre quello ovvio, |aᵢ| ≤ √n.
- Nessun algoritmo efficiente: quelli noti sono probabilistici e non sono qui.
- La versione per due quadrati, che servirebbe al criterio delle porte, non è
  toccata: nel nucleo resta `Universe.AccessCeiling.no_three_quarters` e, in
  `descent/`, il criterio con Mathlib.

## Portata

Il teorema è di Lagrange (1770) e l'identità di Eulero. La prova per discesa è
quella dei manuali; l'unica scelta è evitare la definizione di primo, usando
«senza divisori propri» dentro un'induzione forte. Mathlib contiene il teorema.
Qui c'è solo una formalizzazione senza dipendenze, che toglie un'ipotesi da un
enunciato del progetto. Nessuna rivendicazione di novità.
