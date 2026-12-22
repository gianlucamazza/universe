# Quando una porta razionale è ottima, in ogni dimensione

La [nota sul taglio razionale](taglio-razionale.md) chiude il caso di due
parole. Qui la dimensione è arbitraria e la domanda è: che forma ha una porta
su ℚ(i) che nessun'altra porta su ℚ(i) supera?

## Teorema

Sia G una matrice n×n su ℚ(i), C = Gᵀ, e W unitaria su ℚ(i). Poniamo M = WC e
c = tr M, così il guadagno di W è |c|².

1. **Ottimalità.** Per c ≠ 0, W è massima fra le porte su ℚ(i) se e solo se
   c̄·M è hermitiana e positiva. Per c = 0 lo è se e solo se M = 0.
2. **Radice polare.** Un massimo non nullo esiste se e solo se esistono c ≠ 0 in
   ℚ(i) e R su ℚ(i), hermitiana, positiva e di traccia uno, con C†C = |c|² R².
3. **Criterio, data la radice.** Se C†C = t R² con R come sopra e t ≠ 0, il
   valore t è raggiunto se e solo se t è somma di due quadrati razionali.

Il punto 2 non assume che R sia razionale: lo ricava dall'esistenza del massimo.

## Prova

**Necessità.** Per ogni w ≠ 0 e ogni d in ℚ(i) con 2 Re d = |w|², la riflessione
complessa V = 1 − d⁻¹ w w† è unitaria. Con q = w†Mw si ha tr(VM) = c − q/d. Se W
è massima, |c − q/d|² ≤ |c|²; moltiplicando per |d|²,

    |q|² ≤ |w|² Re(c̄q) + 2 Im(c̄q)·Im d.

Il membro destro è lineare in Im d, che è un razionale qualunque. Quindi
Im(c̄q) = 0 e |q|² ≤ |w|² Re(c̄q). Bastano dunque porte di rango uno, senza
derivate né limiti.

**Sufficienza.** Sia N = c̄M positiva, con tr N = |c|². Per ogni unitaria V e ogni a,
la traccia di (V − a) N (V − a)† è non negativa:

    |c|² (1 + |a|²) ≥ 2 Re(a c̄ tr(VM)).

Con a = conj(c̄ tr(VM))/|c|² segue |tr(VM)|² ≤ |c|². L'argomento vale anche per V
complessa: un massimo razionale è sempre il massimo complesso.

**Punti 2 e 3.** R = M/c nel verso diretto. Nel verso inverso C e cR hanno la
stessa matrice di Gram e `Universe.RationalRecovery.full_iff` dà la porta, anche
per matrici singolari.

## Il criterio generale

Sia t = (tr √(C†C))². **In ogni dimensione, t è raggiunto da una porta su ℚ(i) se
e solo se t è somma di due quadrati razionali.** Vale anche per C singolare o nulla.
Inoltre t è il massimo sulle unitarie complesse e l'estremo superiore sulle porte
di ℚ(i); se il criterio fallisce, su ℚ(i) non esiste nessun massimo.

Rispetto al punto 3 serve sapere che, se t è razionale e positivo, R = √(C†C)/√t ha entrate
in ℚ(i). Se t = 0, ogni porta raggiunge il supremo zero e non si divide per √t.
Il lemma vale per ogni sottocampo F di ℂ:

> se B è semidefinita positiva e B² e tr B stanno in F, allora B sta in F.

L'idea è quella della [PR #72](https://github.com/gianlucamazza/universe/pull/72).
Un automorfismo σ su F permuta gli autovalori bⱼ² di B², quindi |σ(bⱼ)| percorre gli
stessi valori dei bⱼ. Poiché σ fissa Σ bⱼ, la somma dei σ(bⱼ) è la somma dei loro
moduli, e ogni σ(bⱼ) è non negativo. Il polinomio di Lagrange f con f(bⱼ²) = bⱼ è
dunque fissato da σ: ha coefficienti in F, e B = f(B²). Si applica a B = √t·√(C†C),
che ha traccia t e quadrato t·C†C.

Questa parte usa reali, spettro e teoria di Galois. Sta perciò nel sottoprogetto
Lean separato [`descent/`](../descent/README.md), l'unico che dipende da Mathlib. Il
nucleo `Universe` resta senza dipendenze e non lo importa.

Prima della prova il lemma è stato cercato in errore, senza trovarlo: su matrici
casuali 3×3 a entrate in ℤ[i], 75.947 casi con t intero (64.907 con √t irrazionale)
danno tutti una R in ℚ(i), verificata in aritmetica esatta. La selezione
dei casi è in virgola mobile. Questo controllo non sostituisce la prova.

## In dimensione dispari l'ostacolo sparisce

**Se C è invertibile e n è dispari, un massimo su ℚ(i) esiste se e solo se t è
razionale.** Con B = √t·√(C†C), che è su ℚ(i), i determinanti danno
(det B)² = tⁿ |det C|². Per n = 2k + 1 segue t = |det B / (tᵏ det C)|², che è somma di
due quadrati razionali. In Lean è `Descent.odd_maximum_iff`.

Le due ipotesi servono:

- **n dispari.** L'esempio 2×2 con t = 3/4 è invertibile. La somma diretta di k sue
  copie è invertibile, ha dimensione 2k e t = 3k²/4, che non è somma di due quadrati:
  l'ostacolo compare in ogni dimensione pari.
- **C invertibile.** La matrice 3×3 con la sola prima colonna non nulla, uguale a
  (1/2, 1/2, 1/2), ha rango uno e t = 3/4.

Questi due controesempi generali sono calcolati a mano; in Lean c'è solo il 2×2.

## L'ostacolo dipende dal campo

La stessa prova, con un campo F ⊂ ℂ chiuso per coniugio al posto di ℚ(i),
darebbe: t è raggiunto su F se e solo se t = x x̄ con x in F. In Lean il lemma di
discesa è già per F qualunque; il criterio è formalizzato solo per ℚ(i).

Per l'esempio con ottimo 3/4 questo cambia la risposta. Su ℚ(i) non è
raggiungibile, ma 3/4 = (1/2)² + (√2/2)², e una porta a entrate in ℚ(i, √2) lo
raggiunge. Quel massimo mancato è quindi un fatto su ℚ(i), non un limite fisico.
L'ostacolo non sparisce in generale: 7 non è una norma nemmeno da ℚ(i, √2),
perché i primi congrui a 7 modulo 8 si spezzano in ℚ(√2) con −1 non quadrato nel
campo residuo. Le porte Clifford+T hanno inoltre entrate in un anello, non in
tutto il campo: per loro il criterio sarebbe al più necessario.

## Evidenze e anteriorità

Il modulo Lean `Universe.VisibilityMaximum` formalizza i tre punti:
`Universe.VisibilityMaximum.aligned_iff`, `Universe.VisibilityMaximum.maximum_iff`,
`Universe.VisibilityMaximum.polar_iff` e `Universe.VisibilityMaximum.criterion`.
Il sottoprogetto `descent/` formalizza il criterio generale: `Descent.root_mem` è la
discesa, `Descent.complex_maximum` il massimo complesso, `Descent.rational_supremum` la
densità, `Descent.criterion` e `Descent.maximum_iff` il criterio,
`Descent.odd_maximum_iff` la dimensione dispari. L'[audit](realizzabilita-audit.md)
registra la build indipendente di `descent/` e separa questo problema dalla
realizzabilità degli stati.

Che le unitarie ottime siano i fattori polari è algebra lineare standard. Il caso
diagonale della discesa, in cui una somma razionale di radici quadrate positive di
razionali ha tutti gli addendi razionali, è classico: rientra nei risultati di
Besicovitch (1940) e Mordell (1953) sui radicali, citati nella
[tesi di Blömer](https://cs.nyu.edu/~exact/pap/rootBounds/sumOfSqrts/bloemerThesis.pdf).
Il lemma matriciale ne è una generalizzazione naturale e potrebbe essere noto. Una breve
ricerca non ha trovato il criterio aritmetico, ma non è una revisione della
letteratura e non stabilisce originalità.
