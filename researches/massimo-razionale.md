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

## Che cosa manca al criterio generale

Sia t = (tr √(C†C))². L'enunciato completo è: t è raggiunto su ℚ(i) se e solo se
t è somma di due quadrati razionali. La [PR #72](https://github.com/gianlucamazza/universe/pull/72)
ne propone la prova. Rispetto al punto 3 resta un solo passo algebrico:

> se t è razionale, allora R = √(C†C)/√t ha entrate in ℚ(i).

È la discesa di Galois della PR #72. Qui non è formalizzata: richiede campi di
spezzamento, che il progetto, senza Mathlib, non ha. Non è formalizzata nemmeno la
densità delle porte razionali per n > 2, quindi l'affermazione che t sia sempre
il supremo resta matematica nota e non un teorema Lean di questo progetto.

Il passo mancante è stato cercato in errore, senza trovarlo: su matrici casuali
3×3 a entrate in ℤ[i], 75.947 casi con t intero (64.907 con √t irrazionale) danno
tutti una R in ℚ(i), ricostruita e verificata in aritmetica esatta. La selezione
dei casi è in virgola mobile. È un controllo, non una prova.

## L'ostacolo dipende dal campo

La stessa prova, con un campo F ⊂ ℂ chiuso per coniugio al posto di ℚ(i),
darebbe: t è raggiunto su F se e solo se t = x x̄ con x in F. Non è formalizzato.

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
I confronti sono fra porte su ℚ(i); l'estensione a V complessa è solo in questa nota.

Che le unitarie ottime siano i fattori polari è algebra lineare standard. Una breve
ricerca non ha trovato il criterio aritmetico, ma non è una revisione della
letteratura e non stabilisce originalità.
