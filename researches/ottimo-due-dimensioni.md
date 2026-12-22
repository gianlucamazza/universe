# L'ottimo della visibilità con due parole accessibili

## La domanda

Due rami puri u e v, una porta unitaria W sul sottosistema accessibile A. Quando A ha due parole, la matrice incrociata G dei [limiti della visibilità](limiti-visibilita.md) è due per due su ℚ(i) e il guadagno è

    g(W) = ∑ᵢⱼ Wᵢⱼ Gᵢⱼ = tr(W Gᵀ)
    V² = |g(W)|²

Conosciamo due esempi opposti. In uno il massimo è 576/625 ed è raggiunto. Nell'altro l'estremo superiore è [1/2 + 2√2/9](ottimizzazione-locale.md) e nessuna porta razionale lo raggiunge. Vogliamo leggere da G quale dei due casi si presenta, senza cercare porte.

## Il risultato

Bastano due numeri razionali.

    F = ∑ᵢⱼ |Gᵢⱼ|²
    D = |det G|²

**Limite.** Per ogni porta unitaria W su ℚ(i)

    V² ≤ F   oppure   (V² − F)² ≤ 4D

È la forma senza radici di V² ≤ F + 2√D. Su ℂ il secondo membro è il quadrato della norma traccia, (σ₁ + σ₂)², perché F = σ₁² + σ₂² e D = σ₁²σ₂².

**Criterio.** Il limite è raggiunto da una porta su ℚ(i) se e solo se valgono entrambe le condizioni.

1. D = δ² per un razionale δ ≥ 0.
2. F + 2δ = a² + b² per due razionali a, b.

**Porta.** Se le condizioni valgono, sia c = a + bi. Per det G ≠ 0 poniamo ω = δ / det G. Per det G = 0 prendiamo ω = 1. La porta è

    W = (conj(G) + ω · cof(G)) / conj(c)
    cof(G) = [[G₁₁, −G₁₀], [−G₀₁, G₀₀]]

W è unitaria e g(W) = c. Con M = Gᵀ la formula è W = (M† + ω · adj M) / conj(c). In questo caso F + 2δ è il massimo.

**Rango uno.** Se det G = 0 il limite è F. È raggiunto se e solo se F è somma di due quadrati razionali. È il caso del [limite di accesso](limite-accesso.md) letto sulla matrice incrociata.

## Idea della prova

Il limite. La matrice N = W Gᵀ ha la stessa F e la stessa D di G, perché W conserva le norme e |det W| = 1. Per N qualsiasi

    V² − F = 2 Re(n₁₁ conj(n₂₂)) − |n₁₂|² − |n₂₁|²

Poniamo p = Re(n₁₁ conj(n₂₂)), q = (|n₁₂|² + |n₂₁|²)/2, U = |n₁₁ n₂₂|², R = |n₁₂ n₂₁|² e κ = Re(n₁₁ n₂₂ conj(n₁₂ n₂₁)). Allora D = U + R − 2κ, p² ≤ U, R ≤ q² e κ² ≤ UR. Se p < q il primo caso vale. Altrimenti serve (p − q)² ≤ U + R − 2κ. Per κ ≤ 0 basta (p − q)² ≤ p² ≤ U. Per κ > 0 scriviamo α = U − p², β = q² − R e T = U + R − (p − q)². Allora

    T = α − β + 2pq ≥ 0
    T² − 4UR = (α + β)² + 4αq(p − q) + 4βp(p − q) ≥ 0

Quindi T² ≥ 4UR ≥ 4κ² e T ≥ 2κ. Nessun passo usa una radice.

La porta. Poniamo N = conj(G) + ω · cof(G), con |ω| = 1. Le colonne di N sono ortogonali e hanno norma quadra F + 2 Re(ω det G). Inoltre ∑ Nᵢⱼ Gᵢⱼ = F + 2ω det G. Con ω det G = δ entrambe le quantità valgono F + 2δ = |c|². Dividere per conj(c) rende N unitaria e porta il guadagno a c.

Il criterio. Se una porta raggiunge il limite, δ = (V² − F)/2 è razionale e δ² = D. Il guadagno g(W) sta in ℚ(i) e il suo modulo quadro è F + 2δ. L'altro verso è la porta.

## Tre esempi

| Matrice                           | F       | D          | δ       | F + 2δ  | Esito                        |
| --------------------------------- | ------- | ---------- | ------- | ------- | ---------------------------- |
| diag(12/25, 12i/25)               | 288/625 | (144/625)² | 144/625 | 576/625 | raggiunto, porta diag(1, −i) |
| diag((1−i)/6, 2/3)                | 1/2     | 2/81       | —       | —       | non raggiunto                |
| [[(1+i)/4, −1/4], [1/4, (1−i)/4]] | 3/8     | (3/16)²    | 3/16    | 3/4     | non raggiunto                |

Nel primo la formula restituisce la porta già nota e 576/625 = (24/25)². Nel secondo 2/81 non è un quadrato razionale, perché √2 è irrazionale. Nel terzo D è un quadrato, ma 3/4 non è somma di due quadrati razionali. Le due condizioni del criterio sono quindi indipendenti. Su ℂ i tre limiti sono massimi.

## Evidenza e limiti

[VisibilityOptimum.lean](../Universe/VisibilityOptimum.lean) dimostra il limite in `Universe.VisibilityOptimum.upper`, la porta in `Universe.VisibilityOptimum.attain` e `Universe.VisibilityOptimum.optimal`, il criterio in `Universe.VisibilityOptimum.criterion` e il massimo in `Universe.VisibilityOptimum.maximum`, con `Universe.VisibilityOptimum.realize` come passo comune. Il rango uno è in `Universe.VisibilityOptimum.rank_one_upper` e `Universe.VisibilityOptimum.rank_one`. `Universe.VisibilityOptimum.unitary_iff` identifica l'unitarietà di `Universe.RationalRecovery.Unitary` con l'ortonormalità delle colonne. `Universe.VisibilityOptimum.branches_visibility`, `Universe.VisibilityOptimum.branches_upper` e `Universe.VisibilityOptimum.branches_criterion` riportano gli enunciati al segnale di due rami con un numero qualsiasi di parole nascoste. Gli esempi sono `Universe.VisibilityOptimum.example_invariants`, `Universe.VisibilityOptimum.example_attained`, `Universe.VisibilityOptimum.cut_invariants`, `Universe.VisibilityOptimum.cut_not_attained`, `Universe.VisibilityOptimum.obstructed_invariants` e `Universe.VisibilityOptimum.obstructed_strict`.

[Python](../universe/visibility_optimum.py) calcola F e D, decide il criterio e costruisce la porta. La radice razionale usa la radice intera di numeratore e denominatore. La ricerca dei due quadrati è esaustiva sull'intero numeratore per denominatore, con costo pari alla sua radice. [I test](../tests/test_visibility_optimum.py) provano il limite su porte e matrici casuali, la porta su matrici con valori singolari razionali, i tre esempi e il rango uno.

Che cosa resta aperto.

- Quando il criterio fallisce, il limite non è raggiunto. Non è dimostrato in Lean che sia comunque l'estremo superiore sulle porte razionali. L'[argomento analitico](ottimizzazione-locale.md) con la trasformata di Cayley lo sostiene fuori dalla formalizzazione, e la norma traccia è l'estremo superiore su ℂ. In Lean è provato solo per l'esempio di `Universe.VisibilityCut.cut`.
- Per lo stesso motivo non è escluso in generale un massimo più basso del limite. Negli esempi noti non c'è: `Universe.VisibilityCut.no_maximum` e `Universe.AccessCeiling.normalized_no_maximum`.
- Con più di due parole accessibili il limite su ℂ è la somma di tutti i valori singolari. Non si riduce a F e D e il criterio qui non si applica.

Che cosa è noto. Il massimo di |tr(WM)| sulle unitarie complesse è la norma traccia, e per due rami è la fedeltà delle riduzioni del [teorema di Uhlmann](https://cs.uwaterloo.ca/~watrous/TQI/TQI.3.pdf). La formula (σ₁ + σ₂)² = F + 2√D e la porta polare sono algebra lineare standard. Il contributo di questa nota è la forma senza radici del limite e il criterio aritmetico su ℚ(i), verificati in Lean. Non rivendichiamo priorità. I risultati restano fuori dal certificato di versione.
