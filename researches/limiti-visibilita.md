# Limiti della visibilità per due rami entangled

## Un intervallo controllabile

Consideriamo rami puri normalizzati u, v su A e B. W è una singola unitaria su A controllata dal sistema. Le righe di u e v sono indicizzate dalle parole accessibili i, le colonne dalle parole nascoste b. La matrice incrociata è

    Gᵢⱼ = ∑ᵦ conj(uᵢᵦ) vⱼᵦ
    g(W) = ∑ᵢⱼ Wᵢⱼ Gᵢⱼ

Una porta concreta fornisce il limite inferiore |g(W)|². Per quello superiore bastano vettori xₖ e yₖ e pesi positivi dₖ che ricostruiscano G esattamente.

    Gᵢⱼ = ∑ₖ dₖ conj(xₖᵢ) yₖⱼ
    A = ∑ₖ dₖ ‖xₖ‖²
    B = ∑ₖ dₖ ‖yₖ‖²
    |g(W)|² ≤ supᵤ |g(U)|² ≤ min(1, AB)

Infatti g(U) è la somma pesata dei prodotti interni ⟨xₖ,U yₖ⟩. Cauchy–Schwarz e l'unitarietà danno AB. Le colonne originarie danno sempre una fattorizzazione di costo uno. Scegliendo una fattorizzazione diversa si può stringere il limite. Se gli estremi coincidono, la porta raggiunge l'ottimo globale. Uno scarto positivo misura l'incertezza residua e da solo non esclude un massimo.

Il [verificatore Python](../universe/visibility_bounds.py) controlla normalizzazione, dimensioni, W†W = I, positività dei pesi e ogni elemento della matrice ricostruita. Gli indici della matrice seguono l'ordine crescente delle sottomaschere, incluso l'accesso non contiguo. [Lean](../Universe/VisibilityBounds.lean) dimostra l'identità di fattorizzazione, il legame con il segnale di RationalRecovery e il limite AB in dimensione finita arbitraria. La prova assume che la matrice agisca come unitaria. Python verifica questa condizione per ciascuna porta proposta.

## Un ottimo esatto inferiore a uno

Per u = (3|00⟩ + 4|11⟩)/5 e v = (4|00⟩ + 3i|11⟩)/5, con accesso al bit basso, G è diagonale con entrate 12/25 e 12i/25. Prendiamo le due parole di base come vettori x, gli stessi vettori con fase i sul secondo come y, ed entrambi i pesi 12/25. La porta diag(1,−i) dà guadagno 24/25. Il costo AB è 576/625, esattamente il quadrato del guadagno. Lean verifica la porta, le norme e l'ottimalità. [I test](../tests/test_visibility_bounds.py) includono anche falsificazioni dei pesi, dei vettori e della porta.

I due stati nascosti si possono distinguere con errore positivo. Il guadagno non nullo identifica la fase calibrata. Il disaccordo fra i ridotti impedisce il recupero integrale. Con più osservatori, il limite per lettori disgiunti di [FragmentBudget](limite-osservatori.md) resta applicabile sotto le sue ipotesi.

## Portata

Il riferimento su ℂ è la fedeltà delle riduzioni su B, nella convenzione senza quadrato del [teorema di Uhlmann, Watrous 3.22](https://cs.uwaterloo.ca/~watrous/TQI/TQI.3.pdf). Qui lavoriamo su ℚ(i) e confrontiamo visibilità quadratiche. La disuguaglianza è una conseguenza della fattorizzazione della norma traccia. La parte verificata nel progetto riguarda limiti razionali finiti e testimoni espliciti. La ricerca di fattori ottimali è separata dalla loro verifica. Con due parole accessibili l'ottimo si legge direttamente dalla matrice incrociata: è il contenuto di [questa nota](ottimo-due-dimensioni.md). Sempre con due parole, i certificati razionali scendono vicino all'estremo quanto si vuole: è la [completezza](completezza-certificati.md). I risultati restano fuori dal certificato di versione.
