# Il guadagno è la coerenza del sistema

## Il legame

Le note sul recupero ragionano sul guadagno g = ⟨u∣W v⟩, con W applicata ai siti accessibili. Un osservatore misura invece la matrice ridotta del sistema. Partiamo da α∣0⟩u + β∣1⟩v, applichiamo W quando il sistema è in 1, poi tracciamo tutti i registri, accessibili e nascosti. Risulta

    ρ₁₀ = β conj(α) g
    |ρ₁₀|² = |α|² |β|² |g|²
    Tr(ρ²) = |α|⁴ + |β|⁴ + 2 |α|² |β|² |g|²

La diagonale non cambia. Le prime due formule valgono per ogni coppia di rami, la purezza per rami normalizzati. Dunque |g|² si ricava da quantità del solo sistema.

## Conseguenze

Per α e β non nulli:

- una porta fa riapparire coerenza se e solo se il resto non è un registro perfetto;
- per rami normalizzati, una porta restituisce al sistema lo stato puro iniziale se e solo se i ridotti dei due rami sul resto coincidono.

Sono i due livelli esatti di [recupero-sintesi](recupero-sintesi.md), enunciati sulla matrice del sistema. Si dimostra anche ∑∣G∣² = Tr(ρᵤ ρᵥ) sul resto inaccessibile, con G la matrice incrociata.

## Evidenza e limiti

[Coherence.lean](../Universe/Coherence.lean) contiene `Universe.Coherence.bridge`, `Universe.Coherence.coherence_iff`, `Universe.Coherence.restore_iff` e `Universe.Coherence.trace_overlap`, in dimensione finita arbitraria. [I test](../tests/test_coherence.py) calcolano la traccia sullo stato congiunto con codice separato.

Il risultato è meccanica quantistica da manuale. Il contributo è la chiusura di un passo che nel progetto era verificato solo su esempi. Restano fuori rumore e porte imperfette.
