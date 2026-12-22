# Il limite congiunto per lettori correlati

## Risultato

Più osservatori leggono registri che la porta W non tocca. Sia x la tupla di tutti i loro esiti. P₀(x) e P₁(x) sono le probabilità nei due rami. Per ogni W sui siti accessibili

    V² = |⟨u|W v⟩|² ≤ (∑ₓ √(P₀(x) P₁(x)))²

Nessuna ipotesi sulle correlazioni. Le due distribuzioni non dipendono da W, quindi il limite vale anche per il supremo.

La dimostrazione ha due passi. In ogni esito Cauchy–Schwarz limita il contributo gₓ con √(P₀P₁). La disuguaglianza triangolare somma gli esiti. L'uguaglianza richiede che entrambi siano saturi: esiste una sola fase ω, con |ω| = 1, tale che gₓ = ω √(P₀(x) P₁(x)) per ogni x.

## Radici senza numeri reali

La somma può essere irrazionale. `Universe.JointReaders.Upper` descrive i suoi maggioranti: t è valido se esistono razionali rₓ ≥ 0 con rₓ² ≥ P₀P₁ e ∑rₓ ≤ t. Il teorema dice V² ≤ t² per ogni t valido. Il criterio di uguaglianza `Universe.JointReaders.visibility_equality` assume radici razionali.

## Confronto con il limite per errore

Il limite 4ε(1−ε) di [limite-osservatori](limite-osservatori.md) usa un solo lettore e il solo errore. Sui casi provati, la somma per quel lettore non lo supera mai, e la tupla di tutti gli esiti non supera la somma di un lettore solo. Qui la prima disuguaglianza è verificata in Python, non in Lean.

## Evidenza

[JointReaders.lean](../Universe/JointReaders.lean) tratta parole nascoste con porte arbitrarie (`Universe.JointReaders.visibility_bound`) e famiglie di frammenti classici, anche sovrapposti (`Universe.JointReaders.fragments_bound`). [Python](../universe/readers.py) calcola gli estremi razionali. [I test](../tests/test_readers.py) provano porte esplicite e il caso in cui una fase disallineata impedisce l'uguaglianza.

## Letteratura

Il limite non è nuovo.

- [Fuchs e Caves, 1995](https://arxiv.org/abs/quant-ph/9604001): il minimo di ∑√(P₀P₁) su tutte le misure è la fedeltà, tr √(√ρ₁ ρ₀ √ρ₁). Con il teorema di Uhlmann, un lettore qualunque dà quindi un maggiorante del supremo su ℂ.
- [Strasberg, 2026](https://arxiv.org/abs/2610.09845): le coerenze fra storie sono limitate dal coefficiente di Bhattacharyya dei registri, che non cresce passando da un frammento a uno che lo contiene. È il lavoro più vicino a questo.

Qui sono verificati a macchina, su ℚ(i), il limite per lettori correlati e il suo caso di uguaglianza. Letture in basi diverse da quella del puntatore non sono trattate.
