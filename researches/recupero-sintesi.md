# Recuperare l'interferenza: mappa dei risultati

## La domanda

Il sistema è proporzionale a ∣0⟩u + z∣1⟩v. I rami u e v vivono sui siti accessibili A e su un resto inaccessibile B. Un osservatore interno applica una porta W ai siti di A, controllata dal sistema. La coerenza del sistema diventa g z/2, con **guadagno** g = ⟨u∣W v⟩. Tutto dipende dalla matrice incrociata del resto, G(a, a′) = ⟨uₐ, vₐ′⟩, e il suo peso ∑∣G∣² è Tr(ρᵤ ρᵥ) sui siti di B.

## I livelli

| Livello                                   | Condizione esatta                                                                    | Lean                                                                                                     | Nota                                                                                                                                                                                 |
| ----------------------------------------- | ------------------------------------------------------------------------------------ | -------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| Primo segnale, fase identificabile        | il resto non è un registro perfetto: G ≠ 0                                           | `Universe.Recoverability.signal_iff`, `Universe.LocalRecovery.recovery_iff`                              | [recupero-locale](recupero-locale.md)                                                                                                                                                |
| Primo segnale con soli flip, ampiezze ≥ 0 | l'accesso interseca ogni frammento perfetto                                          | `Universe.FragmentCriterion.identification_iff`                                                          | [criterio-frammenti](criterio-frammenti.md)                                                                                                                                          |
| Recupero integrale                        | ridotti uguali sul resto; la porta esiste su ℚ(i)                                    | `Universe.RationalRecovery.full_iff`, `Universe.RationalRecovery.gain_one_iff`                           | [recupero-integrale](recupero-integrale.md)                                                                                                                                          |
| Ottimo intermedio                         | fra un guadagno esibito e il costo AB di una fattorizzazione; il supremo può mancare | `Universe.VisibilityBounds.upper`, `Universe.AccessCeiling.attainable_iff`, `Universe.VisibilityCut.cut` | [limite-accesso](limite-accesso.md), [limiti-visibilita](limiti-visibilita.md), [ottimizzazione-locale](ottimizzazione-locale.md), [ottimo-due-dimensioni](ottimo-due-dimensioni.md) |
| Lettori superstiti                        | un lettore intatto con errore ε impone V² ≤ 4ε(1−ε)                                  | `Universe.Interference.threshold`, `Universe.FragmentBudget.budget_bound`                                | [limite-osservatori](limite-osservatori.md)                                                                                                                                          |
| Lettori correlati                         | la tupla degli esiti impone V² ≤ (∑√(P₀P₁))²                                         | `Universe.JointReaders.visibility_bound`, `Universe.JointReaders.visibility_equality`                    | [lettori-correlati](lettori-correlati.md)                                                                                                                                            |

`Universe.Recoverability.levels` enuncia i primi due livelli esatti sugli stessi rami e nella stessa rappresentazione. `Universe.Recoverability.blind_iff` identifica la condizione del primo segnale con la matrice incrociata di `VisibilityBounds`. I livelli sono annidati: il recupero integrale dà guadagno uno, quindi un segnale. Il primo segnale non implica il recupero integrale.

## Gli esempi

| Esempio                                                              | Che cosa mostra                                                                                                                                    | Lean                                                                                                            |
| -------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------- |
| [Parità con segno](inversione-registri.md)                           | stesse letture della parità, ma X somma −1 e 1 e si annulla, mentre XZ dà 2                                                                        | `Universe.RecordReversal.same_weights`, `Universe.LocalRecovery.flips_cancel`                                   |
| Triangolo                                                            | con tre siti una porta su ℚ(i) arriva a 1; le stringhe di Pauli si fermano a 4/9 (enumerazione Python, non Lean)                                   | `Universe.RationalRecovery.triangle_exchange`                                                                   |
| Peso 3/4                                                             | 3/4 non è somma di due quadrati razionali: estremo superiore senza massimo su ℚ(i)                                                                 | `Universe.AccessCeiling.no_three_quarters`, `Universe.AccessCeiling.normalized_no_maximum`                      |
| Rami entangled, 576/625                                              | ottimo esatto sotto uno, raggiunto da diag(1, −i) e certificato da una fattorizzazione                                                             | `Universe.VisibilityBounds.Example.optimum`                                                                     |
| Rami entangled, irrazionale                                          | il supremo è 1/2 + 2√2/9; ogni porta su ℚ(i) è migliorabile; le stringhe di Pauli si fermano a 13/18 (enumerazione Python, non Lean)               | `Universe.VisibilityCut.cut`, `Universe.VisibilityCut.no_maximum`                                               |
| Copie rumorose                                                       | molti lettori disgiunti non moltiplicano la soppressione se copiano lo stesso esito                                                                | `Universe.FragmentBudget.saturation`                                                                            |
| Errori mai simultanei                                                | due lettori con gli stessi errori individuali vincolano più di due lettori indipendenti: 324/625 contro 331776/390625                              | `Universe.ReaderIndependence.marginals_insufficient`, `Universe.ReaderIndependence.below_product`               |
| [Copie e parità rumorose](separazione-registri.md)                   | stesso guadagno 24/25 e stessa informazione 49/625 dalla lettura di tutti i registri, ma con la parità nessun frammento proprio distingue i rami   | `Universe.RecordSeparation.separation`, `Universe.RecordSeparation.noisy`                                       |
| [Blocchi di parità](spettro-ridondanza.md)                           | a visibilità fissata il numero di frammenti disgiunti che leggono il ramo può essere ogni intero da 1 a m; con blocchi (2,2,1) è 3                 | `Universe.BlockRecords.spectrum`, `Universe.BlockStates.reduced_blind`, `Universe.BlockStates.full_block_reads` |
| [Due su tre](accesso-registri.md)                                    | ogni coppia legge il ramo e nessun singolo: serve dimensione locale tre, e il codice a tre qutrit la raggiunge                                     | `Universe.AccessRecords.hidden_entry`, `Universe.AccessRecords.matching`                                        |
| [Mai insieme in un ramo, sempre nell'altro](indipendenza-lettori.md) | a errori individuali 9/25 il minimo del limite è 63/625: nessuno stato su ℚ(i) lo raggiunge, alcuni vi arrivano vicino quanto si vuole             | `Universe.LeastJointBound.least_bound`, `Universe.LeastJointBound.approached`                                   |
| [Tre lettori](tre-lettori.md)                                        | a qualunque errore individuale e ≤ 1/2 tre lettori correlati possono avere esiti congiunti disgiunti: limite 0, informazione 1                     | `Universe.TripleReaders.exact_zero`, `Universe.TripleReaders.no_visibility`                                     |
| [Due parole accessibili](ottimo-due-dimensioni.md)                   | con F = Σ\|Gᵢⱼ\|² e D = \|det G\|² vale V² ≤ F + 2√D; il limite è raggiunto su ℚ(i) se e solo se D = δ² e F + 2δ è somma di due quadrati razionali | `Universe.VisibilityOptimum.upper`, `Universe.VisibilityOptimum.criterion`                                      |
| [Una prova, guadagno 3/5](campioni-finiti.md)                        | z = 1 contro w = −1 in direzione X: errore 1/5, e la costante 4 del limite sui campioni è raggiunta                                                | `Universe.AdaptivePhase.sharp_example`                                                                          |

## Che cosa è dimostrato

Tutti i teoremi citati sono in Lean e dipendono solo da `propext`, `Classical.choice` e `Quot.sound`. Python li riproduce con razionali di Gauss esatti. Le due rappresentazioni dei rami, ad albero in `LocalRecovery` e per colonne in `RationalRecovery`, sono confrontate dai test: la matrice di Gram coincide con la matrice incrociata.

Il [legame fra guadagno e coerenza del sistema](coerenza-osservabile.md) e l'uguaglianza ∑∣G∣² = Tr(ρᵤ ρᵥ) sono dimostrati in `Universe.Coherence.bridge` e `Universe.Coherence.trace_overlap`.

L'[informazione sul ramo](informazione-osservatori.md) I = ½ ∑ (P − Q)²/(P + Q) dei lettori superstiti soddisfa V² + I ≤ 1 per ogni correlazione, in `Universe.ObserverInformation.readers_visibility`; il contributo di un lettore in più è la somma delle varianze condizionate del bias, in `Universe.ObserverInformation.contribution`.

Per la statistica finita, [ogni decisione fra due fasi](campioni-finiti.md) con n quadrature, anche adattive, ha 4 (1 − 2ε)² ≤ n V² ∣z − w∣², in `Universe.AdaptivePhase.adaptive_samples`, e per strategie casuali in `Universe.MixedStrategies.mixed_samples`; con l'informazione I dei lettori al posto di V², 4 (1 − 2ε)² ≤ n (1 − I) ∣z − w∣², in `Universe.RecordSeparation.information_samples`. Il [rischio esatto dello stimatore a due quadrature](stima-fase.md), (2 − V²)/(n V²), è in `Universe.PhaseEstimator.phase_risk`.

Per la regola di misura, su [effetti razionali qualsiasi](effetti-generali.md) di un qubit l'additività fissa la risposta da quattro calibrazioni, in `Universe.EffectsGeneral.unique`; con la normalizzazione è Tr(ρE), in `Universe.EffectsGeneral.born`.

Resta fuori dalla formalizzazione:

- la fedeltà di Uhlmann come valore dell'ottimo su ℂ e la convergenza della ricerca di [ottimizzazione-locale](ottimizzazione-locale.md), argomentate in prosa.

## Domande aperte

- Una misura del contributo di ciascun osservatore che non dipenda dall'ordine. Il [criterio esatto](contributo-osservatore.md) `Universe.ObserverContribution.contribution_iff` dice se il contributo è nullo; l'[informazione sul ramo](informazione-osservatori.md) lo misura lungo un ordine fissato.
- Lo [spettro della ridondanza](spettro-ridondanza.md) a visibilità qualunque, con soglia irrazionale, e la classificazione delle [famiglie di accesso](accesso-registri.md). Per ampiezze razionali la cecità dei frammenti è dimostrata sullo stato, in `Universe.BlockStates.reduced_blind`.
- La statistica finita oltre le quadrature su copie fresche: POVM generali, misure collettive, copie correlate e guadagno ignoto.
- Il rumore e le porte imperfette.
- Il costo di decomporre la porta ottimale in porte elementari.
- Un criterio esatto dell'ottimo per rami entangled arbitrari, oltre agli esempi con matrice incrociata diagonale.

I primi quattro punti di ricerca sono nel certificato, con contratti e sette chiavi in `points.txt`: la visibilità dell'esempio entangled, gli errori dei lettori per copie e parità, la firma delle fasi ±i e l'errore a una prova che raggiunge il limite sui campioni. Sono in `Universe.ResearchPoints`. La promozione dei risultati generali è ancora aperta.
