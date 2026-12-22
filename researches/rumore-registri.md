# Rumore su più registri, smorzamento d'ampiezza, rumore durante l'interazione

## Domanda

La nota sui [canali di rumore espliciti](canali-rumore.md) lasciava aperti quattro punti. Il canale era definito in Lean su un solo qubit, e la legge di n registri era una definizione. Tutti i canali erano miscele di Pauli, quindi unitali. Il rumore agiva solo dopo l'interazione. Qui chiudiamo i primi tre, in parte:

- flip indipendenti sulla matrice densità di n qubit danno davvero la legge prodotto?
- che cosa fa un canale non unitale, lo smorzamento d'ampiezza, alla lettura e al recupero?
- che cosa cambia se il rumore cade fra due scritture?

## Più qubit

Un operatore su un registro di qubit è una matrice con righe e colonne indicizzate da parole di bit. Un canale su un qubit si applica al primo qubit fissando gli indici degli altri; si applica al resto fissando gli indici del primo. `Universe.NoiseRecords.sites` compone le due cose e applica lo stesso canale, in modo indipendente, a ciascuno dei primi n qubit. Il prodotto tensoriale è `Universe.NoiseRecords.tensor`, la potenza n-esima `Universe.NoiseRecords.power`.

**Il canale prodotto agisce fattore per fattore.** Per ogni canale che commuta con gli scalari (`Universe.NoiseRecords.Homog`) vale

    (E ⊗ … ⊗ E)(A ⊗ B) = E(A) ⊗ (E ⊗ … ⊗ E)(B)

È `Universe.NoiseRecords.sites_tensor`, e per induzione `Universe.NoiseRecords.sites_power`. Bit flip, phase flip, depolarizzante e smorzamento sono omogenei.

**La legge prodotto è un teorema.** Lo stato di n copie del ramo b è la potenza n-esima di |b⟩⟨b|. Dopo un bit flip indipendente su ogni qubit, la diagonale della matrice densità di n qubit è la legge `Universe.NoiseChannels.flipLaw`: è `Universe.NoiseRecords.independent_flips`. La matrice è diagonale, elemento per elemento (`Universe.NoiseRecords.flipped_copies`). Nella nota precedente questo era verificato in Python fino a tre registri.

**Riduzione al caso classico.** Per ogni operatore su n qubit, anche non diagonale, la lettura dopo i flip dipende solo dalla diagonale di partenza ed è il flip classico indipendente di quella legge (`Universe.NoiseRecords.flips_reading`, con il nucleo `Universe.NoiseRecords.flipKernel`). Un operatore diagonale resta diagonale (`Universe.NoiseRecords.flips_diagonal`).

Il tetto prodotto della nota precedente vale quindi per le leggi lette sulla matrice densità (`Universe.NoiseRecords.flipped_ceiling`):

    V² ≤ (4p(1 − p))ⁿ

## Recupero su più registri

Il guadagno su n qubit è tr(C U†), con C il blocco fuori diagonale e U la porta. Su porte prodotto e blocchi prodotto fattorizza (`Universe.NoiseRecords.gain_tensor`).

| Canale su ogni registro | Guadagno con X ⊗ … ⊗ X |
| ----------------------- | ---------------------- |
| bit flip p              | 1                      |
| phase flip p            | (1 − 2p)ⁿ              |
| depolarizzante q        | (1 − q)ⁿ               |
| smorzamento, γ = 1 − s² | sⁿ                     |

Dopo i bit flip la porta X su ogni registro recupera tutto, per ogni n e ogni p. Il guadagno 1 è quello senza rumore.

**Un registro perso basta.** Se una sola posizione porta l'identità, cioè un registro non è accessibile, il guadagno è zero, qualunque scelta di porte prodotto agisca sulle altre (`Universe.NoiseRecords.one_lost_record`). Il tetto (4p(1 − p))ⁿ resta un maggiorante: con tutti i registri non accessibili la coerenza vera è zero.

Gli altri canali attenuano in modo esponenziale nel numero dei registri accessibili. A p = 1/5 con due registri: phase flip 9/25, bit flip 1.

## Smorzamento d'ampiezza

Lo smorzamento manda |1⟩ in |0⟩ con probabilità γ. I suoi operatori di Kraus sono diag(1, √(1 − γ)) e √γ |0⟩⟨1|. Per restare sui razionali si prende come parametro s, con γ = 1 − s², e si scrive il canale con un peso al posto della radice:

    ρ ↦ K ρ K† + γ L ρ L†,    K = diag(1, s),  L = |0⟩⟨1|

    ρ ↦ ( ρ₀₀ + γ ρ₁₁    s ρ₀₁ )
        ( s ρ₁₀          s² ρ₁₁ )

Valgono la completezza K†K + γ L†L = 1, la conservazione della traccia e, per s² ≤ 1, la conservazione della positività per ogni stato di un qubit. Il canale non è unitale: manda l'identità in diag(2 − s², s²). I canali di Pauli mandano l'identità in sé.

**Lettura asimmetrica.** Per la copia:

| Ramo | Esito 0 | Esito 1 |
| ---- | ------- | ------- |
| 0    | 1       | 0       |
| 1    | γ       | s²      |

Non è un mescolamento simmetrico: il ramo 0 chiederebbe δ = 0, il ramo 1 δ = γ. Il lettore che crede al registro sbaglia solo nel ramo 1; con a priori uguali l'errore è γ/2.

**Due tetti.** Il [teorema sui decodificatori](robustezza-decodificatori.md) si applica direttamente con e = γ/2 e dà

    V² ≤ 4e(1 − e) = (1 − s²)(1 + s²)

È vero ma non è il tetto giusto. Le due leggi si sovrappongono solo sull'esito 0, e ogni guadagno compatibile ha

    V² ≤ γ = 1 − s²

che è l'affinità al quadrato delle due leggi. Il tetto del decodificatore è più largo di s²(1 − s²). Per un rumore asimmetrico l'errore del decodificatore non basta: serve l'affinità.

| s   | γ     | Tetto esatto | Tetto del decodificatore | Recupero, X |
| --- | ----- | ------------ | ------------------------ | ----------- |
| 3/5 | 16/25 | 16/25        | 544/625                  | 9/25        |
| 4/5 | 9/25  | 9/25         | 369/625                  | 16/25       |

**Il tetto esatto è raggiunto.** Si scrive lo smorzamento come interazione con un ambiente: nel ramo 1 lo stato è s |1⟩|0⟩ + t |0⟩|1⟩, con s² + t² = 1. Tracciato l'ambiente, i tre blocchi del registro sono quelli dello smorzamento. Con l'ambiente accessibile e il registro intatto, scambiare i due stati dell'ambiente dà guadagno t, quindi V² = 1 − s².

**Recupero con il registro accessibile.** Su un blocco senza diagonale lo smorzamento moltiplica per s il guadagno di ogni porta. La porta X recupera s, quindi V² = s². I due accessi sono complementari: s² con il registro, 1 − s² con l'ambiente.

**Più registri smorzati.** La diagonale di n copie smorzate una per una è la legge prodotto. Le due leggi si sovrappongono solo sulla parola di tutti zeri, quindi, con i registri non accessibili,

    V² ≤ (1 − s²)ⁿ

A parità di errore di lettura è più stretto del tetto dei bit flip.

## Smorzamento del sistema

Sul qubit di sistema lo smorzamento moltiplica la coerenza per s e conserva la traccia. Le popolazioni cambiano, ma le quadrature dipendono solo dalla coerenza. Se s è noto, il guadagno g diventa s g, e i limiti a guadagno noto valgono con V² sostituito da s² V²:

    4 (1 − 2ε)² ≤ n s² T |z − w|²                limite necessario
    E |ẑ − z|² = (2 − s² V²) / (n s² V²)        rischio, s ≠ 0

Sono il [limite adattivo sui campioni](campioni-finiti.md) e il rischio della [stima di fase](stima-fase.md), come per lo sfasamento.

## Rumore durante l'interazione

Il sistema scrive il suo ramo su due registri, uno dopo l'altro, con due CNOT. Un bit flip di probabilità p colpisce il sistema.

**Fra le due scritture.** Il primo registro porta il ramo a. Il secondo segue il sistema dopo il flip. La legge congiunta di sistema e registri è

    P(s, a, b) = [s = b] · ρₐₐ · (1 − p se b = a, p altrimenti)

I due registri sono in disaccordo con probabilità p esatta, per ogni stato del sistema.

**Dopo le due scritture.** I registri sono sempre d'accordo; sbaglia solo il sistema, con probabilità p.

Lo stesso canale, sullo stesso qubit, lascia o non lascia traccia nei registri secondo l'istante. Con il sistema in |+⟩ e p = 1/5: disaccordo 1/5 nel primo caso, zero nel secondo.

## Evidenza e limiti

[NoiseRecords.lean](../Universe/NoiseRecords.lean) dimostra:

- il canale prodotto: `Universe.NoiseRecords.bit_flip_homog`, `Universe.NoiseRecords.phase_flip_homog`, `Universe.NoiseRecords.depolarize_homog`, `Universe.NoiseRecords.damp_homog`, `Universe.NoiseRecords.sites_smul`, `Universe.NoiseRecords.sites_tensor`, `Universe.NoiseRecords.sites_power`;
- la lettura di più registri: `Universe.NoiseRecords.flips_reading`, `Universe.NoiseRecords.flips_diagonal`, `Universe.NoiseRecords.power_reading`, `Universe.NoiseRecords.power_diagonal`, `Universe.NoiseRecords.independent_flips`, `Universe.NoiseRecords.flipped_copies`, `Universe.NoiseRecords.kernel_copies`, `Universe.NoiseRecords.flipped_ceiling`;
- il recupero su più registri: `Universe.NoiseRecords.gain_tensor`, `Universe.NoiseRecords.gain_unit`, `Universe.NoiseRecords.gain_power`, `Universe.NoiseRecords.flipped_recovery`, `Universe.NoiseRecords.one_lost_record`, `Universe.NoiseRecords.dephased_recovery`, `Universe.NoiseRecords.depolarized_recovery`, `Universe.NoiseRecords.damped_recovery`;
- lo smorzamento: `Universe.NoiseRecords.damp_entry`, `Universe.NoiseRecords.damp_complete`, `Universe.NoiseRecords.damp_trace`, `Universe.NoiseRecords.damp_positive`, `Universe.NoiseRecords.damp_identity`, `Universe.NoiseRecords.damp_not_unital`, `Universe.NoiseRecords.pauli_unital`;
- la lettura smorzata: `Universe.NoiseRecords.damp_reading`, `Universe.NoiseRecords.damp_copy_laws`, `Universe.NoiseRecords.damp_error`, `Universe.NoiseRecords.damp_ceiling`, `Universe.NoiseRecords.damp_decoder_ceiling`, `Universe.NoiseRecords.damp_not_mixing`, `Universe.NoiseRecords.independent_damping`, `Universe.NoiseRecords.damped_ceiling`;
- il recupero e l'ambiente: `Universe.NoiseRecords.damp_gain`, `Universe.NoiseRecords.damp_recovery`, `Universe.NoiseRecords.purified_damp`, `Universe.NoiseRecords.purified_damp_gain`, `Universe.NoiseRecords.damp_sharp`;
- il sistema: `Universe.NoiseRecords.damp_coherence`, `Universe.NoiseRecords.damped_samples`, `Universe.NoiseRecords.damped_risk`;
- l'interazione: `Universe.NoiseRecords.interaction_flip`, `Universe.NoiseRecords.records_disagree`, `Universe.NoiseRecords.late_flip`;
- i punti di controllo: `Universe.NoiseRecords.flip_points`, `Universe.NoiseRecords.damp_points`, `Universe.NoiseRecords.interaction_point`.

I tetti riusano `Universe.NoiseChannels.independent_ceiling` e `Universe.DecoderRobustness.error_ceiling`; i limiti sui campioni riusano `Universe.AdaptivePhase.adaptive_samples` e `Universe.PhaseEstimator.phase_risk`.

[Python](../universe/noise_records.py) applica i canali alla matrice densità intera di sistema e registri, come somme di Kraus con pesi razionali. [I test](../tests/test_noise_records.py) confrontano le forme chiuse con quel calcolo: legge prodotto e matrice diagonale per uno, due e tre registri e sette valori di p; guadagno delle porte prodotto, con un registro perso in ogni posizione e cinque porte sugli altri; smorzamento su 25 operatori e sette valori di s; ambiente dello smorzamento; le due scritture con il flip in mezzo e dopo, come circuito su tre qubit.

Limiti:

- **Guadagno massimo.** Per i bit flip la porta prodotto raggiunge 1, il valore senza rumore. Per phase flip, depolarizzante e smorzamento è calcolato il guadagno della porta X ⊗ … ⊗ X, non il massimo su tutte le porte. Che nessuna porta isometrica faccia meglio è ora dimostrato, in `Universe.KrausChannels.records_best_gain`, come il limite 1 per ogni canale, in `Universe.KrausChannels.gain_ceiling`. Resta aperto il massimo dopo un canale di Kraus qualunque.
- **Porte non prodotto.** `Universe.NoiseRecords.one_lost_record` vale per porte prodotto con l'identità su un registro. Una porta generica che non tocca un registro non è trattata.
- **Canali su più qubit.** Solo prodotti dello stesso canale su un qubit. Il rumore correlato su due registri è in `Universe.KrausChannels.correlated_parity`; restano fuori più di due registri e parametri diversi per registro.
- **Completa positività.** Per lo smorzamento è dimostrata la positività su un qubit. La completa positività segue dalla forma di Kraus ed è materiale da manuale; non è formalizzata.
- **Radici.** L'operatore di Kraus √γ L non compare: il canale è scritto con il peso γ. L'ambiente dello smorzamento ha ampiezze razionali solo se s² + t² = 1 con s, t razionali, per esempio 3/5 e 4/5.
- **Tetti con più registri.** (1 − s²)ⁿ è un maggiorante per guadagni compatibili. È mostrato raggiungibile solo per n = 1, con l'ambiente accessibile.
- **Sistema smorzato.** In Lean c'è il fattore s sulla coerenza e ci sono i limiti con guadagno s g. Che le quadrature dipendano solo dalla coerenza è il modello delle note sui campioni, non un teorema nuovo.
- **Interazione.** Un solo caso: bit flip sul sistema fra due scritture. È dimostrata la legge congiunta di lettura, non il blocco di coerenza né il recupero. Rumore continuo nel tempo, altri canali e più di due scritture non sono trattati.
- **Canali generali.** Un canale generico in forma di Kraus, il massimo su tutte le porte per questi canali sulle copie e il rumore correlato sono nella nota sui [canali di Kraus](canali-kraus.md); il guadagno massimo dopo un canale generico resta aperto.

## Che cosa è noto

Canali prodotto, smorzamento d'ampiezza, la sua dilatazione con un ambiente e la differenza fra canali unitali e non unitali sono materiale da manuale: Nielsen e Chuang, _Quantum Computation and Quantum Information_, capitolo 8. Che un errore sul controllo fra due CNOT renda diversi i due bersagli è l'osservazione di base sulla propagazione degli errori nei circuiti. L'affinità come limite della coerenza residua è la relazione standard fra visibilità e distinguibilità. Il contributo è la versione esatta sui razionali di Gauss, il collegamento formale con il teorema sui decodificatori, con il confronto esplicito fra il suo tetto e quello dell'affinità, e i punti razionali. Non rivendichiamo priorità.
