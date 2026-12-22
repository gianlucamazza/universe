# Canali di rumore espliciti: lettura e recupero

## Domanda

Il [teorema sui decodificatori](robustezza-decodificatori.md) usa un mescolamento simmetrico delle leggi dei registri. Non dice quale processo fisico lo produca. Qui il rumore è un canale quantistico esplicito. Che cosa fa alla lettura dei registri? Che cosa fa al recupero? E che cosa cambia quando il rumore colpisce il sistema?

## Modello

Un qubit di sistema ha due rami. Un registro è un qubit che copia il ramo: |0⟩ nel ramo 0, |1⟩ nel ramo 1. Il rumore agisce dopo l'interazione. I canali sono miscele razionali di coniugazioni di Pauli, quindi tutto resta su ℚ(i) e non servono radici:

    bit flip        ρ ↦ (1 − p) ρ + p XρX
    phase flip      ρ ↦ (1 − p) ρ + p ZρZ
    depolarizzante  ρ ↦ (1 − 3q/4) ρ + (q/4)(XρX + YρY + ZρZ) = (1 − q) ρ + q tr(ρ) 1/2

Il canale agisce su ogni blocco della matrice densità di sistema e registro. I blocchi diagonali danno le leggi di lettura nei due rami. Il blocco fuori diagonale C porta la coerenza. Se il registro è accessibile, una porta U controllata dal ramo dà al sistema la coerenza tr(C U†): è il guadagno. Senza rumore C = |0⟩⟨1| e la porta X recupera tutto, guadagno 1.

## Lettura

**Il bit flip è il mescolamento.** Per ogni stato del registro, la legge di lettura dopo il bit flip è (1 − p) volte la legge di partenza più p volte la sua immagine speculare. Per la copia l'immagine speculare della legge di un ramo è la legge dell'altro. Le due leggi dopo il rumore sono quindi il mescolamento simmetrico di `Universe.DecoderRobustness.mix`, con δ = p. Il mescolamento della nota precedente è l'immagine di questo canale.

Ne segue, senza altre ipotesi: il lettore che crede al registro sbaglia con probabilità esattamente p. Se il registro resta intatto e non accessibile, ogni guadagno compatibile ha V² ≤ 4p(1 − p), per p ≤ 1/2.

**Il phase flip non si legge.** La legge di lettura non cambia, per ogni stato e ogni p.

**Il depolarizzante si legge come un bit flip dimezzato.** La legge è il mescolamento con δ = q/2.

| p    | Errore di lettura dopo il bit flip | Tetto 4p(1 − p) |
| ---- | ---------------------------------- | --------------- |
| 1/10 | 1/10                               | 9/25            |
| 1/5  | 1/5                                | 16/25           |
| 9/25 | 9/25                               | 576/625         |

## Più registri

Con n registri e un bit flip indipendente su ciascuno, la legge è il prodotto delle leggi dei singoli registri. Non è il mescolamento simmetrico delle due leggi congiunte. Con due registri la parola 01 ha peso zero in ogni mescolamento delle leggi senza rumore, e peso 4/25 con p = 1/5. Il mescolamento della legge congiunta corrisponde a un flip collettivo di tutti i registri, non a flip indipendenti.

Per i flip indipendenti vale un fatto più forte. Su ogni parola di lunghezza n il prodotto delle due leggi è lo stesso, (p(1 − p))ⁿ. Quindi, con i registri intatti e non accessibili,

    V² ≤ (4p(1 − p))ⁿ

Il tetto decade in modo esponenziale nel numero dei registri. Con tre registri il voto di maggioranza sbaglia con probabilità e = p²(3 − 2p), e il teorema sui decodificatori dà V² ≤ 4e(1 − e). È vero ma più largo. A p = 1/10: e = 7/250, tetto della maggioranza 1701/15625, tetto prodotto 729/15625.

## Recupero con il registro accessibile

Qui il registro non viene letto. Lo si usa per la porta di recupero.

| Canale sulla copia | Guadagno con la porta X | Per ogni porta U            |
| ------------------ | ----------------------- | --------------------------- |
| bit flip p         | 1                       | non è un fattore comune     |
| phase flip p       | 1 − 2p                  | guadagno per 1 − 2p, esatto |
| depolarizzante q   | 1 − q                   | guadagno per 1 − q, esatto  |

Il bit flip non costa nulla: la porta X commuta con il rumore, per ogni blocco e ogni p. Il phase flip non si vede in lettura e attenua il recupero. I due canali sono complementari. Il fattore 1 − 2p vale per ogni blocco senza diagonale, il fattore 1 − q per ogni blocco a traccia nulla, cioè per rami con registri ortogonali.

Visibilità al quadrato con la porta X:

| p    | bit flip | phase flip | depolarizzante |
| ---- | -------- | ---------- | -------------- |
| 1/10 | 1        | 16/25      | 81/100         |
| 1/5  | 1        | 9/25       | 16/25          |
| 9/25 | 1        | 49/625     | 256/625        |

**Limite generale.** Il registro ha stati u, v nei due rami, in dimensione qualunque. Il canale lascia lo stato con peso 1 − p e applica un'isometria K con peso p. Allora, per ogni porta unitaria U,

    |guadagno con rumore − guadagno senza rumore| ≤ 2p ‖u‖ ‖v‖
    |guadagno con rumore| ≤ ‖u‖ ‖v‖    per 0 ≤ p ≤ 1

Il primo limite è raggiunto: sulla copia, con la porta X, il phase flip sposta il guadagno di 2p esatti. Il limite è scritto al quadrato, senza radici.

## L'ambiente del rumore

Il tetto 4p(1 − p) è un maggiorante. Per il bit flip sulla copia, con il registro non accessibile, la coerenza vera è zero: il blocco fuori diagonale ha traccia nulla per ogni p. Il rumore alza il tetto ma non restituisce coerenza.

Il tetto è raggiunto se l'ambiente del rumore è accessibile. Si scrive il bit flip come interazione unitaria: un'ancella parte da a|0⟩ + b|1⟩, con a² + b² = 1, e un CNOT la copia sul registro. Tracciata l'ancella, i tre blocchi del registro sono esattamente quelli del bit flip con p = b². Se invece l'ancella è accessibile e il registro resta intatto, scambiare i due stati dell'ancella dà guadagno 2ab, quindi

    V² = 4a²b² = 4p(1 − p)

Con (a, b) = (4/5, 3/5): p = 9/25 e V² = 576/625. È il valore della tabella a marginali fissati della nota precedente. Lì `Universe.DecoderRobustness.mixture_sharp` costruiva contributi compatibili senza una porta. Qui c'è la porta, per questo canale.

La stessa stima d'errore p corrisponde dunque a guadagni diversi: zero se l'ambiente del rumore è perso, 2√(p(1 − p)) se è accessibile. L'errore di un decodificatore limita il guadagno, non lo determina.

## Rumore sul sistema

Lo sfasamento del sistema con probabilità p moltiplica la coerenza per 1 − 2p. Il depolarizzante la moltiplica per 1 − q. Il bit flip la mescola con la sua coniugata.

Se p è noto, è un guadagno attenuato ma noto: g diventa (1 − 2p) g. La media di ogni quadratura è moltiplicata per 1 − 2p. I risultati a guadagno noto valgono con V² sostituito da (1 − 2p)² V²:

    4 (1 − 2ε)² ≤ n (1 − 2p)² T |z − w|²                      limite necessario
    E |ẑ − z|² = (2 − (1 − 2p)² V²) / (n (1 − 2p)² V²)        rischio, p ≠ 1/2

Il primo è il [limite adattivo sui campioni](campioni-finiti.md) con T ≥ V². Il secondo usa invece n > 0 prove indipendenti per asse (2n copie) ed è il rischio della [stima di fase](stima-fase.md) con lo stimatore calibrato sul guadagno attenuato. A p = 1/2 la coerenza è zero e la fase non è stimabile.

Se p è ignoto il caso è quello del [guadagno ignoto](guadagno-ignoto.md). Le quadrature fissano solo il prodotto (1 − 2p) g z. Rumore e guadagno non si separano: p = 1/10 con guadagno 1 e p = 0 con guadagno 4/5 danno la stessa coerenza. E p e 1 − p danno la stessa coerenza con fasi opposte: anche se il guadagno prima del rumore è reale positivo, senza conoscere il segno di 1 − 2p la fase è determinata solo a meno del segno (se la coerenza non è zero). Con argomento del guadagno ignoto permane la più generale ambiguità del prodotto.

Tre casi distinti, quindi:

- attenuazione nota: si corregge, e costa copie secondo le formule sopra;
- attenuazione ignota: si stima la coerenza, non la fase e il guadagno separati;
- stima dell'errore di un decodificatore: è solo un tetto sulla visibilità, non un guadagno.

## Evidenza e limiti

[NoiseChannels.lean](../Universe/NoiseChannels.lean) dimostra:

- i canali come coniugazioni di Pauli e le loro forme chiuse: `Universe.NoiseChannels.conj_x`, `Universe.NoiseChannels.conj_y`, `Universe.NoiseChannels.conj_z`, `Universe.NoiseChannels.bit_flip_entry`, `Universe.NoiseChannels.phase_flip_entry`, `Universe.NoiseChannels.depolarize_entry`; la traccia: `Universe.NoiseChannels.bit_flip_trace`, `Universe.NoiseChannels.phase_flip_trace`, `Universe.NoiseChannels.depolarize_trace`;
- la lettura: `Universe.NoiseChannels.bit_flip_mixing`, `Universe.NoiseChannels.phase_flip_reading`, `Universe.NoiseChannels.depolarize_mixing`, `Universe.NoiseChannels.bit_flip_copy`, `Universe.NoiseChannels.copy_laws`, `Universe.NoiseChannels.bit_flip_error`, `Universe.NoiseChannels.bit_flip_ceiling`;
- più registri: `Universe.NoiseChannels.flip_law_single`, `Universe.NoiseChannels.flip_law_nonneg`, `Universe.NoiseChannels.flip_law_total`, `Universe.NoiseChannels.flip_product`, `Universe.NoiseChannels.independent_ceiling`, `Universe.NoiseChannels.majority_error`, `Universe.NoiseChannels.majority_ceiling`, `Universe.NoiseChannels.independent_not_mixing`;
- il recupero: `Universe.NoiseChannels.copy_gain`, `Universe.NoiseChannels.bit_flip_gain`, `Universe.NoiseChannels.bit_flip_silent`, `Universe.NoiseChannels.phase_flip_gain`, `Universe.NoiseChannels.depolarize_gain`, `Universe.NoiseChannels.copy_recovery`, `Universe.NoiseChannels.mixture_perturbation`, `Universe.NoiseChannels.perturbation_tight`;
- l'ambiente del rumore: `Universe.NoiseChannels.swap_unitary`, `Universe.NoiseChannels.purified_flip`, `Universe.NoiseChannels.purified_gain`, `Universe.NoiseChannels.purified_sharp`;
- il sistema: `Universe.NoiseChannels.phase_flip_coherence`, `Universe.NoiseChannels.depolarize_coherence`, `Universe.NoiseChannels.bit_flip_coherence`, `Universe.NoiseChannels.dephased_mean`, `Universe.NoiseChannels.dephased_samples`, `Universe.NoiseChannels.dephased_risk`, `Universe.NoiseChannels.attenuation_witness`, `Universe.NoiseChannels.sign_witness`;
- i punti di controllo: `Universe.NoiseChannels.regression`, `Universe.NoiseChannels.purified_point`, `Universe.NoiseChannels.three_point`.

I limiti sui campioni riusano `Universe.AdaptivePhase.adaptive_samples` e `Universe.PhaseEstimator.phase_risk`; i tetti di lettura riusano `Universe.DecoderRobustness.error_ceiling`.

[Python](../universe/noise_channels.py) applica i canali come miscele di unitari alla matrice densità intera di sistema e registri. [I test](../tests/test_noise_channels.py) confrontano le forme chiuse con quel calcolo, su 25 operatori razionali, sette valori di p e cinque porte unitarie razionali; ricavano la legge prodotto da uno, due e tre registri; controllano l'ancella e i punti di controllo.

La nota sul [rumore su più registri](rumore-registri.md) prosegue da qui: canali su n qubit in Lean, smorzamento d'ampiezza, un bit flip fra due scritture.

Limiti:

- **Formalizzazione.** In questo modulo il canale è definito su un qubit e la legge di n registri è definita come prodotto delle leggi dei singoli. Che flip indipendenti sulla matrice densità di n qubit diano quel prodotto è ora dimostrato: `Universe.NoiseRecords.independent_flips`.
- **Due formalismi.** Le identità sui canali usano operatori su un qubit. Il limite generale usa vettori di stato e una miscela di due isometrie. Il ponte fra i due non è formalizzato: sulla copia i valori coincidono, e i test confrontano il limite con il calcolo sugli operatori.
- **Canali.** Qui solo miscele di Pauli su un qubit, e miscele di due unitari per il limite generale. Lo smorzamento d'ampiezza, non unitale, è trattato nella nota successiva con un parametro razionale (`Universe.NoiseRecords.damp_entry`, `Universe.NoiseRecords.damp_ceiling`). I canali generali in forma di Kraus sono nella nota sui [canali di Kraus](canali-kraus.md).
- **Stati dei registri.** I fattori esatti del recupero valgono per la copia, o per blocchi senza diagonale o a traccia nulla. Per registri generici resta solo il limite 2p ‖u‖ ‖v‖. Su n copie il guadagno della porta X ⊗ … ⊗ X è calcolato (`Universe.NoiseRecords.gain_power`). Il guadagno massimo dopo un canale generico è una norma di traccia e non è calcolato.
- **Tempo.** Qui il rumore agisce dopo l'interazione. Del rumore durante l'interazione è trattato un solo caso, un bit flip sul sistema fra due scritture (`Universe.NoiseRecords.interaction_flip`).
- **Porte imperfette.** La porta di recupero è unitaria ed esatta. Porte come mappe non unitarie non sono trattate.
- **Ancella.** La dilatazione ha ampiezze razionali solo se p = b² con a² + b² = 1 razionali, per esempio 9/25 e 16/25. Per p = 1/5 o 1/10 servono radici.
- **Tetti.** 4p(1 − p) e (4p(1 − p))ⁿ sono maggioranti per guadagni compatibili. Solo il primo è mostrato raggiungibile, e solo con l'ambiente del rumore accessibile.
- **Rumore ignoto.** Sono dati due testimoni di non identificabilità. Nessuno stimatore congiunto di p e della fase.

## Che cosa è noto

Bit flip, phase flip e canale depolarizzante sono materiale da manuale, come la loro azione sulle popolazioni e sulle coerenze, la complementarità fra errori di bit e di fase e la dilatazione di un canale con un'ancella. Si veda Nielsen e Chuang, _Quantum Computation and Quantum Information_, capitolo 8. Il contributo è la versione esatta su ℚ(i), il collegamento formale con il teorema sui decodificatori e con i limiti sui campioni, e i punti razionali. Non rivendichiamo priorità.
