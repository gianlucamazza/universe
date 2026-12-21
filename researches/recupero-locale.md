# Recupero locale con ampiezze complesse

## Modello

Il sistema è proporzionale a ∣0⟩u + z∣1⟩v. I rami u e v hanno ampiezze arbitrarie in ℚ(i) e vivono su k siti accessibili A e su un resto inaccessibile B. Un intervento applica un operatore W ai siti di A, controllato dal sistema. L'elemento (1,0) della matrice ridotta del sistema vale allora z⟨u∣W v⟩, a meno della normalizzazione. Chiamiamo **segnale** il numero ⟨u∣W v⟩.

Scriviamo u = ∑ₐ ∣a⟩ ⊗ uₐ, con a parola su A e uₐ vettore su B, e analogamente v. Ogni segnale dipende solo dalla **matrice di Gram** del resto:

G(a, a′) = ⟨uₐ, vₐ′⟩, ⟨u∣W v⟩ = ∑ W(a, a′) G(a, a′).

Il peso ∑ ∣G∣² coincide con Tr(ρᵤ ρᵥ), dove ρᵤ e ρᵥ sono gli stati ridotti dei due rami su B. G è nulla esattamente quando i due ridotti hanno supporti ortogonali. In tal caso una misura su B distingue i rami senza errore, e B è un registro perfetto.

## Teorema

Per ogni k e ogni coppia di rami sono equivalenti le seguenti condizioni.

1. Qualche operatore su A, unitario o no, produce un segnale non nullo.
2. Qualche stringa di Pauli su A produce un segnale non nullo.
3. Qualche stringa di Pauli controllata rende la fase z identificabile dal segnale.
4. B non è un registro perfetto, cioè Tr(ρᵤ ρᵥ) ≠ 0.

La prova è un'identità di Parseval. Le 4ᵏ stringhe di Pauli sono una base ortogonale degli operatori su A, quindi

∑ₚ ∣⟨u∣P v⟩∣² = 2ᵏ ∑ ∣G∣² = 2ᵏ Tr(ρᵤ ρᵥ).

Su un solo qubit è la legge del parallelogramma ∣a + b∣² + ∣a − b∣² = 2∣a∣² + 2∣b∣², applicata alle coppie (I, Z) e (X, XZ). L'induzione sui qubit la estende a k. Se G = 0, ogni segnale è nullo. Se G ≠ 0, la somma è positiva e qualche termine è diverso da zero. Il massimo supera la media, perciò la stringa migliore soddisfa

2ᵏ ∣⟨u∣P v⟩∣² ≥ Tr(ρᵤ ρᵥ).

Con guadagno g ≠ 0 la mappa z ↦ g z è iniettiva su ℚ(i), perché ∣g z∣² = ∣g∣² ∣z∣². Il guadagno è noto a chi conosce la scrittura.

In [Lean](../Universe/LocalRecovery.lean) gli enunciati sono `Universe.LocalRecovery.parseval`, `Universe.LocalRecovery.pauli_iff`, `Universe.LocalRecovery.recovery_iff`, `Universe.LocalRecovery.identification_iff` e `Universe.LocalRecovery.best_string`. `Universe.LocalRecovery.signal` collega il segnale degli stati alla loro matrice di Gram, e `Universe.LocalRecovery.state_iff` è il criterio scritto sugli stati. `Universe.LocalRecovery.sig_pair` identifica ogni stringa con la sua matrice, e `Universe.LocalRecovery.pair_blind` esclude ogni operatore quando G = 0. `Y` indica XZ, che differisce da Y per la fase −i e lascia invariati i moduli.

## Interferenza distruttiva

Con soli flip il segnale è ∑ₐ G(a, a ⊕ d). Termini non nulli possono cancellarsi. È ciò che accade nella parità con segno di [RecordReversal](inversione-registri.md). Con il primo registro accessibile, G vale −1 e 1 fuori diagonale. Il flip X somma i due termini e dà zero, mentre XZ li sottrae e dà 2 (`Universe.LocalRecovery.flips_cancel`, `Universe.LocalRecovery.phase_flip_survives`). Il peso ∑ ∣G∣² non dipende dalla base. Perciò, quando una stringa si annulla per cancellazione, il peso si ritrova su un'altra.

Per ampiezze non negative non può esserci cancellazione. G(a, a′) = ∑_b u(a, b) v(a′, b) è positivo esattamente quando i supporti hanno parole che coincidono fuori da A. Il criterio coincide allora con quello di [FragmentCriterion](criterio-frammenti.md): A interseca ogni frammento perfetto. I test lo confrontano caso per caso, e il guadagno dei flip coincide con il segnale delle stringhe di soli X.

## Recupero integrale

Il criterio riguarda il primo segnale non nullo. Il recupero a visibilità uno è più esigente. Per rami normalizzati e W unitario, ∣⟨u∣W v⟩∣ = 1 richiede W v = λ u. Poiché W agisce solo su A, i ridotti su B devono coincidere, ρᵤ = ρᵥ. Il converso segue dall’equivalenza unitaria delle purificazioni ed è ora [dimostrato su ℚ(i)](recupero-integrale.md). La visibilità massima su tutti gli unitari di A è la fedeltà tra ρᵤ e ρᵥ, che in generale richiede radici quadrate e non è esprimibile in ℚ(i). Il modello non la prova.

Le stringhe di Pauli non bastano per il recupero integrale. Nel triangolo di FragmentCriterion, con accesso a tutti e tre i siti, il resto è vuoto e ρᵤ = ρᵥ = 1. La riflessione di Householder che scambia v e ∣000⟩ ha entrate razionali e dà visibilità 1. La migliore stringa di Pauli dà invece ∣g∣² = 4/9, sopra il minimo garantito 1/8.

## Verifica

[Python](../universe/local_recovery.py) calcola segnali, matrici di Gram e stati ridotti con razionali di Gauss esatti. [I test](../tests/test_local_recovery.py) controllano su 8512 casi l'identità di Parseval, l'uguaglianza tra peso e Tr(ρᵤ ρᵥ) calcolata dalle matrici ridotte, il criterio e il limite della stringa migliore. I casi comprendono tutte le coppie a un sito con ampiezze 0, ±1, ±i, un campione a due siti e uno a tre siti con ampiezze miste. In 106 casi i soli flip si annullano e una stringa con Z recupera il segnale. Un test separato ricostruisce lo stato congiunto e verifica che l'elemento (1,0) del sistema sia z⟨u∣P v⟩.

## Confini

Il criterio vale per un intervento fisso, noto e controllato dal sistema. Non tratta rumore né statistica finita. [Zurek, eq. 8](https://arxiv.org/abs/quant-ph/9805065) usa le trasformazioni locali di Pauli per misurare la ridondanza. Qui le stesse stringhe danno il criterio esatto del primo segnale, e la loro ortogonalità ne dà un limite quantitativo. Restano aperte la soglia di visibilità ottimale con repertori razionali e la statistica finita. I nuovi teoremi restano sperimentali e fuori dal certificato 2.0.
