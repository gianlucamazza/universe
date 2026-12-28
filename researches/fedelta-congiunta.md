# Fedeltà, copie reali e copie correlate

## Domanda

Le [misure collettive](misure-collettive.md) lasciavano tre punti aperti.

1. Il limite su n copie usa un numero razionale f. Che f stia sotto la fedeltà di una copia era un calcolo sulla carta.
2. L'ottimo esatto oltre due copie era noto su un solo punto, a = 3/5 e b = −3/5 con tre copie.
3. Con copie correlate il limite cade, e non c'era un limite che dipendesse dallo stato congiunto.

## Modello

Una copia è ρ(a) = [[1, conj(a)], [a, 1]] / 2, con A = |a|² e B = |b|². Un effetto E su n copie ha forma quadratica fra 0 e la norma. La somma dei due errori è W = 1 − Tr(ρ E) + Tr(σ E). Gli elementi sono razionali di Gauss.

Per un razionale λ ≥ 0 con λ² (1 − A) ≤ 1 − B il certificato è

    f = (1 + Re(conj(a) b) + λ (1 − A)) / 2,   μ = ((1 − B) − λ² (1 − A)) / 4 ≥ 0

e l'operatore del certificato è S = ρ(b) + λ adj(ρ(a)).

## Risultati

**Il certificato sta sotto la fedeltà.** La fedeltà di due stati è l'estremo inferiore di Tr(ρ S) Tr(σ S⁻¹) sugli S definiti positivi: è il teorema di Alberti. Per una matrice 2×2 vale S⁻¹ = adj(S) / det(S), e l'enunciato non ha divisioni. Per ogni S razionale definito positivo

    f det(S) ≤ Tr(ρ(a) S) Tr(ρ(b) adj(S))

Quindi f non supera il funzionale di Alberti in nessun punto razionale. Sull'operatore del certificato, senza ipotesi su λ,

    Tr(ρ(a) S) = f,   Tr(ρ(b) adj(S)) = det(S) + μ

Il funzionale vale f (1 + μ / det(S)). Con μ = 0 vale f: l'estremo è raggiunto e f è la fedeltà.

La formula chiusa F = (1 + Re(conj(a) b) + √((1 − A)(1 − B))) / 2 non è razionale in generale. Si dice con i tagli razionali della radice. Sia r ≥ 0 razionale e c(r) = (1 + Re(conj(a) b) + r) / 2.

- Se r² ≥ (1 − A)(1 − B), ogni valore del certificato ha f ≤ c(r).
- Se r² ≤ (1 − A)(1 − B) e A < 1, c(r) è un valore del certificato, con λ = r / (1 − A). Quindi c(r) det(S) ≤ Tr(ρ(a) S) Tr(ρ(b) adj(S)) per ogni S definito positivo. Vale anche per A = 1, dove r = 0.
- Se r² ≥ (1 − A)(1 − B) e A, B < 1, l'operatore S con λ = r / (1 − A) è definito positivo e ha Tr(ρ(a) S) Tr(ρ(b) adj(S)) ≤ c(r) det(S).

I tagli inferiori stanno sotto il funzionale e ogni taglio superiore è raggiunto da un S razionale. L'estremo inferiore sugli S razionali è quindi F, e f ≤ F. Il dominio è: a e b nel disco chiuso, λ ≥ 0 con μ ≥ 0, S razionale di Gauss definito positivo. Il terzo punto chiede stati misti: per uno stato puro l'estremo non è raggiunto da un S definito positivo.

| a, b     | λ   | f     | μ     | Tagli di √((1 − A)(1 − B)) | F             |
| -------- | --- | ----- | ----- | -------------------------- | ------------- |
| 3/5, 0   | 5/4 | 9/10  | 0     | 4/5, esatto                | 9/10          |
| 3/5, 0   | 1   | 41/50 | 9/100 | 4/5, esatto                | 9/10          |
| 1/2, 1/3 | 1   | 23/24 | 5/144 | fra 4/5 e 5/6              | fra 59/60 e 1 |

**Coerenze reali: l'ottimo per ogni n.** Per a = t e b = u reali le copie sono diagonali nella base X. Su n copie restano due leggi sulle 2ⁿ parole di esiti. Si misura X su ogni copia e si accetta la parola o se è più probabile sotto t che sotto u. Per ogni n, ogni coppia di razionali t e u e ogni effetto congiunto E, questa strategia ha W non maggiore di quello di E. Il suo valore è

    1 − W = ∑ₒ max(Pₜ(o) − Pᵤ(o), 0)

la distanza in variazione delle due leggi. Non serve |t| = |u|.

Per stati antipodali ±t con 0 ≤ t ≤ 1 la regola è il voto a maggioranza: si accetta se gli esiti +1 sono più degli altri. È ottimo fra tutti gli effetti congiunti per ogni n.

| n     | 1   | 2   | 3      | 4      | 5         |
| ----- | --- | --- | ------ | ------ | --------- |
| 1 − W | 3/5 | 3/5 | 99/125 | 99/125 | 2763/3125 |

La tabella è per t = 3/5. Una copia pari in più non serve. Da tre copie in su il limite 1 − (1 − κ)ⁿ non è raggiunto: per n = 5 vale 8717049/9765625, contro (2763/3125)² = 7634169/9765625. Con moduli diversi, t = 3/5 e u = 1/5 su tre copie, l'ottimo è 37/125.

**Adattive e collettive oltre due copie.** Nella famiglia reale misure locali fissate, adattive e collettive hanno lo stesso ottimo per ogni n: la strategia ottima misura X su ogni copia, senza adattare nulla. Qui non c'è separazione. Fuori dalla famiglia reale la domanda resta aperta: vedi i limiti.

**Copie correlate.** Siano ρ e σ due stati qualunque di n qubit, anche entangled. Un accoppiamento è un blocco [[ρ, C], [C†, σ]] non negativo. Con S = Tr ρ, T = Tr σ, P = Tr(ρ E), Q = Tr(σ E), per ogni effetto

    (T P − S Q)² ≤ S T (S T − |Tr C|²)

Per stati normalizzati è (1 − W)² ≤ 1 − |Tr C|². È la disuguaglianza di Fuchs e van de Graaf: il massimo di |Tr C|² sugli accoppiamenti è la fedeltà dei due stati congiunti. Il limite dipende dallo stato congiunto e non dal numero di copie.

Un blocco razionale si dà come miscela finita di coppie di vettori, Γ = ∑ w |x ⊕ y⟩⟨x ⊕ y| con pesi w ≥ 0. Allora ρ = ∑ w |x⟩⟨x|, σ = ∑ w |y⟩⟨y| e Tr C = ∑ w ⟨x, y⟩. Per due stati puri congiunti x e y, con p = ⟨x, E x⟩ e q = ⟨y, E y⟩,

    (‖y‖² p − ‖x‖² q)² ≤ ‖x‖² ‖y‖² (‖x‖² ‖y‖² − |⟨x, y⟩|²)

Il caso delle copie indipendenti è un caso particolare: l'accoppiamento è la potenza tensoriale del blocco di una copia, con Tr ρ = 1, Tr σ = fⁿ e Tr C = fⁿ. Si ritrova (1 − W)² ≤ 1 − fⁿ.

Tre preparazioni di due copie hanno le stesse marginali, di coerenza 3/5 sotto la prima ipotesi e −3/5 sotto la seconda.

| Prima ipotesi         | Seconda ipotesi         | Limite su (1 − W)² | Ottimo 1 − W |
| --------------------- | ----------------------- | ------------------ | ------------ |
| ρ(3/5) ⊗ ρ(3/5)       | ρ(−3/5) ⊗ ρ(−3/5)       | 9/25               | 3/5          |
| (3, 1, 1, 3), normato | (3, −1, −1, 3), normato | 9/25               | 3/5          |
| (3, 1, 1, 3), normato | (1, −3, −3, 1), normato | 1                  | 1            |

Nella prima riga il limite è quello [collettivo su due copie](misure-collettive.md); il limite 1 − f² darebbe 369/625. Nella seconda la sovrapposizione è 4/5 e il proiettore su |++⟩ raggiunge il limite, con P = 4/5 e Q = 1/5. Nella terza i vettori sono ortogonali e il proiettore sul primo ha W = 0. Le marginali non decidono: conta la fedeltà dello stato congiunto.

## Prova

**Certificato e Alberti.** Il blocco Γ = [[ρ(a), ρ(a) S], [S ρ(a), f ρ(b)]] è una somma di quattro termini di Kraus c |x ⊕ z⟩⟨x ⊕ z|. Sia M definito positivo e D = det(M). Per ogni razionale t e ogni coppia (x, z)

    t² D ⟨x, M x⟩ − 2 t D Re⟨x, z⟩ + ⟨z, adj(M) z⟩ = ⟨z − t M x, adj(M) (z − t M x)⟩ ≥ 0

perché adj(M) M = D e adj(M) è non negativa. Sommando sui quattro termini, con u = Tr(ρ(a) M) e v = Tr(ρ(b) adj(M)),

    t² D u − 2 t D f + f v ≥ 0

Con t = f / u si ottiene f (v − f D / u) ≥ 0, cioè f D ≤ u v. Non servono radici: è Cauchy–Schwarz con M e la sua inversa.

Sul certificato le due tracce si calcolano. Tr(ρ(b) adj(S)) − det(S) = μ segue da det(X + Y) = det(X) + det(Y) + Tr(X adj(Y)).

**Tagli.** Da λ² (1 − A) ≤ 1 − B segue (λ (1 − A))² ≤ (1 − A)(1 − B) ≤ r², quindi λ (1 − A) ≤ r. Viceversa, se r² ≤ (1 − A)(1 − B) e A < 1, λ = r / (1 − A) soddisfa il vincolo. Se r² ≥ (1 − A)(1 − B) lo stesso λ dà μ ≤ 0 e il funzionale scende sotto c(r).

**Coerenze reali.** La traccia contro n copie è la somma sulle parole dei pesi per la forma di E sul vettore prodotto, che sta fra 0 e 2ⁿ. Termine per termine la regola di verosimiglianza prende il massimo. L'effetto della strategia è definito per ricorsione sulla prima copia, |+⟩⟨+| ⊗ (…) + |−⟩⟨−| ⊗ (…): la sua forma su v è metà della forma del ramo + su v₀ + v₁ più metà di quella del ramo − su v₀ − v₁, e la norma si spezza allo stesso modo.

Per il voto a maggioranza siano p = (1 + t)/2 ≥ q = (1 − t)/2. Una parola con k esiti +1 e m esiti −1 ha pesi pᵏ qᵐ e qᵏ pᵐ. Il segno della differenza è quello di k − m: si prova per induzione sulla parola l'enunciato con due esponenti in più, pⁱ qʲ da una parte e qⁱ pʲ dall'altra.

**Copie correlate.** Per ogni effetto E e ogni coppia di scalari s, t la forma di E su s x + t y è non negativa. Sommando con i pesi, la matrice 2×2 delle tracce di E contro i quattro blocchi è non negativa. Lo stesso vale per I − E. Con Z la traccia del blocco misto,

    |Z|² ≤ P Q,   |Tr C − Z|² ≤ (S − P)(T − Q)

Dividendo per S e T si torna alla disuguaglianza già usata per le copie indipendenti. L'ipotesi sull'accoppiamento è solo questa positività contro gli effetti, più l'additività sul complemento: per le potenze tensoriali la dà la contrazione di una copia alla volta.

## Evidenza e limiti

- [CollectiveFidelity.lean](../Universe/CollectiveFidelity.lean): `Universe.CollectiveFidelity.alberti_lower` per ogni S definito positivo; sul certificato `Universe.CollectiveFidelity.alberti_cert`, `Universe.CollectiveFidelity.alberti_attained` e `Universe.CollectiveFidelity.certDet_pos`. I tagli: `Universe.CollectiveFidelity.certificate_le_cut`, `Universe.CollectiveFidelity.certificate_exact`, `Universe.CollectiveFidelity.cut_certificate`, `Universe.CollectiveFidelity.alberti_cut` e `Universe.CollectiveFidelity.alberti_cut_upper`. Il passo centrale è `Universe.CollectiveFidelity.kraus_alberti`, da `Universe.CollectiveFidelity.shift_form` e `Universe.CollectiveFidelity.hform_nonneg`. Punti di controllo: `Universe.CollectiveFidelity.fidelity_points`.
- [CollectiveCommuting.lean](../Universe/CollectiveCommuting.lean): `Universe.CollectiveCommuting.commuting_optimum` per ogni n e ogni coppia reale, `Universe.CollectiveCommuting.majority_optimum` per gli stati antipodali. La strategia è `Universe.CollectiveCommuting.xdiag`: è un effetto per `Universe.CollectiveCommuting.xdiag_effect` e ha il valore di `Universe.CollectiveCommuting.xdiag_error`. Il segno dei pesi è in `Universe.CollectiveCommuting.wt_excess`. Punti di controllo: `Universe.CollectiveCommuting.majority_points` e `Universe.CollectiveCommuting.unequal_real_point`.
- [CollectiveCorrelated.lean](../Universe/CollectiveCorrelated.lean): `Universe.CollectiveCorrelated.coupling_bound` per ogni accoppiamento, con la forma omogenea `Universe.CollectiveCorrelated.fuchs_scaled`. Le miscele sono accoppiamenti per `Universe.CollectiveCorrelated.ensemble_coupling`, da cui `Universe.CollectiveCorrelated.correlated_fidelity` e `Universe.CollectiveCorrelated.pure_joint`. Le copie indipendenti: `Universe.CollectiveCorrelated.product_coupling` e `Universe.CollectiveCorrelated.joint_fidelity_coupling`. Le tre preparazioni: `Universe.CollectiveCorrelated.twin_marginals`, `Universe.CollectiveCorrelated.entangled_orthogonal` e `Universe.CollectiveCorrelated.entangled_overlap`.
- [Python](../universe/collective_joint.py) costruisce il funzionale di Alberti, i tagli, la strategia X con una regola, le miscele e il blocco. [I test](../tests/test_collective_joint.py) confrontano il funzionale con l'inversa calcolata per eliminazione, provano f sotto il funzionale su S casuali, i tagli su undici coppie con moduli diversi, stati uguali e stato nullo, e un controllo indipendente: il taglio inferiore non supera la fedeltà classica delle leggi sugli esiti di effetti casuali. Per le coerenze reali confrontano la regola con la distanza in variazione binomiale e con la somma di proiettori di [collective_tightness](../universe/collective_tightness.py) per n da 1 a 4, e il voto a maggioranza per n da 1 a 6. Per le copie correlate provano il limite su effetti casuali e su misure a tre esiti, la positività del blocco, il caso prodotto su due copie e due controlli indipendenti: la fedeltà classica degli esiti e il funzionale di Alberti a 4 dimensioni su S casuali.

Limiti:

- **Fedeltà.** La fedeltà è presa come estremo inferiore di Alberti. Che questo coincida con la definizione di Uhlmann, (Tr √(√ρ σ √ρ))², è teoria nota e non è formalizzato: in Lean non ci sono radici di matrici. L'enunciato dimostrato riguarda gli S razionali di Gauss; l'estremo sugli S complessi è lo stesso per continuità, ed è un argomento sulla carta. Tutto questo è per una copia. Su n copie il teorema usa fⁿ, e che la fedeltà di n copie sia Fⁿ è la moltiplicatività, nota e non formalizzata: resta dimostrato il limite 1 − fⁿ, non che fⁿ sia sotto la fedeltà di n copie nel senso di Alberti a 2ⁿ dimensioni.
- **Stati puri.** Con A = 1 o B = 1 il taglio superiore non è raggiunto da un S definito positivo: `Universe.CollectiveFidelity.alberti_cut_upper` chiede A, B < 1. Il valore f è comunque esatto, perché μ non entra in f quando A = 1.
- **Ottimo oltre due copie.** L'ottimo esatto per ogni n è dimostrato solo per coerenze reali, dove gli stati commutano. Per stati misti che non commutano e n = 3 c'è un punto, (1 ± i)/2, nella [separazione collettiva](separazione-collettiva.md), con un maggiorante (`Universe.CollectiveSeparation.joint_spectrum`) e un effetto razionale vicino, non l'ottimo esatto. Non c'è una formula. Una formula richiede gli autovalori di ρ(a)ⁿ − ρ(b)ⁿ, che non sono razionali; su due copie li sostituiva una decomposizione di rango due che non c'è per n ≥ 3.
- **Separazione fra adattive e collettive.** È dimostrata su tre copie in `Universe.CollectiveSeparation.separation`, nella [separazione collettiva](separazione-collettiva.md): il maggiorante sulle strategie adattive viene dalla rilassazione PPT, con un certificato duale razionale. Quanto segue è l'ostacolo come era visto prima. Una separazione su un punto razionale chiede due cose. La prima è un effetto congiunto con un valore esatto, che si può esibire. La seconda è un maggiorante su tutte le strategie adattive di tre quadrature: l'ultimo passo è un ottimo di una copia, |p a − (1 − p) b| / 2, con una radice che dipende dagli esiti precedenti, e i passi prima massimizzano somme di queste radici su una direzione continua. Qui non c'è un certificato razionale per questo massimo. Il limite adattivo già dimostrato, 1 − (1 − κ)ⁿ, vale anche per le misure collettive e non separa. Per stati puri è noto che le misure adattive raggiungono l'ottimo collettivo ([Acín e altri](https://arxiv.org/abs/quant-ph/0410097)), con direzioni non razionali; per stati misti il confronto numerico è in [Higgins e altri](https://arxiv.org/abs/1012.3525). Nessuno dei due è formalizzato.
- **Copie correlate.** Il limite vale per l'accoppiamento esibito. Che esista un accoppiamento con |Tr C|² uguale alla fedeltà è il teorema di Uhlmann, non formalizzato; con elementi razionali in generale si resta sotto. Che ogni blocco razionale non negativo sia una miscela di coppie di vettori segue dall'eliminazione di Gauss e non è un teorema qui. Il limite non è stretto per stati misti: per la miscela classica delle [misure collettive](misure-collettive.md) un accoppiamento razionale dà 91/100, la fedeltà esatta darebbe 22/25, l'ottimo è 16/25. Le marginali delle tre preparazioni sono verificate per quei vettori; non c'è un enunciato generale che leghi il limite alla correlazione fra le copie.
- **Regole.** Le regole a valori in [0, 1] sono regole casuali e sono coperte da `Universe.CollectiveCommuting.xdiag_effect`. Le ipotesi sono due e i prior uguali.

Sono risultati standard. Il funzionale è quello di Alberti (Lett. Math. Phys. 7, 1983); la disuguaglianza fra distanza e fedeltà è di [Fuchs e van de Graaf](https://arxiv.org/abs/quant-ph/9712042); l'ottimo per stati che commutano è la distanza in variazione, raggiunta dal test di verosimiglianza, cioè il limite di Helstrom per stati diagonali; il blocco non negativo con i due stati sulla diagonale è la forma semidefinita della fedeltà. Il contributo è la versione esatta sui razionali di Gauss, senza radici né autovalori: i tagli razionali dell'estremo di Alberti, l'ottimo della famiglia reale per ogni n e il limite per uno stato congiunto dato da una miscela razionale. Non rivendichiamo priorità.
