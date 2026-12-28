# Tre copie: misure locali contro congiunte, e moduli diversi

## Domanda

La [fedeltà congiunta](fedelta-congiunta.md) lasciava aperti tre punti delle [misure collettive](misure-collettive.md).

1. Per stati misti che non commutano e tre copie non c'era né l'ottimo né un confronto fra misure adattive e misure congiunte.
2. Per moduli diversi il limite lineare usava il termine ||a|² − |b|²|, quello del moltiplicatore λ = 1, e le copie avevano tutte la stessa coerenza.
3. Le misure con più esiti erano ridotte a un effetto, ma senza un confronto fra misure locali con più esiti e misure congiunte.

## Modello

Una copia è ρ(a) = [[1, conj(a)], [a, 1]] / 2, con A = |a|². Un effetto E su n copie ha forma quadratica fra 0 e la norma. La somma dei due errori è W = 1 − Tr(ρ E) + Tr(σ E), e il guadagno è 1 − W. Gli elementi sono razionali di Gauss.

Per i punti 1 e 3 le ipotesi sono a = x + i y e b = x − i y con y ≥ 0, su tre copie. Per x ≠ 0 e y ≠ 0 gli stati sono misti quando x² + y² < 1 e non commutano.

Tre classi di misure locali.

- **Alberi.** Sulla prima copia si misura una quadratura di direzione c, con |c| = 1; la direzione sulla copia successiva dipende dagli esiti. Alla fine una foglia dà la probabilità di decidere a. Le copie sono misurate in ordine fissato.
- **Prodotti.** Una misura con un numero qualunque di esiti, i cui elementi sono multipli di proiettori su vettori prodotto, con una regola qualunque.
- **PPT.** Un effetto E è PPT se E e ogni sua trasposta parziale su una copia sono effetti. Su tre copie le trasposte su due copie sono le trasposte complete di quelle su una, quindi non aggiungono condizioni.

Alberi e prodotti danno effetti PPT. PPT è una condizione più larga: il limite dimostrato per gli effetti PPT vale quindi per le misure locali, non viceversa.

## Risultati

**Ottimo locale.** Se y² + 2 x² ≤ 1, ogni effetto PPT su tre copie ha

    1 − W ≤ y (3 − y²) / 2

Il valore è raggiunto misurando Y su ogni copia e decidendo a maggioranza. Il voto è anche una misura prodotto a otto esiti con elementi di rango uno, con lo stesso valore (`Universe.CollectiveSeparation.majorityPovm_value`). Quindi nella regione misure fissate, adattive, prodotto con più esiti e PPT hanno lo stesso ottimo (`Universe.CollectiveSeparation.local_optimum`, `Universe.CollectiveSeparation.product_optimum`). L'adattività non aiuta e nemmeno gli esiti in più.

**Separazione.** Sul punto a = (1 + i)/2, b = (1 − i)/2 l'ottimo locale è 11/16. Un proiettore razionale di rango quattro dà 1 − W = 1217/1744, cioè W = 527/1744 contro 5/16. La differenza è 9/872.

**Ottimo congiunto sullo stesso punto.** Sono tre enunciati distinti.

- _Maggiorante._ Per ogni effetto razionale esiste un razionale Y con 1 − W ≤ 1/8 + Y e 64 Y² ≤ 21. Sui reali questo è 1 − W ≤ (1 + √21)/8 ≈ 0,69782.
- _Raggiungibilità razionale._ 21 non è un quadrato razionale. Per ogni razionale r ≥ 0 con r² ≥ 21 vale 1 − W < (1 + r)/8, con disuguaglianza stretta: nessun effetto razionale raggiunge l'estremo. Senza il taglio r, per ogni effetto razionale con G = 1 − W vale 8 G − 1 ≤ 0 oppure (8 G − 1)² < 21 (`Universe.CollectiveSeparation.joint_strict`). Segue dal maggiorante e dal fatto che il guadagno di un effetto razionale è razionale.
- _Approssimazione._ Il proiettore razionale ha G = 1217/1744 con 21 − 1/10000 < (8 G − 1)² < 21. È un solo punto: non c'è un teorema per ogni ε.

Che l'estremo sia raggiunto sui complessi, dal proiettore sulla parte positiva di Δ = ρ(a)³ − ρ(b)³, è l'ottimo di Helstrom: gli autovalori di Δ sono ±(1/4 + √21/16), ±(√21/16 − 1/4) e ±1/16 due volte. In Lean c'è la decomposizione razionale che li determina, non la radice.

| misura                             | 1 − W           | valore   |
| ---------------------------------- | --------------- | -------- |
| una copia, Y                       | 1/2             | 0,5      |
| tre copie, Y e maggioranza         | 11/16           | 0,6875   |
| tre copie, ogni effetto PPT        | ≤ 11/16         | 0,6875   |
| tre copie, proiettore razionale    | 1217/1744       | 0,69782… |
| tre copie, ogni effetto, sui reali | ≤ (1 + √21)/8   | 0,69782… |
| limite della fedeltà, 1 − (1 − κ)³ | radice di 37/64 | 0,7603…  |

L'ultima riga è il limite di `Universe.CollectiveCopies.joint_copies` con κ = 1/4: vale ma non è stretto.

**Fuori dalla regione.** La condizione y² + 2 x² ≤ 1 serve al certificato: fuori alcuni pesi sono negativi. Sul punto a = (9 + 3 i)/10, fuori dalla regione, un albero adattivo con direzioni razionali dà 4719/10000 contro 873/2000 della maggioranza su Y. Quindi la formula y (3 − y²)/2 non è l'ottimo locale ovunque.

**Moduli diversi.** Con A = |a|² e B = |b|² il certificato di `Universe.CollectiveTightness.joint_fidelity` vale per ogni λ ≥ 0 con λ² (1 − A) ≤ 1 − B. La scelta

    λ = 2 (1 − B) / (2 − A − B)

è razionale, simmetrica e non chiede di sapere quale stato è più puro. Allora λ (1 − A) è la media armonica di 1 − A e 1 − B, e

    1 − f = |a − b|² / 4 + (A − B)² / (4 (2 − A − B))

Per ogni effetto congiunto su n copie indipendenti (1 − W)² ≤ 1 − fⁿ, quindi

    4 (1 − W)² ≤ n (|a − b|² + (A − B)² / (2 − A − B))

Confronto esatto con gli altri limiti.

- Per |a| = |b| il secondo termine è zero: si ritrova il teorema di uguale modulo.
- Il secondo termine non supera |A − B|: il limite lineare con λ = 1 ne segue.
- Nessun moltiplicatore ammesso scende sotto |a − b|² / 4 + (A − B)² / (8 (2 − A − B)). Il termine del modulo è quindi al più il doppio di quello di ogni moltiplicatore razionale ammesso (`certificate_floor`); il confronto con la fedeltà esatta chiede un limite su moltiplicatori reali ed è solo su carta.
- Se A, B ≤ T < 1 allora (1 − T) · 4 (1 − W)² ≤ n (1 + T) |a − b|². Lontano dagli stati puri il limite torna quadratico nella sola distanza, con una costante che diverge per T → 1.

| a = 3/5, b = 0          | 1 − f |
| ----------------------- | ----- |
| fedeltà esatta, λ = 5/4 | 1/10  |
| moltiplicatore armonico | 9/82  |
| λ = 1, limite lineare   | 9/50  |

Se entrambi gli stati sono puri il denominatore è zero. In Lean la divisione per zero dà zero, e la formula resta vera: λ = 0 e 1 − f = |a − b|² / 4.

**Copie con coerenze diverse.** Le copie possono avere ciascuna la sua coppia (aᵢ, bᵢ) e il suo moltiplicatore λᵢ. Per ogni effetto congiunto

    (1 − W)² ≤ 1 − ∏ fᵢ ≤ Σ (1 − fᵢ)

L'ipotesi è che ogni copia sia ammissibile: |aᵢ|² ≤ 1, |bᵢ|² ≤ 1, λᵢ ≥ 0 e λᵢ² (1 − |aᵢ|²) ≤ 1 − |bᵢ|². Sotto questa ipotesi ogni infedeltà 1 − fᵢ è non negativa (`Universe.CollectiveHarmonic.infidelity_nonneg`), e le due disuguaglianze sono `Universe.CollectiveHarmonic.joint_independent`, `Universe.CollectiveHarmonic.fidL_linear_admissible` e `Universe.CollectiveHarmonic.independent_samples_admissible`.

Con il moltiplicatore armonico su ogni copia è il limite 1 − ∏ (1 − kᵢ) con kᵢ diversi. Su copie uguali si ritrova 1 − fⁿ.

## Prova

**Dualità.** Il guadagno è lineare nell'effetto: 1 − W = Tr(Δ E). Si scrive

    Δ = Σ_t s_t w_t (|x_t⟩⟨x_t|)^Γ_t

con segni s_t = ±1, pesi w_t ≥ 0 e Γ_t l'identità o la trasposta su una copia. La trasposta parziale passa da un fattore all'altro della traccia, quindi Tr(Δ E) = Σ_t s_t w_t ⟨x_t, E^Γ_t x_t⟩. Se E è PPT ogni forma sta fra 0 e ⟨x_t, x_t⟩: i termini positivi valgono al più w_t ⟨x_t, x_t⟩ e quelli negativi al più zero.

**Il certificato.** Nella base Y, non normalizzata, la lettera 0 è (1, i) e la lettera 1 è (i, 1); un vettore prodotto ha norma quadra 8. Ci sono otto blocchi: uno senza trasposta e uno per ogni copia trasposta, ciascuno con segno + e −. Il blocco positivo senza trasposta usa la parola w = 000 e le tre parole a distanza uno:

- peso y/64 su |w⟩ + x (|w₀⟩ + |w₁⟩ + |w₂⟩),
- peso y (1 + y²)/128 su |w⟩,
- peso y (1 − y² − 2 x²)/128 su ciascun |wⱼ⟩.

Il blocco trasposto sulla copia m usa le stesse parole con la lettera m scambiata, e i blocchi negativi le parole complementari. I pesi sono non negativi esattamente nella regione. Ogni blocco positivo vale y (1 + 3 x²)/8 + y (1 + y²)/16 + 3 y (1 − y² − 2 x²)/16 = y (3 − y²)/8: i termini in x² si cancellano. I blocchi positivi sono quattro, e la somma è y (3 − y²)/2. L'identità con Δ è polinomiale in x e y: in Lean si confrontano i quattro coefficienti, di 1, x, x² e y², su tutte le coppie di indici.

**Alberi e prodotti.** La trasposta sulla prima copia di un albero è l'albero con la direzione coniugata nella radice; sulle altre copie si scende nei rami. Per i prodotti, la trasposta parziale di un proiettore su un vettore prodotto è il proiettore sul vettore con un fattore coniugato. Gli elementi trasposti sommano ancora all'identità, quindi ogni somma parziale è un effetto.

**Ottimo congiunto.** Sul punto (1 ± i)/2 ci sono otto vettori razionali ortogonali. Quattro sono autovettori di Δ con autovalori ±1/16. Gli altri quattro generano due piani invarianti; sul primo Δ ha traccia 1/2 e determinante −5/256, sul secondo traccia −1/2 e lo stesso determinante. Sia φ₁, φ₂ la forma di E sui due vettori di un piano, normalizzata, e r la parte reale dell'elemento misto. Sia

    H = (φ₁ + φ₂ − 1)/4 + α (φ₁ − φ₂) + 2 m r

con α² + m² P = 21/256 e P il prodotto delle due norme. Il primo piano contribuisce H₁ + 1/4 e il secondo −H₂ − 1/4. Da E ≥ 0 e I − E ≥ 0 seguono r² ≤ P φ₁ φ₂ e r² ≤ P (1 − φ₁)(1 − φ₂). Con u = |φ₁ + φ₂ − 1| e X = α (φ₁ − φ₂) + 2 m r, Cauchy–Schwarz dà X² ≤ (21/256)(1 − u)², e poi

    (1 − u)(u/4)² + u X² − u (1 − u)(u/4 + X)² = ((1 − u) u/4 − u X)² ≥ 0

dà H² ≤ 21/256. I quattro autovettori contribuiscono al più 1/8. I due piani danno Y = H₁ − H₂, e Y² ≤ 2 H₁² + 2 H₂² ≤ 21/64. Non servono radici.

**Nessuna radice di 21.** Se a² = 21 b² con b > 0 allora 3 divide a, poi 3 divide b, e si scende.

**Moltiplicatore armonico.** Con p = 1 − A e q = 1 − B, λ = 2 q/(p + q) e λ² p ≤ q equivale a 4 p q ≤ (p + q)², cioè (p − q)² ≥ 0. Allora λ p = 2 p q/(p + q), e 1 − f − |a − b|²/4 = (p + q)/4 − p q/(p + q) = (p − q)²/(4 (p + q)). Per il minorante: da (p + q − 2 λ p)² ≥ 0 e (λ p)² ≤ p q segue 4 (p + q) λ p ≤ (p + q)² + 4 p q, cioè λ p ≤ (p + q)/2 − (p − q)²/(4 (p + q)). Per gli stati misti: (A − B)² ≤ |a − b|² |a + b|² ≤ 2 (A + B) |a − b|² ≤ 4 T |a − b|², e 2 − A − B ≥ 2 (1 − T).

**Coerenze diverse.** La prova per copie uguali contrae una copia alla volta con un blocco 2×2 non negativo. Lo stesso passo vale con un blocco diverso per ogni copia: le tracce dei blocchi misti si moltiplicano e danno ∏ fᵢ.

## Evidenza e limiti

- [CollectiveSeparation.lean](../Universe/CollectiveSeparation.lean), dualità: `Universe.CollectiveSeparation.dual_bound` per ogni lista di termini, con `Universe.CollectiveSeparation.PPT`, `Universe.CollectiveSeparation.lin_tw` e `Universe.CollectiveSeparation.gain_lin`.
- Il certificato: `Universe.CollectiveSeparation.cert_eq`, da `Universe.CollectiveSeparation.cert_poly`, `Universe.CollectiveSeparation.delta_poly` e `Universe.CollectiveSeparation.coef_all`; i pesi in `Universe.CollectiveSeparation.cert_weights` e il valore in `Universe.CollectiveSeparation.cert_cap`. Il limite è `Universe.CollectiveSeparation.ppt_bound`.
- Misure locali: `Universe.CollectiveSeparation.tree_effect`, `Universe.CollectiveSeparation.tree_ppt` e `Universe.CollectiveSeparation.adaptive_bound` per gli alberi; `Universe.CollectiveSeparation.product_povm_ppt` e `Universe.CollectiveSeparation.product_povm_bound` per le misure prodotto con più esiti, da `Universe.CollectiveSeparation.povm_ppt`. Il voto: `Universe.CollectiveSeparation.majority_value` e `Universe.CollectiveSeparation.local_optimum`; come misura prodotto, `Universe.CollectiveSeparation.majorityPovm_valid`, `Universe.CollectiveSeparation.majorityPovm_product`, `Universe.CollectiveSeparation.majorityPovm_value` e `Universe.CollectiveSeparation.product_optimum`.
- Separazione: `Universe.CollectiveSeparation.joint_beats` e `Universe.CollectiveSeparation.separation`, con `Universe.CollectiveSeparation.joint_effect`.
- Ottimo congiunto: `Universe.CollectiveSeparation.joint_spectrum`, da `Universe.CollectiveSeparation.spec_eq`, `Universe.CollectiveSeparation.pair_psd` e `Universe.CollectiveSeparation.level`; poi `Universe.CollectiveSeparation.joint_cut` e `Universe.CollectiveSeparation.joint_strict` con `Universe.CollectiveSeparation.no_root21`, e `Universe.CollectiveSeparation.joint_near`.
- Fuori dalla regione: `Universe.CollectiveSeparation.majority_not_optimal`.
- [CollectiveHarmonic.lean](../Universe/CollectiveHarmonic.lean): `Universe.CollectiveHarmonic.harmonic_valid`, `Universe.CollectiveHarmonic.harmonic_infidelity`, `Universe.CollectiveHarmonic.joint_harmonic` e la forma lineare `Universe.CollectiveHarmonic.joint_harmonic_samples`. I confronti: `Universe.CollectiveHarmonic.modulus_equal`, `Universe.CollectiveHarmonic.modulus_le`, `Universe.CollectiveHarmonic.certificate_floor` e `Universe.CollectiveHarmonic.mixed_samples`. Più esiti: `Universe.CollectiveHarmonic.povm_harmonic`. Punto di controllo: `Universe.CollectiveHarmonic.harmonic_point`.
- Coerenze diverse: `Universe.CollectiveHarmonic.joint_independent` e `Universe.CollectiveHarmonic.independent_samples_admissible`, da `Universe.CollectiveHarmonic.infidelity_nonneg` e `Universe.CollectiveHarmonic.independent_samples`, con `Universe.CollectiveHarmonic.quads`, `Universe.CollectiveHarmonic.harmonic_admissible` e `Universe.CollectiveHarmonic.errorL_replicate`. Punto di controllo: `Universe.CollectiveHarmonic.independent_point`.
- [Python](../universe/collective_separation.py) costruisce la trasposta parziale, il test PPT per eliminazione, il certificato, gli alberi e le misure prodotto. [I test](../tests/test_collective_separation.py) confrontano il certificato con la differenza degli stati su undici punti, dentro e fuori dalla regione, con stati uguali (y = 0), stato nullo e uno stato puro. Provano il limite su alberi casuali e su misure prodotto a 64 esiti. Un controllo indipendente è la ricerca esaustiva sugli alberi con direzioni in una griglia di otto direzioni razionali: dentro la regione il massimo è il valore della maggioranza. Per l'ottimo congiunto verificano gli autovettori, traccia e determinante dei due piani invarianti, e il taglio su effetti casuali.
- [Python](../universe/collective_harmonic.py) calcola il moltiplicatore e i limiti. [I test](../tests/test_collective_harmonic.py) confrontano la forma chiusa con il certificato di [collective_tightness](../universe/collective_tightness.py) su tredici coppie, con moduli diversi, due stati puri, stati uguali e stato nullo; provano il limite su effetti casuali per n da 0 a 3, il minorante su una griglia di moltiplicatori ammessi, e le copie con coerenze diverse su effetti casuali.

Limiti:

- **Regione.** Il limite PPT è dimostrato per y² + 2 x² ≤ 1. Fuori il certificato non vale. Sul punto (9 + 3 i)/10 la maggioranza su Y non è l'ottimo locale; l'ottimo locale fuori dalla regione non è noto. Sul punto (3 + i)/4 la ricerca sulla griglia di otto direzioni dà 47/128, il valore della maggioranza, e non c'è un maggiorante.
- **Un punto per la separazione.** La separazione è dimostrata sul punto (1 ± i)/2. Nella regione l'ottimo locale è noto per ogni x e y; l'ottimo congiunto no, perché gli autovalori di Δ dipendono da x e y con radici. Che la separazione valga su tutta la regione con x ≠ 0, y ≠ 0 e stati misti è indicato solo da un'esplorazione numerica fuori dal repository.
- **Classe locale.** Gli alberi misurano le copie in ordine fissato con quadrature a due esiti. Le misure prodotto coprono un numero qualunque di esiti, ma con elementi di rango uno; un elemento prodotto di rango più alto è somma di elementi di rango uno, e questo passo non è un teorema qui. Non c'è una definizione di LOCC in Lean: gli enunciati riguardano alberi, misure prodotto ed effetti PPT. Come il limite congiunto, anche quello locale è su effetti e direzioni razionali di Gauss.
- **Ottimo congiunto.** In Lean il maggiorante è sugli effetti razionali di Gauss. Sui complessi vale lo stesso argomento, sulla carta. Che (1 + √21)/8 sia raggiunto sui complessi è l'ottimo di Helstrom, non formalizzato. L'approssimazione razionale è un punto, non una successione.
- **Solo tre copie.** Per n ≥ 4 non c'è né un limite locale né un ottimo congiunto per stati che non commutano.
- **Moduli diversi.** Il moltiplicatore armonico non dà la fedeltà esatta: il termine del modulo può essere fino al doppio. Il limite 1 − Fⁿ stesso non è stretto per stati misti. La costante (1 + T)/(1 − T) non è ottimale.
- **Coerenze diverse.** Il limite è per copie indipendenti. Le ipotesi sono due e i prior uguali.

Sono risultati standard. La rilassazione PPT per limitare le misure locali è una tecnica nota nella discriminazione con LOCC; non diamo un'attribuzione precisa, che non abbiamo verificato. Il confronto fra misure collettive e locali, fisse e adattive, per stati misti di un qubit su più copie è in [Higgins e altri](https://arxiv.org/abs/1012.3525) (Phys. Rev. A 83, 052314, 2011); l'identificativo e il sommario sono stati controllati, il testo dell'articolo no. Il limite con il prodotto delle fedeltà segue dalla moltiplicatività della fedeltà e da Fuchs e van de Graaf. Qui c'è la versione esatta su razionali di Gauss, con un certificato duale razionale e punti di controllo. Non rivendichiamo priorità.
