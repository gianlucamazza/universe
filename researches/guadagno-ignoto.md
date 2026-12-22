# Stimare la coerenza senza conoscere il guadagno

## Domanda

La [stima di fase](stima-fase.md) divide la media delle quadrature per un guadagno g già calibrato. Qui il guadagno non è noto. Che cosa si impara dalle sole quadrature, e a quale costo?

Dopo il recupero il sistema ha coerenza a = g z, con z fase unitaria e V = |g| = |a|. Una quadratura di direzione c, con |c| = 1, dà esiti ±1 di media Re(conj(c) a). Le direzioni 1 e i sono X e Y. Le leggi degli esiti dipendono quindi da g e z solo attraverso il prodotto a.

## Che cosa è identificabile

**Il prodotto, non i fattori.** Per ogni unità u le coppie (g, z) e (g conj(u), u z) hanno la stessa coerenza, quindi le stesse leggi per ogni misura di questo tipo. Per esempio (3/5, 1) e (−3/5, −1). Un guadagno complesso ignoto nasconde la fase: serve un riferimento per l'argomento di g. Con guadagno reale positivo il prodotto restituisce entrambi: se r z = s w con r, s > 0 e fasi unitarie, allora r = s e z = w.

**Una direzione non basta.** La componente di a ortogonale a c non entra nella media: le coerenze a + i t c hanno tutte la stessa legge lungo c, per ogni numero di prove. Il modulo invece cambia:

    |a + i t c|² = |a|² + t (t + 2 Im(conj(c) a))

Esempio con guadagni reali positivi: (g, z) = (3/5, 1) e (g′, z′) = (1, (3 + 4i)/5). Le visibilità sono 3/5 e 1, le fasi sono diverse, e X ha media 3/5 in entrambi i casi. Una direzione non fissa né la fase né la visibilità.

**Due direzioni bastano.** Le medie di X e Y sono Re a e Im a. Le leggi a una prova di X e di Y determinano a, quindi V² = (Re a)² + (Im a)².

## Stima della coerenza

Su n > 0 copie fresche per X e n per Y, tutte indipendenti, la stima è la media complessa â = x̂ + i ŷ. Non usa il guadagno. È non distorta, e

    E |â − a|² = (2 − |a|²) / n

perché un esito ±1 di media m ha varianza 1 − m². Per Markov, P(|â − a|² ≥ δ²) ≤ (2 − |a|²) / (n δ²).

Con g ≠ 0 lo stimatore calibrato è ẑ = â / g. Gli stessi dati danno quindi

    |g|² E |ẑ − z|² = E |â − a|²

Il rischio della fase, (2 − V²)/(n V²), è il rischio della coerenza diviso per V². Non conoscere il guadagno non costa nulla nella stima di a: il numero di copie, 2n, è lo stesso. Il costo è altrove. Se il guadagno è reale positivo (o se se ne conosce e rimuove l'argomento), la fase si stima con la direzione di â: u = â/|â| per â ≠ 0, e u = 1 per â = 0. La convenzione allo zero è necessaria: con a = 3/5 e due prove per asse l'esito X = (−1,+1), Y = (+1,−1) ha probabilità 1/25 e dà â = 0. Per un guadagno complesso di argomento ignoto, la direzione stima invece la fase del prodotto a, non quella di z. Lo stimatore non è lineare negli esiti e in generale non è razionale. Vale però, senza radici: se â = s u con s ≥ 0 e u unitario, e a = V z con V > 0, allora

    V² |u − z|² ≤ 4 |â − a|²

Sulla carta, con la coda di Markov, P(|u − z|² ≥ δ²) ≤ 4 (2 − V²) / (n V² δ²): al più un fattore 4 rispetto alla coda a guadagno noto. È un maggiorante, non un rischio esatto, e la combinazione non è formalizzata.

## Stima della visibilità

|â|² sovrastima V²:

    E |â|² = |a|² + (2 − |a|²) / n

Per n ≥ 2 la correzione (n |â|² − 2)/(n − 1) ha media esattamente |a|². Può essere negativa: vale −2 con n = 2 e â = 0. Con una prova per asse |â|² = 2 per ogni esito, quindi questa sola statistica non distingue visibilità diverse. La legge completa degli esiti può invece distinguerle: P(X=+1,Y=+1) vale 2/5 per a=3/5 e 1/2 per a=1.

Punti di controllo: con a = 3/5 il rischio è 41/25 per n = 1 e 41/50 per n = 2. Lo stesso vale per a = (3/5)(3 + 4i)/5 = (9 + 12i)/25, che ha lo stesso modulo. Con a = 3/5 e n = 2, E |â|² = 59/50 e la correzione ha media 9/25.

## Limite necessario

Il [limite dei campioni finiti](campioni-finiti.md) confronta due fasi con lo stesso guadagno. Vale senza conoscerlo: due coerenze di uguale modulo non nullo differiscono per una fase, a′ = a w. Per ogni strategia adattiva e ogni regola di decisione fra a e a′, con errore ε a prior uguali,

    4 (1 − 2ε)² ≤ n |a − a′|²    se |a| = |a′| ≤ 1

Se il modulo può cambiare la disuguaglianza è falsa. Fra a = 1 e a′ = 3/5, due prove di X danno 2ε = 16/25, quindi 4 (1 − 2ε)² = 324/625 contro n |a − a′|² = 200/625. Vicino a uno stato puro le leggi si separano più in fretta di |a − a′|².

Resta un limite più debole, per direzioni fissate in anticipo. Se T < 1 maggiora |a|² e |a′|², allora

    2 (1 − T) (1 − 2ε)² ≤ n |a − a′|²

Il fattore 1 − T si annulla per T = 1, come deve.

## Evidenza e limiti

[UnknownGain.lean](../Universe/UnknownGain.lean) dimostra:

- il prodotto: `Universe.UnknownGain.quadrature_mean`, `Universe.UnknownGain.gauge`, `Universe.UnknownGain.gauge_witness`, `Universe.UnknownGain.positive_gain`;
- una direzione: `Universe.UnknownGain.hidden_component`, `Universe.UnknownGain.hidden_modulus`, `Universe.UnknownGain.one_direction_law`, `Universe.UnknownGain.one_direction_witness`;
- due direzioni: `Universe.UnknownGain.reconstruct`, `Universe.UnknownGain.two_directions`, `Universe.UnknownGain.visibility_from_means`;
- la stima: `Universe.UnknownGain.amplitude_unbiased`, `Universe.UnknownGain.amplitude_risk`, la forma senza divisioni `Universe.UnknownGain.amplitude_risk_scaled`, la coda `Universe.UnknownGain.amplitude_tail`;
- il confronto con il guadagno noto: `Universe.UnknownGain.estimate_eq`, `Universe.UnknownGain.phase_risk_relation`, `Universe.UnknownGain.direction_error`;
- la visibilità: `Universe.UnknownGain.amplitude_second`, `Universe.UnknownGain.visibility_unbiased`, `Universe.UnknownGain.one_copy_blind`, `Universe.UnknownGain.one_copy_law_witness`, `Universe.UnknownGain.zero_amplitude_witness`;
- le decisioni: `Universe.UnknownGain.equal_modulus`, `Universe.UnknownGain.equal_modulus_samples`, `Universe.UnknownGain.modulus_counterexample`, `Universe.UnknownGain.amplitude_samples`;
- i punti di controllo, per enumerazione: `Universe.UnknownGain.regression_real`, `Universe.UnknownGain.regression_complex`, `Universe.UnknownGain.regression_visibility`.

Le somme sono esatte, sulle coppie di parole di esiti, come in `Universe.PhaseEstimator.phase_risk`. [Python](../universe/unknown_gain.py) enumera le stesse leggi; [i test](../tests/test_unknown_gain.py) confrontano le formule con l'enumerazione per sei coerenze razionali e n ≤ 4, e provano i due limiti necessari e il controesempio.

Limiti:

- **Copie.** Fresche e indipendenti. Nessuna misura collettiva, nessuna copia correlata.
- **Disegno.** Divisione fissa, n prove di X e n di Y, non adattiva. Altre direzioni, divisioni diseguali e basi fuori dal piano non sono trattate.
- **Ottimalità.** Nessuna. Non è dimostrato che â, o la correzione della visibilità, abbiano rischio minimo. La varianza della correzione non è calcolata.
- **Fase.** Il rischio esatto della direzione â/|â| non è calcolato: richiede radici. C'è solo il maggiorante deterministico.
- **Visibilità.** Si stima V², non V.
- **Limite necessario.** La costante 4 è dimostrata solo a moduli uguali. Il limite con 1 − T vale per direzioni fissate; la versione adattiva è nella nota sui [canali di Kraus](canali-kraus.md) (`Universe.AdaptiveGain.adaptive_amplitude_samples`), la costante migliore non è dimostrata.

## Che cosa è noto

È stima elementare di una media: la tomografia delle due componenti equatoriali di un qubit. La varianza 1 − m², la distorsione del modulo quadratico di una media campionaria e la sua correzione sono risultati standard. Il contributo è la versione esatta, senza numeri reali, e il confronto con lo stimatore calibrato. Non rivendichiamo priorità.
