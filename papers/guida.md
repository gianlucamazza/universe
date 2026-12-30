# Universe | Che cosa resta di una misura?

Una **parola** è una configurazione di base dei registri. In questa guida A è la parte accessibile e B quella nascosta. Aff indica l’affinità fra distribuzioni. Le dimostrazioni brevi spiegano i passaggi matematici. Per le ipotesi formali fanno fede gli enunciati collegati.

## Percorsi di lettura

Un apparato si correla a due alternative e ne conserva una traccia. Possiamo invertire l’interazione. Se nel frattempo qualcuno ha copiato il registro, però, invertire la prima operazione lascia una traccia altrove. Che cosa possiamo ancora ricostruire agendo solo sulle parti che controlliamo?

Universe studia questa domanda in un sistema quantistico finito. Si possono cambiare i registri accessibili, la precisione delle copie e i numeri ammessi nelle operazioni. Ogni modifica cambia una domanda precisa.

| Che cosa vuoi sapere?                                   | Che cosa devi guardare?                                        | Dove andare |
| ------------------------------------------------------- | -------------------------------------------------------------- | ----------- |
| Posso annullare una misura?                             | Quali copie posso ancora controllare                           | §§ 1–2      |
| Posso recuperare almeno un segnale? E tutto il segnale? | Le sovrapposizioni fra i rami e gli stati della parte nascosta | § 3         |
| Più persone possono leggere la stessa informazione?     | Che cosa distingue ciascun frammento da solo                   | § 4         |
| Quanta interferenza può restare?                        | Quanto bene si distingue il ramo dai registri superstiti       | § 5         |
| Posso risalire alla fase?                               | Calibrazione, tipo di misura e numero di prove                 | § 6         |
| Esiste davvero la migliore operazione ammessa?          | I numeri con cui si può scrivere il guadagno                   | §§ 7–8      |
| Come controllo queste conclusioni?                      | Enunciato, ipotesi, prova, esempio                             | §§ 9–10     |

**Due percorsi.** Per capire la fisica del modello, seguire §§ 1–6. Per valutare il risultato matematico, partire dal confronto tra 1/2 e 3/4 in § 7, leggere § 8 e tornare al § 3 per l’origine della matrice. Si può capire l’intero secondo percorso senza conoscere l’esperimento di Wigner.

## 1 · Un esperimento da ripetere tre volte

Scriviamo tre cifre nell’ordine sistema, amico, secondo osservatore. Il sistema parte con ampiezze 3/5 e 4/5. Il quadrato di ciascuna ampiezza dà il peso della lettura corrispondente. I due pesi sono 9/25 e 16/25. Una porta CNOT inverte il bit di destinazione quando il controllo vale 1. Ripeterla annulla il suo effetto.

Dopo la prima interazione lo stato è **(3|000⟩ + 4|110⟩)/5**. Il secondo osservatore può copiare il bit dell’amico, ottenendo **(3|000⟩ + 4|111⟩)/5**. Ora confrontiamo tre prove.

| Situazione        | Che cosa invertiamo          | Stato finale, omesso il fattore 1/5 | Purezza del sistema |
| ----------------- | ---------------------------- | ----------------------------------- | ------------------- |
| Prima della copia | Prima interazione            | 3\|000⟩ + 4\|100⟩                   | 1                   |
| Dopo la copia     | Prima interazione            | 3\|000⟩ + 4\|101⟩                   | 337/625             |
| Dopo la copia     | Copia, poi prima interazione | 3\|000⟩ + 4\|100⟩                   | 1                   |

**Come si vede la differenza?** Nella seconda riga le ultime due cifre sono 00 e 01. Sono distinguibili perfettamente. Quando ignoriamo quei registri, il termine che collega le due alternative contiene il prodotto interno ⟨00|01⟩ = 0. Rimangono solo i pesi. La purezza vale (9/25)² + (16/25)² = 337/625. Nelle altre righe le ultime cifre coincidono e il termine incrociato sopravvive. Una misura nella base iniziale darebbe gli stessi pesi in tutte e tre le prove. Per vedere la differenza bisogna interrogare anche la coerenza.

Questa è la prima lezione del progetto. L’operazione globale resta reversibile. Il recupero locale dipende da dove sono finite le copie. Il nome Lean `copy_irreversible` va sempre accompagnato dall’operazione specifica che fallisce.

[Esperimento nel README](../README.md) · [Nota sul kernel, § 7](qubit.md)

## 2 · Che cosa abbiamo assunto per arrivarci?

Il modello ha tre ingredienti. Uno stato descrive le ampiezze, una legge le trasforma e una regola di osservazione specifica quali numeri leggiamo. Questa distinzione permette di spiegare una prova prima di presentare l’algebra che la implementa.

**Una dimostrazione di tre righe.** Sia H una matrice hermitiana con H² = I. Siano c e s reali con c² + s² = 1. Poniamo U = cI − isH.

1. L’aggiunta è U† = cI + isH perché H† = H.
2. Moltiplicando, i due termini incrociati si cancellano. Resta U†U = c²I + s²H².
3. Sostituendo le due ipotesi si ottiene I. La norma è preservata. Per uno stato iniziale normalizzato la somma dei pesi resta 1.

Ogni ipotesi ha un posto visibile nella prova. Se c e s sono approssimazioni finite di coseno e seno, il terzo passaggio richiede di controllare l’errore. L’identità tra serie formali vale coefficiente per coefficiente. Il calcolo a tempo continuo con serie troncate ha limiti d’errore espliciti. Presentare entrambi come «calcolo esatto» nasconde questa differenza.

| Famiglia di risultati | Spiegazione breve                                                                                                                                               | Confine                                                                                                                                                                       |
| --------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Composizione          | Raggruppare tre qubit in due modi conserva le ampiezze dopo la corrispondenza degli indici                                                                      | Non si scambiano fisicamente i sistemi                                                                                                                                        |
| Porte locali          | Operazioni su siti distinti commutano. Una unitaria locale sul resto lascia invariata la statistica marginale                                                   | Condizionare su una lettura è un’operazione diversa                                                                                                                           |
| Apparato e misura     | L’interazione correla puntatore e sistema. La diagonale del puntatore restituisce i pesi iniziali. Proiettare il puntatore produce l’aggiornamento condizionato | Il modulo quadro è già nella regola di lettura. Rimane aperta la selezione del singolo esito                                                                                  |
| Calibrazione          | L’additività estende risposte note su una famiglia sufficiente di effetti, ossia operatori di misura tra 0 e I                                                  | Per risposte additive generali servono n² valori nella griglia studiata. Per stati normalizzati la traccia è fissata e ne bastano n²−1, numero minimo nel quadro formalizzato |
| Positività            | La risposta candidata deve corrispondere a uno stato valido. Un criterio sui minori principali e una procedura di eliminazione forniscono controlli esatti      | Un test sul programma Python non dimostra l’equivalenza del suo codice al decisore Lean                                                                                       |

Per un qubit, quattro parametri reali descrivono una matrice hermitiana 2×2. Le due diagonali sono reali e l’elemento fuori diagonale ha parte reale e immaginaria. La traccia uno elimina una diagonale libera. Questo conteggio spiega perché «quattro calibrazioni» e «tre per uno stato» sono compatibili. La dimostrazione di minimalità richiede anche stati ammissibili che le misure insufficienti non separano.

[Costruzione 1.0](qubit.md) · [Calibrazione e positività, § 5](universe-2.md)

## 3 · Dal circuito al teorema di recupero

Chiamiamo **rami** le due configurazioni dell’apparato associate a 0 e 1. Dividiamo l’apparato in A, su cui possiamo agire, e B, che rimane fuori portata. I due rami puri normalizzati sono u e v. Una porta unitaria W controllata dal sistema modifica il secondo ramo solo su A. Il guadagno g è il prodotto interno fra u e il ramo modificato. La visibilità V è |g|.

La matrice incrociata G raccoglie i prodotti interni tra le parti nascoste per ogni coppia di configurazioni accessibili. Lo stato ridotto di B descrive tutto ciò che si può osservare su B ignorando A.

| Domanda                                          | Condizione necessaria e sufficiente | Perché è plausibile                                                                                                                                                   |
| ------------------------------------------------ | ----------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Esiste una porta con g diverso da zero?          | G ha almeno un elemento non nullo   | Se tutti gli incroci sono nulli, qualunque loro combinazione si annulla. Il verso inverso richiede mostrare che le unitarie riescono a rivelare un elemento non nullo |
| Esiste una porta che allinea esattamente i rami? | I due stati ridotti su B coincidono | Agire su A lascia invariato B. Nel verso inverso, l’uguaglianza dei prodotti interni consente di estendere l’allineamento a un’unitaria                               |

**Il caso intermedio che rende necessari due teoremi.** Prendiamo A di dimensione uno. Su B poniamo u = |0⟩ e v = (3|0⟩ + 4|1⟩)/5. Il prodotto interno vale 3/5. Una porta su A può solo cambiare fase. Quindi V² = 9/25 per ogni porta. Il segnale c’è, il recupero perfetto è impossibile e il massimo disponibile è già raggiunto. Tre domande hanno ricevuto tre risposte diverse.

Nella formalizzazione, `levels` riunisce due equivalenze. Per leggerne la dimostrazione bisogna aprire `signal_iff`, `blind_iff` e `full_iff`. La riga conclusiva le combina. Questa è una buona occasione per affiancare al codice una prova in parole di ogni direzione.

[Enunciato Lean](../Universe/Recoverability.lean) · [Mappa dei risultati](../researches/recupero-sintesi.md)

## 4 · Chi riesce a leggere il ramo?

Immaginiamo un ramo H equiprobabile, con due registri classici X e Y. Il seguente caso ideale isola la differenza fra leggere insieme e leggere separatamente.

| H   | Copie | Parità, alternative equiprobabili |
| --- | ----- | --------------------------------- |
| 0   | 00    | 00 oppure 11                      |
| 1   | 11    | 01 oppure 10                      |

Una persona con entrambi i registri ricava sempre H. Con le copie basta X. Con la parità X vale 0 metà delle volte per entrambi i rami. Lo stesso vale per Y. Nessun lettore isolato fa meglio del caso. Questo esempio riguarda le letture classiche. Per escludere anche una misura quantistica locale diversa serve confrontare le matrici ridotte, incluse le componenti fuori diagonale. È il passaggio più forte della costruzione nel progetto.

**Come spiegare l’oggettività.** Specificare quanti frammenti disgiunti permettono ciascuno di riconoscere il ramo, con quale errore e con quali misure. Nel caso ideale qui sopra, contando frammenti non vuoti con errore zero, il numero è due contro uno. Una misura dell’informazione congiunta da sola non distingue i casi.

### Quanto contano le correlazioni?

Due lettori sbagliano ciascuno con probabilità e, uguale sotto entrambi i rami, con 0 ≤ e ≤ 1/2. Chiamiamo P e Q le leggi delle due letture condizionate al ramo. L’affinità Aff = Σ√(P Q) misura la sovrapposizione delle leggi. Nel manoscritto questa quantità è indicata con B.

**Prova breve del minimo simmetrico.** Nell’ordine 00, 01, 10, 11 le leggi sono

- P = (1−2e+t, e−t, e−t, t)
- Q = (u, e−u, e−u, 1−2e+u)

I parametri t e u sono le probabilità di due errori simultanei sotto ciascun ramo. Entrambi variano tra 0 ed e. Le leggi dipendono linearmente, a meno di una costante, dai due parametri. La media geometrica è concava, quindi anche Aff è concava. Ogni punto del quadrato è una media pesata dei vertici. Per concavità il suo valore non può scendere sotto il più piccolo valore ai vertici. Poiché Aff è non negativa, possiamo elevare al quadrato dopo il confronto.

| (t,u)              | Aff²    |
| ------------------ | ------- |
| (0,0)              | 4e²     |
| (0,e) oppure (e,0) | e(1−2e) |
| (e,e)              | 4e(1−e) |

Il minimo è **min{4e², e(1−2e)}**. Per e positivo i due candidati si scambiano a e = 1/6. A e = 9/25 il minimo è 63/625, mentre il massimo è 576/625. La precisione individuale è identica in tutto l’intervallo. Se si impone l’indipendenza, non si è più liberi di scegliere i vertici.

Il manoscritto tratta anche errori diversi a ≤ b ≤ 1/2. Lo stesso argomento sul rettangolo dà il minimo fra 4ab e a(1−2a) + 2a√((1−a−b)(b−a)). Per tre o più lettori nel caso simmetrico si possono ottenere supporti disgiunti e minimo zero. Si confrontano distribuzioni ammissibili. Il minimo di un limite superiore sulla visibilità non è un limite inferiore sulla visibilità fisica.

[Separazione in Lean](../Universe/RecordSeparation.lean) · [Manoscritto sul minimo](minimum-joint-affinity/main.tex)

## 5 · Dal riconoscimento del ramo al limite sull’interferenza

**Ipotesi.** Due rami equiprobabili. Leggi finite P e Q normalizzate sui registri che rimangono inaccessibili durante il recupero. Per ogni esito x il contributo complesso hₓ soddisfa |hₓ|² ≤ PₓQₓ. Poniamo g = Σhₓ. Un decodificatore binario ha errore medio e. Le letture possono essere correlate.

**Conclusione.** V² ≤ 4e(1−e). Se il decodificatore è perfetto, V = 0. Se sbaglia una volta su due, il limite diventa V² ≤ 1 e non dice quanto segnale ci sia davvero.

**Una dimostrazione che si può rifare a mano.** Scartiamo gli esiti di massa zero. Poniamo mₓ = (Pₓ+Qₓ)/2 e dₓ = (Pₓ−Qₓ)/(Pₓ+Qₓ). Il primo è il peso dell’esito, il secondo è lo sbilanciamento verso un ramo. Scriviamo E per la media con pesi m e I = E[d²].

1. Per ogni esito, √(PₓQₓ) = mₓ√(1−dₓ²). Per la disuguaglianza triangolare V ≤ E[√(1−d²)]. Il quadrato della media non supera la media dei quadrati. Dunque V² ≤ 1−I.
2. Assegniamo sₓ = +1 alla risposta «primo ramo» e −1 all’altra. La probabilità di successo meno quella di errore è 1−2e = E[sd]. Poiché s² = 1, ancora per la stessa disuguaglianza (1−2e)² ≤ I.
3. Unendo i risultati si ha **V² ≤ 1−I ≤ 1−(1−2e)² = 4e(1−e)**.

Questa è una derivazione didattica sui reali. Il nucleo razionale organizza le stime con testimoni e somme finite. I è una misura quadratica specifica, diversa dall’informazione mutua di Shannon.

**Quanto possiamo concludere?** Se l’errore è al più 1/10, V² ≤ 9/25 e V ≤ 3/5. La sostituzione di un limite superiore all’errore funziona fino a 1/2 per monotonia. Anche V = 0 rispetta la stima. Con P = Q = (1/2,1/2), i contributi (1/2,1/2) danno V = 1, quelli (1/2,−1/2) danno V = 0. Stesse letture, diversa cancellazione. Questo controesempio riguarda il guadagno fissato, senza riottimizzare la porta.

[Prove per i decodificatori](../Universe/DecoderRobustness.lean) · [Portata e controesempi](recovery-objectivity/main.tex)

## 6 · Dal segnale alla fase

Se lo strumento restituisce il prodotto g z, conoscere il segnale non basta sempre a ricavare la fase z. Con guadagno noto e non nullo si divide per g, purché si conosca il prodotto complesso. Con guadagno ignoto, (g,z) = (3/5,1) e (−3/5,−1) producono entrambi 3/5. Ripetere la stessa osservazione non separa le ipotesi.

Per due fasi unitarie z e w, n copie fresche, guadagno fisso e una strategia comune di misure delle componenti reale e immaginaria, anche adattiva, l’errore medio ε nella scelta della fase soddisfa

**4(1−2ε)² ≤ n V² |z−w|².**

Riprendiamo V² ≤ 9/25, fasi opposte e un errore richiesto al più 1/10. Allora 64/25 ≤ n·36/25. Serve n ≥ 2. Abbiamo escluso una sola prova. Per affermare che due bastano servirebbe costruire e verificare una strategia. Se V fosse zero nessun numero di queste prove aiuterebbe.

**Tre estensioni da tenere separate.** Le misure collettive operano su più copie insieme e hanno teoremi dedicati. I canali di rumore descrivono come cambiano fisicamente i registri, mentre una miscela di distribuzioni specifica solo statistiche. Nello schema a due stadi, con guadagno reale e stima mai nulla, nuove prove nel secondo stadio riducono la varianza della lettura ma possono lasciare un errore di calibrazione. L’ipotesi sul guadagno cambia rispetto al controesempio con fase ignota.

[Schema a due stadi](../Universe/TwoStageGain.lean) · [Ipotesi sui campioni](universe-2.md)

## 7 · Può mancare la migliore operazione?

Un limite può essere avvicinato quanto vogliamo senza essere raggiunto. Qui accade perfino quando il limite è una frazione semplice.

**Notazione minima.** ℚ è l’insieme delle frazioni. ℚ(i) contiene i numeri x+iy con x e y razionali. Un qubit è un sistema quantistico a due livelli. Nella formula che segue n è la dimensione della matrice. Per k qubit accessibili senza altri vincoli, n = 2ᵏ. Il simbolo † indica la trasposta coniugata, tr la somma degli elementi diagonali.

Dalla matrice incrociata si passa a C = Gᵀ per scrivere il guadagno come tr(UC). Fissiamo una matrice quadrata C su ℚ(i). Vogliamo massimizzare **|tr(UC)|²** sulle unitarie U con entrate in ℚ(i). Sulle unitarie complesse il massimo vale

**t = (tr √(C†C))²**, cioè il quadrato della somma dei valori singolari.

Sulle unitarie ammesse l’estremo superiore resta t. Il teorema `Descent.maximum_iff` dice che **esiste un massimo se e solo se t = x² + y² con x,y razionali**. Vale in ogni dimensione finita e anche per matrici singolari. Nel problema astratto C può essere arbitraria. Il vincolo t ≤ 1 deriva dalla normalizzazione dei rami quando C proviene dall’esperimento.

### Due matrici quasi uguali

Leggere ciascuna coppia di parentesi interne come una riga.

|       | Caso A              | Caso B                     |
| ----- | ------------------- | -------------------------- |
| C     | ((1, 1), (−1, 1))/4 | ((1+i, 1), (−1, 1−i))/4    |
| C†C   | I/8                 | 3I/16                      |
| t     | (2/√8)² = 1/2       | (2√3/4)² = 3/4             |
| Esito | Raggiunto           | Avvicinabile senza massimo |

**Caso A.** Scegliamo U = ((1, −1), (1, 1))·(1+i)/2. Le colonne sono ortonormali. UC = (1+i)I/4, quindi la traccia è (1+i)/2. Il modulo quadro è 1/4 + 1/4 = 1/2. Anche se √t è irrazionale, la porta esiste.

**Caso B.** Se la porta esistesse, la traccia avrebbe parti razionali x e y con x² + y² = 3/4. Raddoppiando e portando a denominatore comune otterremmo interi senza fattore comune con a² + b² = 3c², c diverso da zero. Modulo 3 i quadrati sono 0 o 1. La somma può essere 0 modulo 3 solo se a e b sono entrambi multipli di 3. Sostituendo, anche c è multiplo di 3. Contraddizione.

La nota 2.0 riporta un valore raggiunto di 121/162. La distanza da 3/4 è appena 1/324. Una singola approssimazione riuscita non prova che si possa fare sempre meglio. Questo segue dal teorema sull’estremo superiore.

**Il terzo caso, da introdurre dopo.** Per C diagonale con elementi (1−i)/6 e 2/3 risulta t = 1/2 + 2√2/9. Qui basta l’irrazionalità di t per escludere la porta. Nel caso B questo argomento fallisce. È il motivo per cui l’esempio 3/4 merita la posizione centrale.

[Manoscritto aritmetico](arithmetic-attainment/main.tex) · [Due dimensioni](../researches/ottimo-due-dimensioni.md) · [Soglie razionali](../researches/taglio-razionale.md)

## 8 · Il punto difficile della dimostrazione generale

La parte sorprendente è il verso sufficiente. Sapere che un numero può essere scritto come modulo quadro di una traccia candidata non fornisce ancora una matrice unitaria con quella traccia del prodotto.

1. **Limite.** La decomposizione in valori singolari riduce la stima al fatto che ogni elemento diagonale di una unitaria ha modulo al più uno. Sui complessi si possono allineare i fattori e raggiungere la somma dei valori singolari.
2. **Approssimazione.** La densità delle unitarie su ℚ(i) e la continuità dell’obiettivo permettono di superare ogni soglia strettamente inferiore a t. Dunque, se t manca, nessun valore inferiore può essere massimo.
3. **Necessità.** Se U è ammessa, tr(UC) appartiene a ℚ(i). Il suo modulo quadro è una somma di due quadrati razionali.
4. **Normalizzazione.** Se t = 0, C = 0 e qualunque porta va bene. Altrimenti scegliamo c = x+iy con |c|² = t. Poniamo R = √(C†C)/√t. Questa matrice è semidefinita positiva, ha traccia 1 e R² = C†C/t ha entrate in ℚ(i).
5. **Discesa.** Il lemma `root_mem` garantisce che anche R ha entrate in ℚ(i). La normalizzazione ha prodotto proprio l’ipotesi sulla traccia che mancava alla radice originaria.
6. **Costruzione.** C e cR hanno la stessa matrice di Gram perché (cR)†(cR) = tR² = C†C. Le due famiglie di colonne hanno gli stessi prodotti interni. L’estensione isometrica usata nel lavoro produce una unitaria sul campo ammesso con UC = cR. Prendendo la traccia si ottiene c. Non è stato necessario invertire C.

**Perché serve la traccia?** Già in dimensione uno, √2 è positivo e ha quadrato razionale, ma non è razionale. Nell’argomento di discesa, le simmetrie algebriche che fissano il campo permutano gli autovalori del quadrato con le loro molteplicità. Per le radici potrebbero cambiare i segni. La traccia fissata e la non negatività impediscono cambi di segno su valori positivi. Interpolando sui valori distinti del quadrato si ricostruisce la radice con coefficienti nel campo. Questo è lo schema della prova. I passaggi algebrici sono in [Root.lean](../descent/Descent/Root.lean).

**Come alleggerire ulteriormente la lettura.** Se si dispone già di una porta candidata W, il manoscritto offre una via diretta. Posti M = WC e c = tr M diverso da zero, si controlla che il coniugato di c moltiplicato per M sia semidefinito positivo. Con c = 0 la porta è ottima solo se C = 0. Questo verifica un candidato. Il criterio generale decide matematicamente l’esistenza. La complessità di costruzione di un candidato è ancora un’altra domanda.

In dimensione due t = F + 2√D, con F somma dei moduli quadrati delle entrate e D = |det C|². Se t è somma di due quadrati razionali, √D = (t−F)/2 è automaticamente razionale. Presentare la verifica di √D come primo passo del calcolo evita di far sembrare il risultato bidimensionale più restrittivo di quello generale. In dimensione dispari la sola razionalità di t basta **per C invertibile**. Conservare questa ipotesi nel titolo del corollario.

[Criterio Lean](../descent/Descent/Criterion.lean) · [Criterio per due parole accessibili](../Universe/VisibilityOptimum.lean) · [Struttura del sottoprogetto](../descent/README.md)

## 9 · Che cosa vale come prova?

| Oggetto                        | Che cosa autorizza a dire                                                                | Che cosa richiede ancora                                                 |
| ------------------------------ | ---------------------------------------------------------------------------------------- | ------------------------------------------------------------------------ |
| Definizione del modello        | Sappiamo come sono definiti stati, pesi e operazioni                                     | Giustificare la scelta fisica se la si vuole applicare fuori dal modello |
| Dimostrazione scritta          | Il lettore può seguire le implicazioni sotto ipotesi dichiarate                          | Controllare passaggi e corrispondenza con gli enunciati formali          |
| Teorema Lean                   | La proposizione formalizzata segue dalle definizioni e dipendenze ammesse, dopo verifica | Controllare che la proposizione traduca quella voluta                    |
| Test Python e valori condivisi | Le implementazioni concordano sui casi confrontati                                       | Una prova generale di correttezza dell’implementazione                   |
| Ricerca bibliografica interna  | Il gruppo ha identificato precedenti e possibili contributi                              | Una valutazione specialistica indipendente della priorità                |

Per confrontare le versioni vedi la [tabella per tag](universe-2.md#7-executable-evidence-and-release-boundary). Il [registro di rilascio](../plans/release-2.0-gates.md) separa i risultati della CI dalla riproduzione esterna e dalla revisione scientifica indipendente.

**Come descrivere il contributo.** La fisica di base, il limite complesso tramite norma traccia e il rapporto fra informazione sul cammino e visibilità hanno precedenti espliciti. La domanda più utile da sottoporre a uno specialista è se il lemma di discesa, il criterio di raggiungibilità o una loro formulazione equivalente siano già presenti in letteratura. Separatamente, va valutata la formula del minimo a due lettori. La catena su recupero, registri e fase ha valore esplicativo soprattutto per le ipotesi e per i controesempi che impediscono di invertirla. Questa classificazione segue la [revisione interna](prior-art-review.md) e i manoscritti successivi. Non certifica originalità.

## 10 · Verifica della comprensione

Proporre queste domande a un lettore dopo la sola guida, prima di mostrare le risposte. È una prova di lettura proposta, ancora da eseguire.

| Domanda                                                     | Risposta minima corretta                                          |
| ----------------------------------------------------------- | ----------------------------------------------------------------- |
| Dopo la copia, quali porte restituiscono lo stato iniziale? | Prima annullare la copia, poi la prima interazione                |
| Due lettori insieme non sbagliano mai. Ciascuno sa il ramo? | La parità mostra che ciascuno può essere completamente all’oscuro |
| Se l’errore sul ramo è al più 10%, quanto vale V?           | Al più 3/5. Il valore esatto non segue                            |
| Il limite sui campioni dà n ≥ 2. Ho già un protocollo?      | Serve ancora una strategia che raggiunga l’errore desiderato      |
| Una porta può essere ottima senza recuperare tutto?         | Sì. Nel § 3 l’ottimo è 9/25                                       |
| Perché 3/4 è più istruttivo di un limite irrazionale?       | È razionale ma non è somma di due quadrati razionali              |
| Dove interviene l’ipotesi sulla traccia?                    | Consente la discesa della radice normalizzata nel campo ammesso   |
