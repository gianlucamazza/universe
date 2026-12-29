# Prova di comprensione di Universe

Stato iniziale — nessun invito inviato, nessun risultato raccolto. Questa prova misura la comprensione. Il [registro della revisione scientifica](release-2.0-review.md) rimane separato.

## Prima della sessione

Selezionare almeno due persone per profilo che non abbiano scritto i materiali. Annotare il commit del sito e quello del testo, la lingua, il dispositivo, la familiarità con il tema e il consenso a prendere appunti. Usare codici anonimi. Conservare risposte e recapiti fuori dal repository. Non mostrare la griglia delle risposte. Evitare di spiegare i concetti durante la prova. Registrare il punto in cui il lettore si blocca e il primo aiuto richiesto.

## Tre inviti da personalizzare

**Lettore curioso · 5 minuti**

> Ciao, sto cercando di spiegare un problema matematico a chi lo incontra per la prima volta. Ti andrebbe di leggere “Quanto manca a tre?” per due minuti? Chiudi la pagina e raccontami a parole tue che cosa significa arrivare sempre più vicino a 3. Potresti indicarmi una frase che ti ha fatto rallentare? Mi interessa valutare la pagina, non le tue conoscenze. Gianluca

**Sviluppatore · 15 minuti**

> Ciao, sto provando un laboratorio interattivo di algebra lineare. Ti chiederei di aprire Explorer, confrontare i primi due esempi, dividere la matrice del primo esempio per 2 e spiegare il risultato. Come verificheresti una mossa senza fidarti del grafico? Segnalami il primo passaggio in cui non è chiaro cosa fare. Grazie, Gianluca

**Matematico · 30 minuti**

> Dear colleague, I am Gianluca Mazza, an independent software engineer. Would you be willing to test the clarity of a short AI-assisted note on positive matrix roots? Please restate the assumptions, identify one place where cancellation might fail, and distinguish the argument checked in Lean from the geometric sketch. A citation to an equivalent theorem is welcome. I would ask separately before quoting any feedback. Thank you, Gianluca

## Griglia riservata al facilitatore

| Profilo      | Domanda di controllo                 | Evidenza da cercare                                                                                                                                           | Errore critico                                             |
| ------------ | ------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------- |
| Lettore      | Il limite è anche una mossa ammessa? | Distingue limite ed esistenza, ricorda il vincolo sulle frazioni                                                                                              | Interpreta un arrotondamento a 3 come uguaglianza          |
| Sviluppatore | Cosa cambia dividendo C per 2?       | Ottiene 3/4, ancora irraggiungibile. Controlla U†U e il punteggio esatto                                                                                      | Deduce l’esistenza dal grafico                             |
| Matematico   | Dove è lecito cancellare?            | Riconosce scalari non nulli immersi e determinante invertibile. Non cancella un singolo prodotto. Distingue il composto additivo dalla prova con determinante | Assume il prodotto tensoriale privo di divisori dello zero |

## Registrazione e decisione

Per ogni risposta attribuire 2 se autonoma, 1 se ottenuta dopo suggerimento, 0 se assente o errata. Riportare conteggi grezzi per profilo e mediana dei tempi. Sono osservazioni esplorative. Non stimare percentuali di successo nella popolazione.

| Codice | Profilo | SHA sito e testo | Tempo | Punti | Primo ostacolo | Correzione | SHA e nuovo test |
| ------ | ------- | ---------------- | ----- | ----- | -------------- | ---------- | ---------------- |

Se compare un errore critico, correggere il passaggio prima della pubblicazione e riprovare con un nuovo lettore dello stesso profilo. Se due persone si bloccano sulla stessa frase, riscriverla. Una risposta corretta sulla chiarezza non certifica originalità, validità scientifica o approvazione del rilascio.
