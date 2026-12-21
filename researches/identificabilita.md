# Identificare una fase dall'interno

Quali leggi sono distinguibili con un dato accesso? Consideriamo la famiglia di isometrie che manda (a, b) in (a, 0, 0, bz) nella base 00, 01, 10, 11. Il parametro fisso z ha modulo uno e appartiene a ℚ(i). È una fase relativa. Le due uscite sono i registri di un'unica preparazione.

## Una sola uscita per prova

Su ciascuna uscita la matrice ridotta è diag(|a|², |b|²) per ogni z. A ogni passo si può scegliere un nuovo ingresso, il lato e la lettura in funzione degli esiti precedenti. Il protocollo è lo stesso sotto tutte le ipotesi e non riceve z. La prova successiva parte da una nuova preparazione indipendente. Non si può conservare un registro per accoppiarlo all'altra uscita della stessa prova.

[Identifiability.lean](../Universe/Identifiability.lean) dimostra che il prodotto dei pesi lungo ogni storia binaria finita è identico per tutte le fasi. La prova vale per funzioni di lettura arbitrarie della matrice locale. L'interpretazione probabilistica richiede ingressi normalizzati e risposte non negative con somma uno. La memoria nel modello è la storia classica. Il teorema non riguarda protocolli con ancille entangled con l'ingresso o accesso coerente ripetuto alla stessa uscita globale.

## Due correlazioni

Prepariamo a = b = (1+i)/2. Le medie di X ⊗ X e X ⊗ Y danno rispettivamente la parte reale e quella immaginaria di z. Per +i e −i, XX vale zero in entrambi i casi, mentre XY vale +1 e −1. Anche misure locali seguite dal confronto degli esiti della stessa coppia permettono di stimare queste correlazioni.

La ricostruzione esatta usa valori attesi teorici. Una stima sperimentale richiederebbe più preparazioni e limiti statistici. Un ingresso di base elimina la sensibilità di queste due misure alla fase.

[Python](../universe/identifiability.py) usa le matrici di Pauli del nucleo. [I test](../tests/test_identifiability.py) verificano la fase simbolica c + i s sul cerchio, il controesempio ±i e le 16 storie di un protocollo adattivo di quattro prove.
