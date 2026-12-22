# Rischio esatto della stima di fase

Il guadagno calibrato g non è nullo e soddisfa |g|² ≤ 1; la fase z è unitaria.
Su n > 0 copie fresche per X e n per Y, tutte indipendenti, lo stimatore è
la media complessa delle due quadrature divisa per g. Non serve proiettarlo
sulla circonferenza: il rischio considerato è la distanza euclidea quadratica.

[PhaseEstimator.lean](../Universe/PhaseEstimator.lean) dimostra, con somme
esatte sulle coppie di parole di esiti,

```text
E |ẑ − z|² = (2 − |g|²) / (n |g|²).
```

`axis_second` specializza il secondo momento della somma di esiti,
`joint_second` combina i due assi indipendenti e `phase_risk`
formalizza il rischio normalizzato. Con `phase_tail`, per δ² positivo,
la massa degli errori quadratici almeno δ² non supera
(2 − |g|²)/(n |g|² δ²).
Il numero totale di copie è 2n. Il [limite necessario](campioni-finiti.md) chiede un numero di prove della stessa scala, 1/(|g|² δ²).

[Python](../universe/phase_estimator.py) implementa stima e rischio;
i test confrontano la formula con l'enumerazione indipendente della legge
in presenza di guadagni reali, immaginari e complessi.

È un risultato per calibrazione nota, copie indipendenti e quadrature X/Y
fissate. Non dimostra l'efficienza statistica ottimale dello stimatore,
né tratta la misura collettiva. Il [guadagno ignoto](guadagno-ignoto.md)
è trattato a parte: la stessa media, non divisa per g, stima la coerenza
g z. Non si rivendica priorità sulla formula di varianza.
