# Limiti razionali per una misura binaria congiunta

Nota di ricerca per #89 e #91. Il [generatore Python](../universe/effect_bracket.py)
produce due testimoni finiti. Il teorema `Universe.SpectralCut.cut_bracket`
giustifica la forma del confronto una volta verificate le sue ipotesi.
L'argomento di convergenza qui sotto usa il teorema spettrale complesso e resta
da formalizzare. Questa nota non aggiunge righe al certificato 2.0.

## Calcolo senza autovettori

Sia D hermitiana di ordine n su ℚ(i). Cerchiamo l'estremo superiore di
Re Tr(DE) per 0 ≤ E ≤ I. Per D = ρ − σ non serve che ρ e σ commutino.
Scegliamo b come massimo, sulle righe, della somma di |Re z| + |Im z| sulle
entrate z. Ogni autovalore λ soddisfa |λ| ≤ b, come si vede applicando D
alla componente di modulo massimo di un autovettore. Se D è nulla entrambi
i limiti valgono zero. Altrimenti calcoliamo

```text
X₀ = bI
Xₖ₊₁ = (Xₖ + D² Xₖ⁻¹)/2
Eₖ = (I + D Xₖ⁻¹)/2
```

Nella stessa base ortonormale che diagonalizza D, ogni X è diagonale.
La ricorrenza scalare x′ = (x + λ²/x)/2 mantiene x positivo e x ≥ |λ|,
perché x′ − |λ| = (x − |λ|)²/(2x). Quindi gli inversi esistono, E è un
effetto e tutte le operazioni del generatore restano in ℚ(i).

Sul nucleo x = b/2ᵏ. Sia K il proiettore ortogonale sul nucleo, ottenuto
come B(B†B)⁻¹B† da una base razionale delle colonne del nucleo, oppure zero
se il nucleo è banale. Con A = Xₖ − (b/2ᵏ)K, le matrici P = (A + D)/2 e
Q = (A − D)/2 sono positive semidefinite e D = P − Q. L'eliminazione
simmetrica con pivot positivi le scompone in termini c vv† con c razionale
positivo. Un pivot diagonale nullo in una matrice positiva implica che
l'intera riga e colonna siano nulle, per i minori di ordine due.

## Cosa certifica ogni passo

Per ogni effetto F vale Re Tr(DF) ≤ Tr(P), perché Tr(P(I − F)) e Tr(QF)
sono non negative. Il verificatore ricostruisce D dalla lista con segno e
controlla E. Restituisce L = Re Tr(DE) e U = Tr(P). Basta la lista e
l'effetto per ripetere il confronto senza fidarsi delle iterazioni.

Sul nucleo lo scarto è nullo. Per λ diverso da zero il contributo a U − L
è δ(x) = (x − λ²/x)/2. Al passo successivo

```text
δ(x′) = δ(x) (x² − λ²) / (2(x² + λ²)) ≤ δ(x)/2.
```

Poiché x decresce, il contributo (x + λ)/2 a U decresce e quello
(λ + λ²/x)/2 a L cresce in senso lato. Gli intervalli sono annidati e
U − L ≤ nb/2ᵏ⁺¹. Gli estremi superiori su effetti razionali e complessi
coincidono, perché entrambi appartengono a tutti gli intervalli. Ogni soglia
strettamente diversa dal valore limite viene separata dopo un numero finito
di passi. All'uguaglianza il metodo può restare inconcludente. La stima sui
passi non controlla il costo in bit delle frazioni.

## Interpretazione

Per due stati normalizzati con prior uguali, l'errore ottimo inteso come
infimo è tra (1 − U)/2 e (1 − L)/2. Una misura a più esiti seguita da una
decisione binaria si riduce a un effetto sommando gli elementi associati
alla prima risposta. Il calcolo ammette l'accesso congiunto a tutti i
registri presenti in D. Non determina l'ottimo per strategie locali adattive.

I [test](../tests/test_effect_bracket.py) confrontano il calcolo con il caso
singolare di valore √2, con il taglio (1 + √21)/8 su tre copie, con due
leggi binomiali di bias diversi e con due stati di Bell ortogonali. Il primo
esempio usa operatori non normalizzati e riguarda il guadagno grezzo.
