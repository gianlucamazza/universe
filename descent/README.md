# descent

Sottoprogetto Lean separato, con Mathlib. Dimostra il criterio aritmetico della
[nota sul massimo razionale](../researches/massimo-razionale.md) in ogni dimensione,
per le definizioni del nucleo `Universe`, che importa come dipendenza locale. Il
nucleo non dipende da questo sottoprogetto.

| Modulo              | Contenuto                                                                        |
| ------------------- | -------------------------------------------------------------------------------- |
| `Descent.Root`      | una radice positiva con quadrato e traccia in F ha entrate in F (`root_mem`)     |
| `Descent.TraceNorm` | il massimo complesso di \|tr(UM)\| è tr √(M†M), raggiunto anche per M singolare  |
| `Descent.Cayley`    | le unitarie su un sottocampo denso e chiuso per coniugio approssimano il massimo |
| `Descent.Criterion` | il criterio per le porte su ℚ(i) (`criterion`, `maximum_iff`)                    |
| `Descent.Odd`       | dimensione dispari e C invertibile: un ottimo razionale è raggiunto              |

```sh
cd descent
lake exe cache get        # scarica Mathlib già compilata: alcuni GB
lake build --wfail
lake env lean Audit.lean  # solo assiomi standard
```

Il job CI `descent` esegue build e audit separatamente dal nucleo.
In locale `./check.sh` verifica solo il nucleo. Per il sottoprogetto
eseguire anche i comandi qui sopra.
La versione di Lean è la stessa del nucleo e quella di Mathlib è fissata in
`lake-manifest.json`; vanno aggiornate insieme.
