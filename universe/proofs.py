"""Certificato eseguibile del primo universo. Stampa 137 righe.

Una riga algebrica è dimostrata quando il resto è zero e l'espansione
libera dei cofattori ridà il polinomio. Le righe della sezione Tempo non
sono un resto: sono uguaglianze di razionali. La legge di addizione vale
a ogni grado `m ≤ 12`. Per `N ≤ 12`, `C_N² + S_N² − 1` è la coda e il
valore assoluto sta sotto il resto. Lo scarto di `C_N(x + y)` dalla legge
di gruppo sta sotto la coda di `exp(|x| + |y|)`, e se
`2|x| ≤ (N + 2) / 2` il resto sta sotto il doppio del primo termine.
Il collasso della serie, nel footer, è
`Universe.Qubit.expCoeff_hamiltonian`.

La ripartizione per ideali è `papers/qubit.md`. La completezza di
`Universe.Quotient.reduce` è `Universe.Dynamics.reduce_complete`. Queste
righe restano il testimone eseguibile: resto zero e ricostruzione libera.
L'indice dei lemmi è il README. `literal_sandwich` dà al modulo letterale
`‖Uψ‖²` gli stessi coefficienti del sandwich. Questo file, sul procedimento: riduce
`‖Uψ‖² − ‖ψ‖²`; sulla sfera usa `certify_extra` per `‖Uψ‖² − 1`;
sostituisce `nx`, `ny`, `nz` nei pesi di Born, gli stessi polinomi di
`axis_x_born0` e `axis_z_born0`; moltiplica la matrice
numerica nel punto `c = 3/5`, `s = 4/5`, `n = e_x` e, sullo stesso
punto, i pesi delle otto celle di tre copie di `Φ|0⟩`; confronta i polinomi
ridotti dei marginali nel caso `|φ⟩ = |0⟩`. `|00⟩` è il caso `α = 1`,
`β = 0`. Il fattore `‖φ‖²` e il cofattore `gA` stanno in
`marginal_left_gen` e `marginal_left_sphere`. La riga di associatività
confronta gli indici sull'anello `(i, j, k, nb, nc)` e le ampiezze con
`(U ⊗ I ⊗ I)` sull'anello `(u00, u01, u10, u11, a0, a1, b0, b1, c0, c1)`.
Il dettaglio cita `tensor_assoc`, `tensor_assoc_ui` e `tensor_assoc_obs`.
La sezione Osservatore costruisce CNOT su un anello di otto reali, il
determinante di un prodotto su un altro anello fresco, e il determinante
di CNOT(Φ|0⟩ ⊗ |0⟩) nel punto c = 3/5, s = 4/5, n = e_x. I nomi sono
`Universe.Observer.cnot_involutive`, `Universe.Observer.cnot_norm`,
`Universe.Observer.product_det`, `Universe.Observer.entangled_det`,
`Universe.Observer.point_entangled` e `Universe.Observer.point_not_product`.
Dopo CNOT la traccia parziale del sistema ha antidiagonale zero e
diagonale di Born (`Universe.Observer.decoherence`); prima, l'entrata
è α β̄ (`Universe.Observer.coherence_before`). L'apparato legge gli
stessi pesi su Φ|0⟩ e sullo stato generico
(`Universe.Observer.pointer_born`). Nel punto la purezza è 337/625
(`Universe.Observer.point_purity`). `Universe.Observer.reduceLeft_diag`,
`Universe.Observer.reduce_product`, `Universe.Observer.purity_before` e
`Universe.Observer.purity_sphere` restano solo in Lean. Due apparati, in
entrambi gli ordini e su entrambe le parentesizzazioni, danno
α|000⟩ + β|111⟩: le celle 1–6 hanno peso zero
(`Universe.Observer.two_pointers`, `Universe.Observer.observers_agree`,
`Universe.Observer.order_irrelevant`). Wigner legge l'amico con `cnot12`:
la catena è lo stesso stato del fan-out
(`Universe.Observer.chain_pointers`, `Universe.Observer.chain_is_fanout`,
`Universe.Observer.cnot12_involutive`) e i pesi delle celle 1–6 restano
zero (`Universe.Observer.chain_agree`). Disfare l'amico, `cnot01` due
volte, restituisce `|ψ⟩ ⊗ |0⟩ ⊗ |0⟩` e la coerenza `α β̄`
(`Universe.Observer.friend_undone`,
`Universe.Observer.reduceSystem_product`). Dopo `cnot12` la stessa porta
lascia `α|000⟩ + β|101⟩`: l'antidiagonale del sistema è zero e la
diagonale è il peso di Born (`Universe.Observer.copy_irreversible`).
Il marginale di Wigner resta quel peso
(`Universe.Observer.wigner_keeps_record`). Nel punto `c = 3/5`, `s = 4/5`,
`n = e_x`, con `ψ = Φ|0⟩`, disfare l'amico dà coerenza `12/25 i` e
purezza `1` (`Universe.Observer.point_undone`). Dopo la copia la
coerenza è `0`, la purezza è `337/625` e Wigner legge `9/25` e `16/25`
(`Universe.Observer.point_copied`). Un unitario locale sull'apparato
non cambia i due pesi del sistema. Il conto sta sull'anello
`(c, s, nx, ny, nz, a0r, a0i, a1r, a1i, a2r, a2i, a3r, a3i)`: lo stato è
generico. Lean lo prova per ogni `Quad`,
`Universe.Observer.no_signalling_any_0` e
`Universe.Observer.no_signalling_any_1`, e su `genericQuad`,
`Universe.Observer.no_signalling_gen_0` e
`Universe.Observer.no_signalling_gen_1`. Su tre qubit, sedici reali di
ampiezza più `c`, `s`, `n`, un unitario sul qubit di Wigner e uno sul
qubit dell'amico lasciano i pesi del sistema con resto zero
(`Universe.Observer.no_signalling_wigner`,
`Universe.Observer.no_signalling_friend`).
Una `U` su un qubit qualsiasi di uno stato generico di `n ≤ 4` qubit lascia
la norma con resto zero; Lean lo prova per ogni `n`
(`Universe.Qubits.norm_applyAt`).
Un unitario sul qubit `b` lascia il marginale del qubit `a ≠ b` con resto
zero, per `n = 2, 3, 4` e ogni coppia; Lean lo prova per ogni `n`
(`Universe.Qubits.no_signalling_at`).
Due matrici generiche su qubit diversi commutano sullo stato generico,
per `n = 2, 3, 4`; Lean lo prova per ogni coppia di matrici
(`Universe.Qubits.applyAt_comm`). La traccia parziale su un qubit ha
diagonale uguale al marginale (`Universe.Qubits.reduceAt_diag`). Su un
prodotto è `‖resto‖² |ψ⟩⟨ψ|` (`Universe.Qubits.reduceAt_product`).
Il fan-out di `|ψ⟩ ⊗ |0…0⟩`, un `CNOT` dal sistema verso ogni altro
qubit, è `α|0…0⟩ + β|1…1⟩` (`Universe.Qubits.fanout_ghz`). Ogni coppia
di qubit ha peso zero sulle celle in cui i due bit differiscono
(`Universe.Qubits.fanout_agree`). Per `n ≥ 2` il sistema ridotto è
diagonale con i pesi di Born (`Universe.Qubits.fanout_decoherence`).
Python lo controlla per `n ≤ 5` su un `ψ` generico.
`(n·σ)(m·σ) = (n·m) I + i (n×m)·σ` ha origine zero sull'anello
`(nx, ny, nz, mx, my, mz)`, senza regole (`Universe.Qubit.pauli_product`).
`UH = HU` ha origine libera zero
(`Universe.Symmetry.evolution_commutes_hamiltonian`).
`⟨Uψ|H|Uψ⟩ − ⟨ψ|H|ψ⟩` ha resto zero in `(gC, gN)`
(`Universe.Symmetry.energy_conserved`). Nel punto `c = 3/5`, `s = 4/5`,
`ψ = |0⟩` l'energia vale `0` lungo `e_x` e `1` lungo `e_z`, prima e dopo
`Φ` (`Universe.Symmetry.point_energy_x`, `Universe.Symmetry.point_energy_z`).
`G = |1⟩⟨1| ⊗ H` ha `G³ = G` e `G² = |1⟩⟨1| ⊗ I`
(`Universe.Interaction.generator_cube`, `Universe.Series.expCoeff_idem`).
La forma chiusa è l'evoluzione controllata
(`Universe.Interaction.controlled_from_hamiltonian`). Nel punto
`c = 0`, `s = 1`, `n = e_x` lo stato `|ψ⟩ ⊗ |0⟩` diventa `α|00⟩ − i β|11⟩`
(`Universe.Interaction.cnot_point`, `Universe.Interaction.cnot_point_born`).
Con l'apparato in `|0⟩` la coerenza del sistema ridotto è
`α β̄ · conj(⟨0|U|0⟩)`, con `⟨0|U|0⟩ = c − i s nz`
(`Universe.Interaction.partial_coherence`). La diagonale è il peso di
Born, modulo `(gC, gN)` (`Universe.Interaction.partial_diagonal`).
`ψ` valutato in `3/5`, `−4/5 i` e il coupling lungo `e_x` danno i tre
punti `(1, 0)`, `(3/5, 4/5)` e `(0, 1)`
(`Universe.Interaction.point_partial_idle`,
`Universe.Interaction.point_partial_mid`,
`Universe.Interaction.point_partial_flip`).
Dopo `CNOT` la lettura del puntatore è `(α, 0)` o `(0, β)`, con norme
i pesi di Born (`Universe.Composition.condition`,
`Universe.Interaction.luders`). Un secondo `CNOT` su un apparato fresco
ripete l'esito e azzera l'altro (`Universe.Interaction.repeatable`).
Nel punto `c = 3/5`, `s = 4/5`, `n = e_x` le norme sono `9/25` e `16/25`
(`Universe.Interaction.point_luders`, `Universe.Interaction.point_repeatable`).
La matrice di `U` in quel punto, come `V`, ha `V†V = I` e `VV† = I`
nell'anello libero (`Universe.Symmetry.point_basis_unitary`,
`Universe.Symmetry.point_basis_unitary_rev`). Allora
`V (U ψ) = (V U V†) (V ψ)` (`Universe.Symmetry.conj_evolution`) e
`V (V† φ) = φ` (`Universe.Symmetry.conj_inverse`). I pesi di Born di
`Vψ` nella base `V|k⟩` sono quelli di `ψ` (`Universe.Symmetry.conj_born`).
Nel punto `V(U|0⟩)` vale `−7/25` e `−24/25 i`, con pesi `1` e `0`
(`Universe.Symmetry.point_conj_evolution`, `Universe.Symmetry.point_conj_born`).
`U(c₁, s₁) U(c₂, s₂) − U(c₁c₂ − s₁s₂, s₁c₂ + c₁s₂)` ha resto zero
nell'ideale di `gN` solo, sull'anello fresco `(c1, s1, c2, s2, nx, ny, nz)`
(`Universe.Symmetry.evolution_compose`). Su due assi,
`U(c₁, s₁, n) U(c₂, s₂, m) = a I − i (b·σ)` ha origine zero sull'anello
`(c1, s1, c2, s2, nx, ny, nz, mx, my, mz)`, senza regole
(`Universe.Symmetry.evolution_compose_axes`). Senza quadrati il resto non è zero,
e il quadrato di `c1` da solo non paga la legge. `a² + |b|² − 1` ha resto zero
in `(gC, gN, gC2, gM)` (`Universe.Symmetry.axes_norm_free`,
`Universe.Symmetry.compose_axes_norm`): senza `gM` il resto non è zero, e
`gM` sta fuori da `reduce`, come `gA` e `gC2`. `c² + s² − 1` ha resto zero
con `c1² = 1 − s1²` e la regola extra `c2² = 1 − s2²`
(`Universe.Symmetry.compose_circle`): `gC2` sta fuori da `reduce`, come `gA`.
Nel punto `c₁ = c₂ = 3/5`, `s₁ = s₂ = 4/5`, `n = e_x` l'angolo composto è
`−7/25`, `24/25` e `U|0⟩ = −7/25 |0⟩ − 24/25 i |1⟩`. `evalAt` non legge
`c2` e `s2`. `evalAt2` li legge: `Universe.Symmetry.point_compose`.
Con `m = e_z` lo stesso punto dà `a = 9/25` e
`b = (12/25, −16/25, 12/25)`. `UₙUₘ|0⟩` e `UₘUₙ|0⟩` differiscono
sull'ampiezza di `|1⟩`; i pesi di Born sono `9/25` e `16/25` in entrambi
gli ordini. `evalAt3` legge anche `mx my mz`
(`Universe.Symmetry.point_axes`, `Universe.Symmetry.rotations_noncommute`).
Con `V = U` il resto di `V(Uψ) − (V U V†)(Vψ)` e dei pesi di Born è zero
(`Universe.Symmetry.conj_evolution_law`, `Universe.Symmetry.conj_born_law`).
La sezione Tempo confronta la convoluzione di coseno e seno con il
termine in `x + y`, per `m ≤ 12` e per le frazioni `0`, `±1`, `1/2`,
`3/5`, `−4/5` (`Universe.Angle.angle_add_cos`,
`Universe.Angle.angle_add_sin`). Per gli stessi valori, `C_N² + S_N² − 1`
è la coda `tailSum` e il valore assoluto sta sotto `remainder`
(`Universe.Angle.circle_tail`, `Universe.Angle.circle_bound`,
`Universe.Angle.exp_add`). Lo scarto fra `C_N(x + y)` e
`C_N(x) C_N(y) − S_N(x) S_N(y)`, e fra `S_N(x + y)` e
`S_N(x) C_N(y) + C_N(x) S_N(y)`, è la banda alta e sta sotto la coda di
`exp(|x| + |y|)` (`Universe.Angle.group_bound_cos`,
`Universe.Angle.group_bound_sin`). Se `2|x| ≤ (N + 2) / 2`, `remainder`
sta sotto il doppio del primo termine (`Universe.Angle.remainder_small`).
Il punto `φ = 1`, `N = 8` è `Universe.Angle.circle_eight`.
Lungo `e_x`, in `(C_N(φ), S_N(φ))`, `U|0⟩` ha ampiezze `C_N` e `−i S_N`
e pesi `C_N²`, `S_N²`; la somma dista da `1` al più del resto
(`Universe.Angle.angle_born`, `Universe.Evaluation.born_axis_x`,
`Universe.Evaluation.eval_bracket_axis_x`). Il punto `φ = 1/2`, `N = 4`
è `Universe.Angle.angle_half`. La lettura Python è sull'anello libero:
il quoziente sostituirebbe `c²` con `1 − s²`. `point_prob0` e
`point_prob1` restano il caso `3/5`, `4/5` di
`Universe.Epistemology.eval_prob_axis_x`.
"""

from __future__ import annotations

from universe.angle import addition_scan as addition_scan
from universe.angle import born_scan as born_scan
from universe.angle import circle_at_one as circle_at_one
from universe.angle import circle_scan as circle_scan
from universe.angle import group_scan as group_scan
from universe.angle import remainder_small_scan as remainder_small_scan
from universe.certificate.batch import batch_theorems as batch_theorems
from universe.certificate.dynamics import ComposePoint as ComposePoint
from universe.certificate.dynamics import axes_point as axes_point
from universe.certificate.dynamics import change_of_basis as change_of_basis
from universe.certificate.dynamics import compose_point as compose_point
from universe.certificate.model import Theorem as Theorem
from universe.certificate.render import ANALYTIC_PREMISE as ANALYTIC_PREMISE
from universe.certificate.render import render as render
from universe.certificate.research import research_theorems as research_theorems
from universe.certificate.runner import prove as prove
from universe.certificate.samples import BellPoint as BellPoint
from universe.certificate.samples import FriendPoint as FriendPoint
from universe.certificate.samples import LudersPoint as LudersPoint
from universe.certificate.samples import PartialReading as PartialReading
from universe.certificate.samples import bell_point as bell_point
from universe.certificate.samples import cnot_sample as cnot_sample
from universe.certificate.samples import corollary_cells as corollary_cells
from universe.certificate.samples import corollary_matrix as corollary_matrix
from universe.certificate.samples import corollary_point as corollary_point
from universe.certificate.samples import energy_point as energy_point
from universe.certificate.samples import friend_point as friend_point
from universe.certificate.samples import luders_point as luders_point
from universe.certificate.samples import modulus_gauss as modulus_gauss
from universe.certificate.samples import partial_points as partial_points
from universe.dynamics import axis_hamiltonian as axis_hamiltonian
from universe.dynamics import evolution as evolution
from universe.dynamics import evolution_cs as evolution_cs
from universe.dynamics import hamiltonian as hamiltonian
from universe.epistemology import born as born
from universe.epistemology import computational_projector as computational_projector
from universe.epistemology import expectation as expectation
from universe.epistemology import marginal as marginal
from universe.epistemology import norm_squared as norm_squared
from universe.interaction import closed_generator as closed_generator
from universe.interaction import coherence_factor as coherence_factor
from universe.interaction import condition as condition
from universe.interaction import controlled as controlled
from universe.interaction import generator as generator
from universe.interaction import partial_reduced as partial_reduced
from universe.interaction import projector_one as projector_one
from universe.interaction import reread as reread
from universe.observer import cnot as cnot
from universe.observer import cnot01 as cnot01
from universe.observer import cnot02 as cnot02
from universe.observer import cnot12 as cnot12
from universe.observer import determinant_2x2 as determinant_2x2
from universe.observer import no_signalling_gap as no_signalling_gap
from universe.observer import no_signalling_three as no_signalling_three
from universe.observer import purity as purity
from universe.observer import reduced as reduced
from universe.ontology import Operator as Operator
from universe.ontology import State as State
from universe.ontology import determinant as determinant
from universe.ontology import tensor_index as tensor_index
from universe.ontology import tensor_state as tensor_state
from universe.qubits import embed_qubit as embed_qubit
from universe.qubits import fanout as fanout
from universe.qubits import generic_state as generic_state
from universe.qubits import marginal_at as marginal_at
from universe.qubits import on_qubit as on_qubit
from universe.qubits import reduce_at as reduce_at
from universe.ring import ZERO_G as ZERO_G
from universe.ring import Gauss as Gauss
from universe.ring import Poly as Poly
from universe.ring import Ring as Ring
from universe.ring import g as g
from universe.worlds.qubit import QubitUniverse as QubitUniverse


def main() -> int:
    world = QubitUniverse()
    theorems = prove(world)
    print(render(theorems, world))
    return 0 if all(theorem.holds for theorem in theorems) else 1
