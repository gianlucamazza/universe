"""Due registri: `Universe.ProductOptimum` contro il calcolo diretto."""

import random
from fractions import Fraction as F
from itertools import product

import pytest

from universe.channel_optimum import (
    HADAMARD,
    HALVED,
    KICKED,
    PHASE_GATE,
    beating_gate,
    below,
    det_sq,
    frob,
    maximum,
)
from universe.channel_optimum import value as value1
from universe.kraus_channels import (
    IDENTITY,
    KET0,
    KET1,
    PAULI_X,
    PAULI_Y,
    PAULI_Z,
    ROTATION,
    check_channel,
    dagger,
    damp_terms,
    depol_terms,
    flip_terms,
    gain,
    identity,
    is_isometry,
    is_unital,
    kron,
    matmul,
    outer,
    phase_terms,
    raw_apply,
)
from universe.product_optimum import (
    FLIP_SECOND,
    above,
    bil,
    bound,
    cut_certificate,
    pair_bound,
    pair_gate,
    polar_certificate,
    polar_matrix,
    polar_maximum,
    product_value,
    tensor,
    twin_terms,
    value,
)
from universe.ring import g

CROSS = outer(KET0, KET1)
#: Porte isometriche esatte su un registro.
GATES1 = [
    IDENTITY,
    PAULI_X,
    PAULI_Y,
    PAULI_Z,
    ROTATION,
    PHASE_GATE,
    matmul(ROTATION, PHASE_GATE),
    matmul(PAULI_X, ROTATION),
]
#: CNOT e scambio: porte non prodotto.
CNOT = (
    (g(1), g(0), g(0), g(0)),
    (g(0), g(1), g(0), g(0)),
    (g(0), g(0), g(0), g(1)),
    (g(0), g(0), g(1), g(0)),
)
SWAP = (
    (g(1), g(0), g(0), g(0)),
    (g(0), g(0), g(1), g(0)),
    (g(0), g(1), g(0), g(0)),
    (g(0), g(0), g(0), g(1)),
)
#: Una porta che crea entanglement: rotazione controllata dal primo bit.
CROT = (
    (g(1), g(0), g(0), g(0)),
    (g(0), g(1), g(0), g(0)),
    (g(0), g(0), g(F(3, 5)), g(F(4, 5))),
    (g(0), g(0), g(F(4, 5)), g(F(-3, 5))),
)


def _gates2():
    gates = [kron(a, b) for a, b in product(GATES1, repeat=2)]
    twisted = []
    for w in (CNOT, SWAP, CROT):
        twisted += [
            w,
            matmul(w, kron(ROTATION, PAULI_X)),
            matmul(kron(PAULI_Y, ROTATION), w),
        ]
        twisted += [matmul(w, matmul(kron(ROTATION, ROTATION), w))]
    assert all(is_isometry(w) for w in gates + twisted)
    return gates + twisted


GATES2 = _gates2()
BLOCKS = {
    "flip": raw_apply(flip_terms(F(1, 5)), CROSS),
    "phase": raw_apply(phase_terms(F(1, 5)), CROSS),
    "depol": raw_apply(depol_terms(F(1, 4)), CROSS),
    "damp": raw_apply(damp_terms(F(3, 5)), CROSS),
    "kicked": raw_apply(KICKED, CROSS),
    "halved": raw_apply(HALVED, CROSS),
}


def test_product_gates_multiply():
    """`gain_kron`, `kron_isometry`, `product_value`."""
    for c1, c2 in product(BLOCKS.values(), repeat=2):
        for u1, u2 in product(GATES1[:5], repeat=2):
            assert is_isometry(kron(u1, u2))
            assert value(kron(u1, u2), kron(c1, c2)) == product_value(u1, c1, u2, c2)


def test_certificate_bounds_every_gate():
    """`certificate`: un certificato qualunque limita ogni porta."""
    rng = random.Random(92)
    for _ in range(20):
        pieces = [
            (
                F(rng.randint(0, 5), 4),
                tuple(
                    g(F(rng.randint(-3, 3), 2), F(rng.randint(-3, 3), 3))
                    for _ in range(4)
                ),
                tuple(
                    g(F(rng.randint(-3, 3), 2), F(rng.randint(-3, 3), 3))
                    for _ in range(4)
                ),
            )
            for _ in range(rng.randint(1, 4))
        ]
        block = bil(pieces, 4)
        limit = bound(block, pieces)
        assert all(value(w, block) <= limit for w in GATES2)


POLAR = {
    "flip": (PAULI_X, F(1)),
    "phase": (PAULI_X, F(3, 5)),
    "depol": (PAULI_X, F(3, 4)),
    "damp": (PAULI_X, F(3, 5)),
}


@pytest.mark.parametrize("name", sorted(POLAR))
def test_polar_certificate_on_one_record(name):
    """`polar_certificate`, `polar_upper`: C = P X, costi uguali a tr P."""
    block, (gate, t) = BLOCKS[name], POLAR[name]
    pieces = polar_certificate(block, gate)
    assert bil(pieces, 2) == block
    assert bound(block, pieces) == t * t == polar_maximum(block, gate)
    assert value1(gate, block) == t * t  # raggiunto
    assert all(value1(u, block) <= t * t for u in GATES1)


@pytest.mark.parametrize("first,second", list(product(sorted(POLAR), repeat=2)))
def test_two_polar_blocks_bound_every_gate(first, second):
    """`product_polar`: il limite vale anche per le porte non prodotto, ed
    è raggiunto da X ⊗ X."""
    c1, c2 = BLOCKS[first], BLOCKS[second]
    t = POLAR[first][1] * POLAR[second][1]
    pieces = tensor(polar_certificate(c1, PAULI_X), polar_certificate(c2, PAULI_X))
    block = kron(c1, c2)
    assert bil(pieces, 4) == block  # `bil_kron`
    assert bound(block, pieces) == t * t  # `cost_kron`
    assert polar_maximum(block, kron(PAULI_X, PAULI_X)) == t * t
    assert value(kron(PAULI_X, PAULI_X), block) == t * t
    assert all(value(w, block) <= t * t for w in GATES2)


def test_mixed_pair_point():
    """`mixed_pair`: bit flip 1/5 e depolarizzante 1/4, massimo 9/16."""
    block = kron(BLOCKS["flip"], BLOCKS["depol"])
    assert polar_maximum(block, kron(PAULI_X, PAULI_X)) == F(9, 16)
    assert value(kron(PAULI_X, PAULI_X), block) == F(9, 16)
    assert max(value(w, block) for w in GATES2) == F(9, 16)


def test_non_unital_pair():
    """Lo smorzamento non è unitale; il limite è lo stesso prodotto."""
    terms = damp_terms(F(3, 5))
    assert not is_unital(terms)
    block = kron(BLOCKS["damp"], BLOCKS["damp"])
    # Il blocco prodotto è il blocco del canale prodotto sulla coppia
    # (`independent_block`, `independent_qubits`).
    pair = [(w1 * w2, kron(k1, k2)) for w1, k1 in terms for w2, k2 in terms]
    check_channel(pair)
    e00 = (g(1), g(0), g(0), g(0))
    e11 = (g(0), g(0), g(0), g(1))
    assert raw_apply(pair, outer(e00, e11)) == block
    assert polar_maximum(block, kron(PAULI_X, PAULI_X)) == F(81, 625)
    assert all(value(w, block) <= F(81, 625) for w in GATES2)


def test_twin_phase_point():
    """`twin_complete`, `twin_phase`: un canale correlato, massimo 9/25."""
    terms = twin_terms(F(1, 5))
    check_channel(terms)
    e00 = (g(1), g(0), g(0), g(0))
    e01 = (g(0), g(1), g(0), g(0))
    block = raw_apply(terms, outer(e00, e01))
    assert polar_maximum(block, FLIP_SECOND) == F(9, 25)
    assert value(FLIP_SECOND, block) == F(9, 25)
    assert max(value(w, block) for w in GATES2) == F(9, 25)
    # Non è un prodotto di canali: sul prodotto dei flip di fase indipendenti
    # con la stessa marginale il blocco è diverso.
    independent = kron(
        raw_apply(phase_terms(F(1, 5)), outer(KET0, KET0)), BLOCKS["phase"]
    )
    assert independent == block  # stesso blocco su questa coppia di parole
    e11 = (g(0), g(0), g(0), g(1))
    other = raw_apply(terms, outer(e00, e11))
    product_block = kron(BLOCKS["phase"], BLOCKS["phase"])
    assert other != product_block and other == outer(e00, e11)


@pytest.mark.parametrize("p", [F(0), F(1, 5), F(1, 2), F(1)])
def test_twin_channel_over_parameters(p):
    terms = twin_terms(p)
    check_channel(terms)
    e00 = (g(1), g(0), g(0), g(0))
    e01 = (g(0), g(1), g(0), g(0))
    block = raw_apply(terms, outer(e00, e01))
    t = 1 - 2 * p
    gate = FLIP_SECOND if t >= 0 else matmul(FLIP_SECOND, kron(PAULI_Z, IDENTITY))
    if t < 0:
        gate = tuple(tuple(g(-1) * z for z in row) for row in FLIP_SECOND)
    assert polar_maximum(block, gate) == t * t
    assert all(value(w, block) <= t * t for w in GATES2)


def test_polar_certificate_rejects_bad_input():
    block = BLOCKS["flip"]
    with pytest.raises(ValueError):  # C 1† non è positivo
        polar_certificate(block, IDENTITY)
    with pytest.raises(ValueError):  # non isometrica
        polar_certificate(block, HADAMARD)
    with pytest.raises(ValueError):  # dimensione
        polar_certificate(block, kron(PAULI_X, PAULI_X))
    with pytest.raises(ValueError):
        value(HADAMARD, block)
    with pytest.raises(TypeError):
        value(PAULI_X, [[g(1)]])
    with pytest.raises(ValueError):
        twin_terms(F(3, 2))
    with pytest.raises(ValueError):
        twin_terms(0.5)


def test_bound_rejects_bad_certificates():
    block = BLOCKS["flip"]
    good = polar_certificate(block, PAULI_X)
    with pytest.raises(ValueError):  # non ricompone il blocco
        bound(BLOCKS["phase"], good)
    with pytest.raises(ValueError):  # peso negativo
        bound(block, [(F(-1), KET0, KET1)])
    with pytest.raises(TypeError):
        bound(block, [(0.5, KET0, KET1)])
    with pytest.raises(TypeError):
        bound(block, [(F(1), KET0)])
    with pytest.raises(ValueError):
        bound(block, [(F(1), KET0, (g(1),))])


@pytest.mark.parametrize("first,second", [("kicked", "kicked"), ("kicked", "halved")])
def test_product_gates_reach_below_the_product_of_cuts(first, second):
    """`product_lower`, `kicked_pair`: sotto i due tagli una porta prodotto
    razionale supera il prodotto."""
    c1, c2 = BLOCKS[first], BLOCKS[second]
    for q1, q2 in [(F(1, 2), F(1, 2)), (F(7, 10), F(18, 25)), (F(72, 100), F(7, 10))]:
        if not (below(c1, q1) and below(c2, q2)):
            continue
        u1, u2 = beating_gate(c1, q1), beating_gate(c2, q2)
        assert u1 is not None and u2 is not None
        assert value(kron(u1, u2), kron(c1, c2)) > q1 * q2
    assert below(c1, F(7, 10)) and not below(c1, F(73, 100))


def _split(q, x, y):
    """I due razionali di `product_gates_cut`."""
    return (q + x * y) / (2 * y), 2 * q * y / (q + x * y)


def test_product_gates_cut_split():
    """`product_gates_cut`: da V² > q a q = q₁ q₂ con qᵢ sotto i tagli."""
    c1, c2 = BLOCKS["kicked"], BLOCKS["halved"]
    for u1, u2 in product(GATES1, repeat=2):
        x, y = value1(u1, c1), value1(u2, c2)
        if x * y == 0:
            continue
        for q in (F(0), x * y / 2, x * y * F(99, 100)):
            q1, q2 = _split(q, x, y)
            assert q1 * q2 == q and 0 <= q1 < x and 0 <= q2 < y
            assert below(c1, q1) and below(c2, q2)


@pytest.mark.parametrize("name", sorted(BLOCKS))
def test_cut_certificate_bounds_every_gate(name):
    """`cut_bil`, `cut_cost_left`, `cut_cost`, `product_above`: il
    certificato razionale di costo al più F + 2δ limita ogni porta, e sul
    prodotto anche le porte non prodotto."""
    block = BLOCKS[name]
    f, d = frob(block), det_sq(block)
    for delta in (F(1, 5), F(1, 3), F(1), F(2)):
        if delta * delta < d:
            continue
        pieces = cut_certificate(block, delta)
        limit = bound(block, pieces)
        kappa = d + delta * f + delta * delta
        assert limit == (f + 2 * delta) * (2 * d + delta * f) / kappa
        assert limit <= f + 2 * delta
        assert all(value1(u, block) <= limit for u in GATES1)
        both = tensor(pieces, pieces)
        square = kron(block, block)
        assert bound(square, both) == limit * limit
        assert all(value(w, square) <= limit * limit for w in GATES2)


def test_cut_certificate_on_random_blocks():
    rng = random.Random(17)
    for _ in range(40):
        block = tuple(
            tuple(
                g(F(rng.randint(-3, 3), 2), F(rng.randint(-3, 3), 3)) for _ in range(2)
            )
            for _ in range(2)
        )
        f, d = frob(block), det_sq(block)
        delta = F(rng.randint(1, 9), 2)
        while delta * delta < d:
            delta *= 2
        limit = bound(block, cut_certificate(block, delta))
        assert limit <= f + 2 * delta
        assert all(value1(u, block) <= limit for u in GATES1)


def test_cut_certificate_rejects_bad_input():
    block = BLOCKS["kicked"]
    with pytest.raises(ValueError):  # δ² < D
        cut_certificate(block, F(1, 10))
    with pytest.raises(ValueError):
        cut_certificate(block, F(-1))
    with pytest.raises(ValueError):
        cut_certificate(block, 0.5)
    with pytest.raises(ValueError):  # κ = 0
        cut_certificate(((g(0), g(0)), (g(0), g(0))), F(0))
    with pytest.raises(ValueError):
        cut_certificate(kron(block, block), F(1))


def test_above_is_the_upper_cut():
    """`Above`: sul taglio o sopra, senza radici."""
    kicked, halved = BLOCKS["kicked"], BLOCKS["halved"]
    assert above(halved, F(3, 4)) and not above(halved, F(74, 100))
    assert not below(halved, F(3, 4)) and below(halved, F(74, 100))
    # 3/8 + √2/4 = 0,7285…: irrazionale, nessun razionale sta sul taglio.
    assert above(kicked, F(7286, 10000)) and not above(kicked, F(7285, 10000))
    assert below(kicked, F(7285, 10000)) and not below(kicked, F(7286, 10000))
    for name, block in BLOCKS.items():
        for k in range(0, 41):
            t = F(k, 40)
            assert above(block, t) != below(block, t), name
    with pytest.raises(TypeError):
        above(kicked, 0.75)


@pytest.mark.parametrize("first,second", list(product(sorted(BLOCKS), repeat=2)))
def test_no_gate_exceeds_the_product_of_upper_cuts(first, second):
    """`product_upper`: ogni porta della coppia sta sotto t₁ t₂."""
    c1, c2 = BLOCKS[first], BLOCKS[second]
    block = kron(c1, c2)
    best = max(value(w, block) for w in GATES2)
    for k1, k2 in product(range(0, 21), repeat=2):
        t1, t2 = F(k1, 20), F(k2, 20)
        if above(c1, t1) and above(c2, t2):
            assert best <= pair_bound(c1, c2, t1, t2)
    with pytest.raises(ValueError):
        pair_bound(c1, c2, F(-1), F(1))


def test_kicked_pair_is_only_a_supremum():
    """`kicked_pair`: l'estremo superiore su tutte le porte è
    (3/8 + √2/4)², fra 0,5307 e 0,5309."""
    c = BLOCKS["kicked"]
    block = kron(c, c)
    t = F(7286, 10000)
    assert all(value(w, block) <= pair_bound(c, c, t, t) for w in GATES2)
    q = F(7285, 10000)
    u = beating_gate(c, q)
    assert u is not None and value(kron(u, u), block) > q * q
    assert polar_matrix(c) is None and pair_gate(c, c) is None


def test_halved_pair_has_a_rational_maximum():
    """`halved_pair`: su un registro 3/4 non è raggiunto; sulla coppia 9/16
    è raggiunto da una porta razionale."""
    c = BLOCKS["halved"]
    t, w = polar_matrix(c)
    assert t == F(3, 4)
    assert matmul(dagger(w), w) == tuple(
        tuple(g(F(3, 4)) if r == k else g(0) for k in range(2)) for r in range(2)
    )
    assert gain(w, c) == g(F(3, 4))
    # `halvedPolar`.
    assert w == (
        (g(F(1, 4), F(-1, 4)), g(F(-1, 4), F(-3, 4))),
        (g(F(3, 4), F(1, 4)), g(F(-1, 4), F(1, 4))),
    )
    gate = pair_gate(c, c)
    assert gate is not None and is_isometry(gate)
    assert gate == tuple(tuple(g(F(4, 3)) * z for z in row) for row in kron(w, w))
    block = kron(c, c)
    assert value(gate, block) == F(9, 16) == pair_bound(c, c, F(3, 4), F(3, 4))
    assert all(value(g2, block) <= F(9, 16) for g2 in GATES2)
    # Nessuna porta locale razionale raggiunge 3/4, quindi nessun prodotto.
    assert maximum(c) is None
    assert all(value1(u, c) < F(3, 4) for u in GATES1)
    assert all(
        value(kron(a, b), block) < F(9, 16) for a, b in product(GATES1, repeat=2)
    )


def test_pair_gate_on_blocks_with_local_maxima():
    """`product_maximum`: dove i massimi locali esistono, il prodotto è
    raggiunto anche da una porta prodotto razionale."""
    c = BLOCKS["flip"]
    best = maximum(c)
    assert best is not None and best[0] == 1
    gate = pair_gate(c, c)
    assert gate is not None and is_isometry(gate)
    assert value(gate, kron(c, c)) == 1
    assert value(kron(best[1], best[1]), kron(c, c)) == 1
    # D = 0: nessuna matrice polare da questa formula.
    assert polar_matrix(BLOCKS["phase"]) is None
    assert pair_gate(BLOCKS["phase"], c) is None
    with pytest.raises(ValueError):
        polar_matrix(identity(4))
