import random
import xml.etree.ElementTree as ET
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

import pytest

from universe import fragment_criterion
from universe.local_recovery import (
    best,
    coherence,
    collision,
    flip_witness,
    gram,
    norm_sq,
    signal,
    strings,
    weight,
    witness,
)
from universe.ring import g

FIGURE = Path(__file__).resolve().parents[1] / "papers/figures/interferenza.svg"
ZERO, ONE, MINUS, IM = g(0), g(1), g(-1), g(0, 1)


def _cases():
    # Tutte le coppie a un sito con ampiezze 0, ±1, ±i; a due siti con 0, ±1, i;
    # a tre siti un campione con ampiezze miste.
    for values, sites in (
        ((ZERO, ONE, MINUS, IM, g(0, -1)), 1),
        ((ZERO, ONE, MINUS, IM), 2),
    ):
        vectors = [
            list(t)
            for t in product(values, repeat=1 << sites)
            if any(not x.is_zero() for x in t)
        ]
        if sites == 2:
            vectors = random.Random(2).sample(vectors, 40)
        yield from ((u, v, sites) for u, v in product(vectors, repeat=2))
    rng = random.Random(3)
    values = (ZERO, ZERO, ONE, MINUS, IM, g(Q(1, 2), Q(1, 2)), g(2, -1))
    for _ in range(120):
        u = [rng.choice(values) for _ in range(8)]
        v = [rng.choice(values) for _ in range(8)]
        if any(not x.is_zero() for x in u) and any(not x.is_zero() for x in v):
            yield u, v, 3


def test_parseval_criterion_and_bound():
    count = destructive = 0
    for u, v, sites in _cases():
        for access in range(1 << sites):
            total = sum(norm_sq(signal(u, v, *s)) for s in strings(access))
            w = weight(u, v, access)
            assert w == collision(u, v, access)
            assert total == (1 << access.bit_count()) * w
            found = witness(u, v, access)
            assert (found is not None) == (w != 0)
            flips = flip_witness(u, v, access)
            assert flips is None or found is not None
            destructive += found is not None and flips is None
            _, top = best(u, v, access)
            assert (1 << access.bit_count()) * top >= w
            count += 1
    assert count == 24 * 24 * 2 + 40 * 40 * 4 + 120 * 8
    # Casi in cui i soli flip si cancellano e una porta di fase recupera.
    assert destructive == 106


def test_gram_entry_is_inner_product_of_components():
    u = [ONE, IM, ZERO, MINUS]
    v = [IM, ONE, ONE, ZERO]
    G = gram(u, v, 1)
    # sito 0 accessibile; componenti sul sito 1: u_0 = (u[0], u[2]), u_1 = (u[1], u[3])
    assert G[0, 1] == u[0].conj() * v[1] + u[2].conj() * v[3]
    assert G[1, 0] == u[1].conj() * v[0] + u[3].conj() * v[2]


def test_bridge_to_system_coherence():
    rng = random.Random(5)
    values = (ZERO, ONE, MINUS, IM, g(Q(3, 5), Q(4, 5)))
    phase = g(Q(3, 5), Q(-4, 5))
    for _ in range(300):
        u = [rng.choice(values) for _ in range(8)]
        v = [rng.choice(values) for _ in range(8)]
        if all(x.is_zero() for x in u) or all(x.is_zero() for x in v):
            continue
        x, z = rng.randrange(8), rng.randrange(8)
        assert coherence(u, v, x, z, phase) == signal(u, v, x, z) * phase


def test_signed_parity_needs_a_phase_gate():
    # Parità con segno di RecordReversal, a meno della scala h = (1+i)/2.
    u = [ONE, ZERO, ZERO, ONE]
    v = [ZERO, ONE, MINUS, ZERO]
    for access in (1, 2, 3):
        assert flip_witness(u, v, access) is None
        assert witness(u, v, access) is not None
        assert weight(u, v, access) > 0
    # Primo registro accessibile: IM e X si cancellano, XZ vale 2.
    assert signal(u, v, 0, 0).is_zero() and signal(u, v, 1, 0).is_zero()
    assert signal(u, v, 1, 1) == g(-2)
    # Entrambi accessibili: Z sul sito 0 e X sul sito 1 portano v su u.
    assert signal(u, v, 2, 1) == g(-2)
    assert best(u, v, 3)[1] == 4


def test_agrees_with_fragment_criterion_on_nonnegative_amplitudes():
    for sites, values in ((1, (0, 1, 2)), (2, (0, 1))):
        dim = 1 << sites
        for u, v in product(
            [t for t in product(values, repeat=dim) if any(t)], repeat=2
        ):
            gu, gv = [g(x) for x in u], [g(x) for x in v]
            for access in range(dim):
                ok = fragment_criterion.witness(u, v, access) is not None
                assert ok == (weight(gu, gv, access) != 0)
                assert ok == (flip_witness(gu, gv, access) is not None)
                for d in range(dim):
                    if not d & ~access:
                        gain = fragment_criterion.gain(u, v, d)
                        assert signal(gu, gv, d, 0) == g(gain)


def test_triangle_reaches_one_with_three_sites_only_beyond_flips():
    u = [ONE] + [ZERO] * 7
    v = [ZERO] * 8
    v[3], v[5], v[6] = g(Q(1, 3)), g(Q(2, 3)), g(Q(2, 3))
    assert weight(u, v, 7) == 1
    assert best(u, v, 7)[1] == Q(4, 9)
    assert weight(u, v, 6) == Q(4, 9)


def test_invalid_inputs():
    with pytest.raises(ValueError):
        weight([ONE], [ONE, ZERO], 0)
    with pytest.raises(ValueError):
        weight([ONE, ZERO], [ZERO, ZERO], 0)
    with pytest.raises(ValueError):
        weight([ONE, ZERO], [1, 0], 0)
    with pytest.raises(ValueError):
        signal([ONE, ZERO], [ONE, ZERO], 2, 0)


def test_figure_numbers():
    root = ET.parse(FIGURE).getroot()
    texts = {}
    for el in root.iter("{http://www.w3.org/2000/svg}text"):
        texts.setdefault(el.get("y"), []).append(el.text.replace("−", "-"))
    # L è il sito 1, accessibile; R è il sito 0.
    u = [ONE, ZERO, ZERO, ONE]
    v = [ZERO, ONE, MINUS, ZERO]
    G = gram(u, v, 2)
    shown = [[G[0, 0], G[0, 2]], [G[2, 0], G[2, 2]]]
    assert [x.re for row in shown for x in row] == [0, -1, 1, 0]
    assert texts["190"][-2:] == ["0", "-1"] and texts["218"][-2:] == ["1", "0"]
    assert weight(u, v, 2) == 2
    values = [signal(u, v, x, z) for x, z in ((0, 0), (0, 2), (2, 0), (2, 2))]
    assert [str(x.re) for x in values] == texts["262"][-4:] == ["0", "0", "0", "2"]
    assert sum(norm_sq(x) for x in values) == 2 * weight(u, v, 2)
