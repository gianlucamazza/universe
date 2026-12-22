"""Finite observer access families, with one physical qubit per incidence."""

from fractions import Fraction
from itertools import combinations

from universe.block_records import block_records
from universe.ring import Gauss


def encode(
    n: int, edges: tuple[int, ...], a: Fraction, b: Fraction
) -> tuple[tuple[int, ...], dict[int, Gauss], dict[int, Gauss]]:
    """Return observer masks and pure branches. Exponential in excess incidences."""
    if n < 1 or not edges or any(e <= 0 or e.bit_length() > n for e in edges):
        raise ValueError("nonempty observer groups required")
    if any(x & y in (x, y) for x, y in combinations(edges, 2)):
        raise ValueError("expected distinct minimal groups")
    ports = [0] * n
    offset = 0
    for edge in edges:
        for i in range(n):
            if edge & (1 << i):
                ports[i] |= 1 << offset
                offset += 1
    u, v = block_records(tuple(e.bit_count() for e in edges), a, b)
    return tuple(ports), u, v


def local_mask(ports: tuple[int, ...], group: int) -> int:
    """Map an observer coalition to all its physical registers."""
    if group < 0 or group.bit_length() > len(ports):
        raise ValueError("unknown observer")
    mask = 0
    for i, port in enumerate(ports):
        if group & (1 << i):
            mask |= port
    return mask
