"""Small exact operations used by the finite checks.

A vertex set or edge set is a bit mask. In the two-current routines,
an edge (x,y,p,q) has exp(K_xy)=p/q. The even and odd occupancy weights
are cosh(K_xy) and sinh(K_xy). Multiplying both by 2*p*q makes them
integers. The all-vacant state in a pair of currents is counted separately
from positive even-even occupancy.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import prod

PAIRINGS = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))


def binary_splits(size, edges, odd_vertices):
    """Enumerate the edge subsets of a connected graph with prescribed boundary."""
    adjacency = [[] for _ in range(size)]
    for edge, (v, w) in enumerate(edges):
        adjacency[v].append((w, edge))
        adjacency[w].append((v, edge))
    order, parent = [0], {0: None}
    for v in order:
        for w, edge in adjacency[v]:
            if w not in parent:
                parent[w] = (v, edge)
                order.append(w)
    assert len(order) == size
    tree = [(w, *parent[w]) for w in reversed(order[1:])]
    tree_edges = {edge for _, _, edge in tree}
    chords = [e for e in range(len(edges)) if e not in tree_edges]
    source = 0
    for v in odd_vertices:
        source ^= 1 << v
    for pattern in range(1 << len(chords)):
        residue, subset = source, 0
        for j, e in enumerate(chords):
            if (pattern >> j) & 1:
                v, w = edges[e]
                residue ^= (1 << v) ^ (1 << w)
                subset |= 1 << e
        for w, v, e in tree:
            if (residue >> w) & 1:
                residue ^= (1 << v) ^ (1 << w)
                subset |= 1 << e
        assert residue == 0
        yield subset


def components(size, edges, subset):
    """Return component bitmasks and the number of splits into two colours."""
    labels = [1 << v for v in range(size)]
    nullity = 0
    for e, (v, w) in enumerate(edges):
        if not (subset >> e) & 1:
            continue
        first, second = labels[v], labels[w]
        if first == second:
            nullity += 1
        else:
            merged = first | second
            labels = [merged if k == first or k == second else k for k in labels]
    return labels, 1 << nullity


def transform(values):
    """Walsh transform in place, used for integer spin moments."""
    stride = 1
    while stride < len(values):
        for start in range(0, len(values), 2 * stride):
            for left in range(start, start + stride):
                right = left + stride
                a, b = values[left], values[right]
                values[left], values[right] = a + b, a - b
        stride *= 2
    return values


def component_partition(vertices, edges, occupied):
    blocks = [1 << i for i in range(vertices.bit_length()) if vertices & (1 << i)]
    for index, (a, b, _, _) in enumerate(edges):
        if occupied & (1 << index):
            ends = (1 << a) | (1 << b)
            merged = sum(block for block in blocks if block & ends)
            blocks = [block for block in blocks if not block & ends]
            blocks.append(merged)
    return tuple(sorted(blocks))


def current_configurations(edges, first_domain=None):
    """Stream source masks, occupied edges and joint weights of both colours."""
    options = []
    for a, b, numerator, denominator in edges:
        ends = (1 << a) | (1 << b)
        ch = numerator**2 + denominator**2
        sh = numerator**2 - denominator**2
        unit = 2 * numerator * denominator
        active = first_domain is None or first_domain & ends == ends
        ch1, sh1 = (ch, sh) if active else (unit, 0)
        states = ((0, 0, False, unit**2), (0, 0, True, ch1 * ch - unit**2),
                  (ends, 0, True, sh1 * ch), (0, ends, True, ch1 * sh),
                  (ends, ends, True, sh1 * sh))
        options.append([state for state in states if state[-1]])
    for assignment in product(*options):
        source = parity = occupied = 0
        weight = 1
        for index, (odd1, odd2, is_open, multiplicity) in enumerate(assignment):
            source ^= odd1
            parity ^= odd2
            occupied |= is_open << index
            weight *= multiplicity
        yield source, parity, occupied, weight


def submasks(mask):
    subset = mask
    while True:
        yield subset
        if subset == 0:
            return
        subset = (subset - 1) & mask


def occupied_law(edges):
    law = defaultdict(Counter)
    for left, right, occupied, weight in current_configurations(edges):
        if left.bit_count() <= 2 and right.bit_count() <= 2:
            law[left, right][occupied] += weight
    return law


def spin_sum(domain, edges, source=0):
    """Uniform-spin partition or unnormalized spin product, exp(J)=num/den."""
    if source & ~domain:
        return Fraction(0)
    active = [(a, b, num, den) for a, b, num, den in edges
              if domain & (1 << a) and domain & (1 << b)]
    signed = 0
    for configuration in submasks(domain):
        weight = prod(den**2 if ((configuration >> a) ^ (configuration >> b)) & 1
                      else num**2 for a, b, num, den in active)
        signed += (-1)**((configuration & source).bit_count()) * weight
    return Fraction(signed, 2**domain.bit_count() * prod(num*den for _, _, num, den in active))


def matrix(rows, cols, entry):
    return [[entry(i, j) for j in range(cols)] for i in range(rows)]


def multiply(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in a]


def inverse_and_det(a):
    n = len(a)
    rows = [list(row) + [Fraction(i == j) for j in range(n)] for i, row in enumerate(a)]
    det = 1
    for i in range(n):
        k = next(k for k in range(i, n) if rows[k][i])
        if k != i:
            rows[i], rows[k] = rows[k], rows[i]
            det = -det
        pivot = rows[i][i]
        det *= pivot
        rows[i] = [x / pivot for x in rows[i]]
        for k, row in enumerate(rows):
            if k != i and row[i]:
                c = row[i]
                rows[k] = [x - c * y for x, y in zip(row, rows[i])]
    return [row[n:] for row in rows], det
