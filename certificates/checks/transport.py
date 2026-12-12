"""Enumerate the two middle-colour sectors, then check the spin inequality.

The labelled enumeration streams at most 4**8 assignments. Its connectivity
tables have at most 2**8 entries. The separate spin sums have at most 64 states.
"""

from collections import Counter, defaultdict
from itertools import product
from math import prod

from .common import components
from .common import transform


def profiles(size):
    return [
        {(u, v): 1 for u, v in product(range(size), repeat=2) if u != v},
        {(u, v): 1 + (u + 2 * v) % 4 for u, v in product(range(size), repeat=2)},
        {(u, (u + 1) % size): 1 + u for u in range(size)},
    ]


def labelled(size, edges, marks):
    pieces = [components(size, edges, mask)[0] for mask in range(1 << len(edges))]
    vertex = [1 << i for i in range(size)]
    raw_sectors, star_sectors = {}, defaultdict(list)
    raw = [Counter(), Counter()]
    hits = [0, 0]
    stars = [Counter(), Counter()]
    qualified = [Counter(), Counter()]
    orders = [(0, 1, 2, 3), (0, 2, 1, 3)]
    for sector, (i, j, k, l) in enumerate(orders):
        raw_sectors[vertex[marks[i]] ^ vertex[marks[j]], 0,
                    vertex[marks[k]] ^ vertex[marks[l]], 0] = (sector, marks[k])
        for u, v in product(range(size), repeat=2):
            hubs = [u if arm in (i, j) else v for arm in range(4)]
            boundary = tuple(vertex[mark] ^ vertex[hub] for mark, hub in zip(marks, hubs))
            star_sectors[boundary].append((sector, u, v))

    for colours in product(range(4), repeat=len(edges)):
        parity, occupied = [0] * 4, [0] * 4
        for edge, ((x, y), colour) in enumerate(zip(edges, colours)):
            parity[colour] ^= vertex[x] ^ vertex[y]
            occupied[colour] |= 1 << edge
        boundary = tuple(parity)
        for sector, u, v in star_sectors.get(boundary, ()):
            stars[sector][u, v] += 1
            if pieces[occupied[1] | occupied[2]][u] & vertex[v]:
                qualified[sector][u, v] += 1
        if boundary in raw_sectors:
            sector, second_root = raw_sectors[boundary]
            first = pieces[occupied[0] | occupied[1]][marks[0]]
            second = pieces[occupied[2] | occupied[3]][second_root]
            raw[sector][first, second] += 1
            if pieces[occupied[0] | occupied[2]][marks[0]] & vertex[second_root]:
                hits[sector] += 1

    assert hits[0] == hits[1] > 0
    assert qualified[0] == qualified[1]
    strict = 0
    for sector in range(2):
        for u, v in product(range(size), repeat=2):
            visits = sum(n for (a, b), n in raw[sector].items() if a & vertex[u] and b & vertex[v])
            assert visits == stars[sector][u, v]
            assert qualified[sector][u, v] <= visits
            strict += 0 < qualified[sector][u, v] < visits

    for weight in profiles(size):
        score = sum(b * qualified[0][uv] for uv, b in weight.items())
        moment = 0
        for sector in raw:
            for (first, second), n in sector.items():
                visits = sum(b for (u, v), b in weight.items()
                             if first & vertex[u] and second & vertex[v])
                moment += n * visits**2
        assert score**2 <= hits[0] * moment
    return dict(allocations=4**len(edges), middle_switches=size**2,
                raw_visit_identities=2 * size**2, strictly_partial_sectors=strict,
                weighted_inequalities=len(profiles(size)))


def spin_check(size, bonds):
    bits = [1 << i for i in range(size)]
    weights = []
    for state in range(1 << size):
        signs = [1 - 2 * ((state & bit) != 0) for bit in bits]
        weights.append(prod(q + p * signs[x] * signs[y] for x, y, p, q in bonds))
    moments = transform(weights)
    pair = [[moments[x ^ y] for y in bits] for x in bits]

    def deficit(a, b, c, d):
        return (pair[a][b] * pair[c][d] + pair[a][c] * pair[b][d] + pair[a][d] * pair[b][c]
                - moments[0] * moments[bits[a] ^ bits[b] ^ bits[c] ^ bits[d]])

    def two_legs(a, b, u, w):
        return pair[a][u] * pair[b][w] + pair[a][w] * pair[b][u]

    counts = Counter()
    for a, b, c, d in product(range(size), repeat=4):
        distinct = len({a, b, c, d}) == 4
        for weight in profiles(size):
            first = sum(h * pair[a][u] * pair[d][v] * deficit(b, u, c, v)
                        for (u, v), h in weight.items())
            second = 0
            for (u, v), h in weight.items():
                for (w, z), k in weight.items():
                    legs = (two_legs(a, b, u, w) * two_legs(c, d, v, z)
                            + two_legs(a, c, u, w) * two_legs(b, d, v, z))
                    second += h * k * pair[u][w] * pair[v][z] * legs
            assert 0 < first**2 <= 2 * deficit(a, b, c, d) * second
            counts[distinct] += 1

    signed = {(u, v): (u + 3 * v) % 7 - 3 for u, v in product(range(size), repeat=2)}
    energy_cases = 0
    for weight in [*profiles(size), signed]:
        energy = sum(h * k * pair[u][w] * pair[v][z]
                     for (u, v), h in weight.items() for (w, z), k in weight.items())
        for mask in range(1, 1 << size):
            diagonal = [x for x in range(size) if mask & bits[x]]
            overlap = sum(h * pair[u][x] * pair[v][x]
                          for (u, v), h in weight.items() for x in diagonal)
            diagonal_energy = sum(pair[x][y]**2 for x in diagonal for y in diagonal)
            assert overlap**2 <= energy * diagonal_energy
            energy_cases += 1
    return dict(spin_configurations=1 << size, distinct_mark_inequalities=counts[True],
                repeated_mark_inequalities=counts[False], integrated_inequalities=sum(counts.values()),
                diagonal_energy_comparisons=energy_cases)


def run():
    rectangle = [(0, 1), (2, 3), (0, 2), (0, 2), (1, 3), (1, 3)]
    wheel = [(i, 4) for i in range(4)] + [(i, (i + 1) % 4) for i in range(4)]
    complete = [(i, j) for i in range(4) for j in range(i)] + [(0, 2), (0, 2)]
    fixed = [labelled(4, rectangle, (0, 1, 2, 3)), labelled(5, wheel, (2, 0, 1, 3)),
             labelled(4, complete, (3, 1, 2, 0))]
    assert all(row['strictly_partial_sectors'] for row in fixed)
    ring = [(i, (i + 1) % 5, 1 + i % 2, 4) for i in range(5)]
    dense = [(i, j, 1 + (i + j) % 3, 5) for i in range(6) for j in range(i) if (i + 2 * j) % 4]
    result = dict(status='passed', arithmetic='exact integer', fixed_totals=fixed,
                  spin_sums=[spin_check(5, ring), spin_check(6, dense)])
    return result
