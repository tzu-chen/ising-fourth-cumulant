"""Bond derivatives from spin sums and marked-current component deletions.

Two graphs, at most six bonds. The largest current table streams 5**6
joint parity/occupation assignments. The independent spin sum has 32 terms.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import cache, reduce
from itertools import combinations_with_replacement
from math import prod
from operator import xor

from .common import component_partition
from .common import submasks
from .common import occupied_law


def check_graph(sites, edges):
    full = (1 << sites) - 1
    current = occupied_law(edges)
    vacuum = sum(current[0, 0].values())
    fields = [Q(5, 4) if i % 2 else Q(4, 3) for i in range(sites)]

    @cache
    def partition(domain, mask, heated=False):
        total = Q(0)
        for spins in submasks(domain):
            weight = Q(1)
            for a, b, n, d in edges:
                if domain & (1 << a) and domain & (1 << b):
                    weight *= Q(d, n) if ((spins >> a) ^ (spins >> b)) & 1 else Q(n, d)
            if heated:
                weight *= prod(1 / fields[v] if spins & (1 << v) else fields[v]
                               for v in range(sites) if domain & (1 << v))
            total += (-1)**((spins & mask).bit_count()) * weight
        return total / 2**domain.bit_count()

    @cache
    def moment(domain, labels, heated=False):
        if any(not domain & (1 << v) for v in labels):
            return Q(0)
        mask = reduce(xor, (1 << v for v in labels), 0)
        return partition(domain, mask, heated) / partition(domain, 0, heated)

    def cov(first, second, heated=False):
        return moment(full, first + second, heated) - moment(full, first, heated) * moment(full, second, heated)

    def pairings(a, b, c, d):
        return (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c)))

    def twice_deficit(domain, quartet):
        return sum(moment(domain, p) * moment(domain, q) for p, q in pairings(*quartet)) - moment(domain, quartet)

    @cache
    def remaining(i, a):
        weights = Counter()
        for occupied, weight in current[(1 << i) ^ (1 << a), 0].items():
            removed = next(c for c in component_partition(full, edges, occupied) if c & (1 << i))
            weights[full ^ removed] += Q(weight, vacuum)
        assert sum(weights.values()) == moment(full, (i, a))
        return weights

    def phi(domain):
        return partition(domain, 0, True) / partition(domain, 0)

    finite_fields = pair_responses = quartic_responses = positive_forcing = 0
    for i, j, _, _ in edges:
        bond = (i, j)
        for a in range(sites):
            field_response = Q(0)
            for u, v in ((i, j), (j, i)):
                for domain, weight in remaining(u, a).items():
                    field_response += weight * moment(domain, (v,), True) * (phi(domain) / phi(full))**2
            assert field_response == cov(bond, (a,), True)
            finite_fields += 1
            for b in range(sites):
                miss = sum(weight * moment(domain, (v, b)) for u, v in ((i, j), (j, i))
                           for domain, weight in remaining(u, a).items())
                assert miss == cov(bond, (a, b))
                pair_responses += 1
            for b, c, d in combinations_with_replacement(range(sites), 3):
                quartet = (a, b, c, d)
                direct = -cov(quartet, bond)
                for p, q in pairings(*quartet):
                    direct += cov(p, bond) * moment(full, q) + moment(full, p) * cov(q, bond)
                propagated = forcing = Q(0)
                for u, v in ((i, j), (j, i)):
                    for domain, weight in remaining(u, a).items():
                        propagated += weight * twice_deficit(domain, (v, b, c, d))
                        for p, q in pairings(v, b, c, d):
                            forcing += 2 * weight * moment(domain, p) * (moment(full, q) - moment(domain, q))
                assert direct == propagated + forcing and min(propagated, forcing) >= 0
                quartic_responses += 1
                positive_forcing += forcing > 0
    return dict(finite_fields=finite_fields, pair_responses=pair_responses,
                quartic_responses=quartic_responses, positive_forcing=positive_forcing)


def run():
    graphs = [
        [(0, 1, 4, 3), (1, 2, 5, 3), (2, 3, 3, 2), (0, 3, 5, 4), (0, 2, 6, 5)],
        [(0, 1, 3, 2), (1, 2, 5, 4), (2, 0, 4, 3), (2, 3, 6, 5),
         (3, 4, 5, 3), (2, 4, 7, 5)],
    ]
    result = dict(status='passed', arithmetic='exact rational',
                  graphs=[check_graph(4 + i, edges) for i, edges in enumerate(graphs)])
    return result
