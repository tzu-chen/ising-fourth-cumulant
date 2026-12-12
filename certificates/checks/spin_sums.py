"""End-to-end checks by summing spins. Edge input (i,j,p,q) means tanh K=p/q.

Compute the fourth cumulant from four linear statistics, without a
current expansion. Use integers for the unnormalized spin weights.
"""

from fractions import Fraction as Q
from itertools import product
from math import prod

SPLITS = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))


def law(n, edges):
    rows = [(s, prod(q + p*s[x]*s[y] for x, y, p, q in edges))
            for s in product((-1, 1), repeat=n)]
    Z = sum(w for _, w in rows)

    def mean(fn):
        return Q(sum(w*fn(s) for s, w in rows), Z)

    g = [[mean(lambda s: s[i]*s[j]) for j in range(n)] for i in range(n)]
    return g, mean


def path():
    # Each probe charges two sites. Two different choices on each end
    # give four distinct, nonnegative coefficient vectors.
    n = 9
    sites = range(n)
    G, mean = law(n, [(i, i+1, 1, 4) for i in range(n-1)])
    assert all(G[i][j] == Q(1, 4)**abs(i-j) for i in sites for j in sites)
    F = [{0: 32, 1: 1}, {0: 16, 1: 1}, {8: 32, 7: 1}, {8: 16, 7: 1}]

    def value(f, s):
        return sum(w*s[x] for x, w in f.items())

    def pair(i, j):
        return mean(lambda s: value(F[i], s)*value(F[j], s))

    u4 = mean(lambda s: prod(value(f, s) for f in F))
    u4 -= sum(pair(i, j)*pair(k, l) for i, j, k, l in SPLITS)
    # Independently, for four ordered sites on a chain the two outer
    # intervals give the fourth moment, including coincident sites.
    via_sites = Q(0)
    for marks in product(*F):
        a, b, c, d = sorted(marks)
        weight = prod(f[x] for f, x in zip(F, marks))
        via_sites -= 2*weight*G[a][c]*G[b][d]
    assert via_sites == u4 < 0
    rows = [[sum(w*G[x][z] for x, w in f.items()) for z in sites] for f in F]
    star = sum(prod(row[z] for row in rows) for z in sites)

    def h(i, j, z, w):
        return rows[i][z]*rows[j][w] + rows[i][w]*rows[j][z]

    diagram = sum(G[z][w]**2 * sum(h(i, j, z, w)*h(k, l, z, w) for i, j, k, l in SPLITS)
                  for z in sites for w in sites)
    required = star**2 / ((-u4/2)*diagram)
    # Upper bound K=(1+1/sqrt(3))/3. Replacing K by 1/4 must fail.
    assert 3*required <= 1 or 3*(3*required - 1)**2 <= 1
    assert required > Q(1, 4)
    return {"sites": n, "tanh": "1/4", "states": 2**n, "fourth_cumulant": str(u4),
            "star": str(star), "diagram": str(diagram), "required_K": str(required),
            "coefficient_1_over_4_rejected": required > Q(1, 4)}


def ring():
    n = 8
    G, mean = law(n, [(i, (i+1) % n, 1, 3) for i in range(n)])
    chi = sum(G[0])
    bubble = sum(x*x for x in G[0])
    second = mean(lambda s: sum(s)**2)
    fourth = mean(lambda s: sum(s)**4)
    assert second == n*chi
    D = (3*second**2 - fourth)/n
    # Sum a cumulant with the first site pinned, for comparison.
    assert D == 3*chi*second - mean(lambda s: s[0]*sum(s)**3)
    ratio = D*bubble/chi**4
    # The integrated bound has coefficient (3-sqrt(3))/4.
    assert 4*ratio >= 3 or (3 - 4*ratio)**2 <= 3
    return {"sites": n, "tanh": "1/3", "states": 2**n, "susceptibility": str(chi),
            "bubble": str(bubble), "integrated_negative_fourth": str(D),
            "D_times_B_over_chi4": str(ratio)}


def run():
    return {"path": path(), "ring": ring(), "status": "passed"}
