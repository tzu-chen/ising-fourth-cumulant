"""Count allocations on labelled multigraphs by matching two lists of edge copies.

Use one bit per vertex per colour for the boundary. Two colourings on
disjoint lists of edge copies combine by XOR. The lists meet only in the
boundary lookup. This check does not use the cycle-space enumeration.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from random import Random

PAIRINGS = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))


def assignments(n, edges, lo, hi):
    for choice in product(range(4), repeat=hi-lo):
        boundary = 0
        masks = [0, 0, 0, 0]
        for i, c in enumerate(choice, start=lo):
            x, y = edges[i]
            boundary ^= ((1 << x) | (1 << y)) << (c * n)
            masks[c] |= 1 << i
        yield boundary, masks


def reachable(edges, mask, root):
    seen = {root}
    todo = [root]
    while todo:
        p = todo.pop()
        for e, (x, y) in enumerate(edges):
            if (mask >> e) & 1 and p in (x, y):
                other = y if p == x else x
                if other not in seen:
                    seen.add(other)
                    todo.append(other)
    return seen


def counts(n, edges, marks, direct):
    m = len(edges)
    left = defaultdict(list)
    for boundary, masks in assignments(n, edges, 0, m//2):
        left[boundary].append(masks)
    right = list(assignments(n, edges, m//2, m))

    def count(target):
        return sum(len(left.get(target ^ b, ())) for b, _ in right)

    bits = [1 << a for a in marks]
    L = count(sum(bits))
    R, meetings = [], []
    visits = {z: 0 for z in range(n) if z not in marks}
    for i, j, k, l in PAIRINGS:
        target = bits[i] ^ bits[j] ^ ((bits[k] ^ bits[l]) << n)
        R.append(count(target))
        if direct:
            T = 0
            for boundary, second in right:
                for first in left.get(target ^ boundary, ()):
                    c0, c1, c2, c3 = (x | y for x, y in zip(first, second))
                    T += set(marks) <= reachable(edges, c0 | c1, marks[i])
                    if j == 1:
                        both = (reachable(edges, c0 | c2, marks[i]) &
                                reachable(edges, c1 | c3, marks[k]))
                        for z in visits:
                            visits[z] += z in both
            meetings.append(T)
    if direct:
        assert len(set(meetings)) == 1
        for z, v in visits.items():
            target = sum((bits[c] ^ (1 << z)) << (n*c) for c in range(4))
            assert count(target) == v <= min(R)
    assert (sum(R) - L) % 2 == 0
    T = (sum(R) - L) // 2
    assert 0 <= T <= min(R) and (not direct or T == meetings[0])
    slack = sum(r*r for r in R) - L*L
    x, y, z = (r-T for r in R)
    assert slack == 2 * (T*T - x*y - y*z - z*x) >= 0
    assert all(R[i]*R[j] <= T*(R[i]+R[j]) for i in range(3) for j in range(i))
    if not T:
        assert sorted(R)[1] == 0
    return L, R, T, slack


def sample(rng, n, m):
    while True:
        edges = [tuple(rng.sample(range(n), 2)) for _ in range(m)]
        degree = [0]*n
        for x, y in edges:
            degree[x] += 1
            degree[y] += 1
        marks = [x for x in range(n) if degree[x] % 2]
        if len(marks) == 4:
            rng.shuffle(marks)
            return edges, marks


def run():
    seed = 20261128
    rng = Random(seed)
    repeated = equal = 0
    largest = Fraction(0)
    # The two ranges differ in whether T is also counted by connectivity.
    for trials, sizes, lengths, direct in (
        (400, [4, 5, 6], [4, 5, 6, 7, 8], True),
        (120, [4, 5, 6, 7], [9, 10, 11], False),
    ):
        for _ in range(trials):
            n, m = rng.choice(sizes), rng.choice(lengths)
            edges, marks = sample(rng, n, m)
            _, R, T, slack = counts(n, edges, marks, direct)
            repeated += len(set(tuple(sorted(e)) for e in edges)) < m
            equal += slack == 0
            if T:
                largest = max(largest, Fraction(min(R), T))
    # A separate structured case, outside the seeded sample.
    ladder = [(0, 4), (4, 2), (1, 5), (5, 3)] + [(0, 1), (2, 3), (4, 5)] * 2
    L, R, T, slack = counts(6, ladder, (0, 1, 2, 3), True)
    return {"status": "passed", "seed": seed, "sample": {
            "connectivity": 400, "counts_only": 120,
            "repeated_edges": repeated, "equality_cases": equal,
            "max_minR_over_positive_T": str(largest)},
            "extra_ladder": {"L": L, "R": R, "T": T, "slack": slack}}
