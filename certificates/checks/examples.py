"""Direct integer checks of the local transform and four examples.
The path calculation compares exact spin enumeration with a separate
closed form at the two ends of a chain. All arithmetic is rational.
"""

import itertools
from fractions import Fraction

F22 = [(0, 0), (0, 1), (1, 0), (1, 1)]


def q(p):
    return p[0] * p[1]


def dot(a, b):
    return (a[0] * b[0] + a[1] * b[1]) % 2


def add(a, b):
    return ((a[0] + b[0]) % 2, (a[1] + b[1]) % 2)


def part_a():
    """Single-site facts. phi is stored doubled (2*phi) to stay in integers."""
    states = []
    for sig in itertools.product((1, -1), repeat=4):
        for tau in itertools.product((1, -1), repeat=4):
            s = dict(zip(F22, sig))
            t_ = dict(zip(F22, tau))
            phi2 = []
            for t in F22:
                for i in F22:
                    total = sum((-1) ** dot(i, p) * s[p] * t_[add(p, t)] for p in F22)
                    phi2.append((-1) ** q(i) * total)
            states.append(tuple(phi2))
    # orthogonality: sum_i phi_{t,i}(x) phi_{t,i}(y) = sum_p eta_{t,p}(x) eta_{t,p}(y)
    # tested through the equivalent statement that O = ((-1)^{q(i)+i.p}/2) is orthogonal
    O = {(i, p): Fraction((-1) ** (q(i) + dot(i, p)), 2) for i in F22 for p in F22}
    orth = all(
        sum(O[(i, p)] * O[(j, p)] for p in F22) == (1 if i == j else 0)
        for i in F22 for j in F22)
    coeff_equal = sum(O[(F22[0], p)] * O[(F22[1], p)] * O[(F22[2], p)] * O[(F22[3], p)]
                      for p in F22)
    coeff_pairs = []
    for (i, j, k, l) in [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)]:
        coeff_pairs.append(sum(
            O[(F22[i], p)] * O[(F22[j], p)] * O[(F22[k], r)] * O[(F22[l], r)]
            for p in F22 for r in F22 if p != r))
    # all other colour patterns have a colour with an odd number of marks
    values = sorted({v for st in states for v in st})
    max_degree = 6
    monomials = 0
    minimum = None
    positive = 0
    for degree in range(0, max_degree + 1):
        for combo in itertools.combinations_with_replacement(range(16), degree):
            total = 0
            for st in states:
                prod = 1
                for c in combo:
                    prod *= st[c]
                    if prod == 0:
                        break
                total += prod
            monomials += 1
            positive += total > 0
            minimum = total if minimum is None else min(minimum, total)
    return {
        "site_states": len(states),
        "values_of_2phi": values,
        "O_orthogonal": orth,
        "coefficient_all_equal": str(coeff_equal),
        "coefficient_each_pairing": [str(c) for c in coeff_pairs],
        "max_degree": max_degree,
        "monomials": monomials,
        "strictly_positive": positive,
        "minimum_sum_over_256_states": minimum,
        "pass": bool(orth and coeff_equal == Fraction(-1, 4)
                     and all(c == Fraction(1, 4) for c in coeff_pairs)
                     and minimum == 0),
    }


def components(vertices, edges, keep):
    parent = {v: v for v in vertices}

    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for idx in keep:
        a, b = edges[idx]
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb
    return {v: find(v) for v in vertices}


def odd_set(vertices, edges, idxs):
    deg = {v: 0 for v in vertices}
    for idx in idxs:
        a, b = edges[idx]
        deg[a] += 1
        deg[b] += 1
    return frozenset(v for v in vertices if deg[v] % 2)


PAIRINGS = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
PAIR_NAMES = ["12|34", "13|24", "14|23"]


def analyse(name, vertices, edges, marks):
    m = len(edges)
    others = [v for v in vertices if v not in marks]
    L = 0
    R = [0, 0, 0]
    T = [0, 0, 0]
    visit = [{z: 0 for z in others} for _ in PAIRINGS]
    joint = [{(z, w): 0 for z in others for w in others} for _ in PAIRINGS]
    S = {z: 0 for z in others}
    empty = frozenset()
    allmarks = frozenset(marks)
    for colouring in itertools.product(range(4), repeat=m):
        classes = [[i for i in range(m) if colouring[i] == c] for c in range(4)]
        bd = [odd_set(vertices, edges, cls) for cls in classes]
        if bd[0] == allmarks and bd[1] == bd[2] == bd[3] == empty:
            L += 1
        for z in others:
            if all(bd[c] == frozenset({marks[c], z}) for c in range(4)):
                S[z] += 1
        if bd[2] != empty or bd[3] != empty:
            continue
        for n, (first, second) in enumerate(PAIRINGS):
            if bd[0] == frozenset(marks[i] for i in first) and \
               bd[1] == frozenset(marks[i] for i in second):
                R[n] += 1
                comp12 = components(vertices, edges, classes[0] + classes[1])
                if len({comp12[a] for a in marks}) == 1:
                    T[n] += 1
                comp13 = components(vertices, edges, classes[0] + classes[2])
                comp24 = components(vertices, edges, classes[1] + classes[3])
                root1 = comp13[marks[first[0]]]
                root2 = comp24[marks[second[0]]]
                seen = [z for z in others if comp13[z] == root1 and comp24[z] == root2]
                for z in seen:
                    visit[n][z] += 1
                    for w in seen:
                        joint[n][(z, w)] += 1
    miss = [R[n] - T[n] for n in range(3)]
    pair_sum = miss[0] * miss[1] + miss[0] * miss[2] + miss[1] * miss[2]
    checks = {
        "T_independent_of_pairing": len(set(T)) == 1,
        "2T_equals_sumR_minus_L": 2 * T[0] == sum(R) - L,
        "L_equals_T_plus_misses": L == T[0] + sum(miss),
        "L2_le_sum_R2": L * L <= sum(r * r for r in R),
        "pair_sum_le_T2": pair_sum <= T[0] * T[0],
        "S_equals_visit_count_every_pairing": all(
            visit[n][z] == S[z] for n in range(3) for z in others),
    }
    # (quadratic): (sum_z b_z S_z)^2 <= K T sum_pi sum_{z,w} b_z b_w J_pi(z,w), K=(1+1/sqrt3)/3.
    # Exact form: with X = (sum b S)^2 and Q = T * sum_pi quadratic form (integers),
    # X <= K Q  <=>  3X <= Q + Q/sqrt3  <=>  (3X - Q) <= 0 or 3 (3X - Q)^2 <= Q^2.
    quadratic_ok = True
    quadratic_tests = 0
    quadratic_worst = Fraction(0)
    if others:
        for b in itertools.product((-2, -1, 0, 1, 2), repeat=len(others)):
            bz = dict(zip(others, b))
            X = sum(bz[z] * S[z] for z in others) ** 2
            Q = T[0] * sum(bz[z] * bz[w] * joint[n][(z, w)]
                           for n in range(3) for z in others for w in others)
            quadratic_tests += 1
            d = 3 * X - Q
            ok = d <= 0 or 3 * d * d <= Q * Q
            quadratic_ok = quadratic_ok and ok
            if Q > 0:
                quadratic_worst = max(quadratic_worst, Fraction(X, Q))
    checks["quadratic_all_integer_weights"] = quadratic_ok
    return {
        "name": name,
        "edge_copies": m,
        "colourings": 4 ** m,
        "L": L,
        "R": dict(zip(PAIR_NAMES, R)),
        "T": T[0],
        "miss": dict(zip(PAIR_NAMES, miss)),
        "S": S,
        "visits": [dict(v) for v in visit],
        "joint_visits": [{f"{z},{w}": c for (z, w), c in jv.items()} for jv in joint],
        "quadratic_tests": quadratic_tests,
        "quadratic_largest_required_K": str(quadratic_worst),
        "checks": checks,
        "pass": all(checks.values()),
    }


def part_b():
    marks = ["a1", "a2", "a3", "a4"]
    out = []
    out.append(analyse("two edges", marks, [("a1", "a2"), ("a3", "a4")], marks))
    out.append(analyse("star", marks + ["o"],
                       [("a1", "o"), ("a2", "o"), ("a3", "o"), ("a4", "o")], marks))
    out.append(analyse("ladder", marks + ["u", "v"],
                       [("a1", "u"), ("a2", "u"), ("u", "v"), ("u", "v"),
                        ("a3", "v"), ("a4", "v")], marks))
    out.append(analyse("K4", marks,
                       [("a1", "a2"), ("a1", "a3"), ("a1", "a4"),
                        ("a2", "a3"), ("a2", "a4"), ("a3", "a4")], marks))
    return out


def path_required_K_enumerated(n, t):
    """Least K in the spin inequality on the path 0..n, bond transmissivity t (a Fraction),
    f1=f2=delta_0, f3=f4=delta_n, b=1; spins enumerated exactly."""
    sites = n + 1
    weights = {}
    norm = Fraction(0)
    for conf in itertools.product((1, -1), repeat=sites):
        w = Fraction(1)
        for x in range(n):
            w *= 1 + t * conf[x] * conf[x + 1]
        weights[conf] = w
        norm += w

    def mean(idx):
        total = Fraction(0)
        for conf, w in weights.items():
            prod = 1
            for i in idx:
                prod *= conf[i]
            total += w * prod
        return total / norm

    G = [[mean((x, y)) for y in range(sites)] for x in range(sites)]
    marks = (0, 0, n, n)
    four = mean(marks)
    u4 = four - G[0][0] * G[n][n] - 2 * G[0][n] * G[0][n]
    g = [[G[a][z] for z in range(sites)] for a in marks]
    lhs = sum(g[0][z] * g[1][z] * g[2][z] * g[3][z] for z in range(sites)) ** 2

    def H(i, j, z, w):
        return g[i][z] * g[j][w] + g[i][w] * g[j][z]
    diagram = sum(
        G[z][w] ** 2 * (H(0, 1, z, w) * H(2, 3, z, w) + H(0, 2, z, w) * H(1, 3, z, w)
                        + H(0, 3, z, w) * H(1, 2, z, w))
        for z in range(sites) for w in range(sites))
    return lhs / ((-u4 / 2) * diagram), u4


def path_required_K_closed(n, t):
    """(n+1)^2 / sum_{z,w} (2 + 8 t^(2|z-w|) + 2 t^(4|z-w|)), grouped by distance."""
    def term(d):
        return 2 + 8 * t ** (2 * d) + 2 * t ** (4 * d)
    denom = (n + 1) * term(0) + 2 * sum((n + 1 - d) * term(d) for d in range(1, n + 1))
    return Fraction((n + 1) ** 2) / denom


def run():
    local = part_a()
    totals = part_b()
    assert local["pass"] and local["monomials"] == 74613
    assert all(row["pass"] for row in totals)
    paths = []
    for n in (2, 5, 8):
        for t in (Fraction(1, 20), Fraction(1, 5), Fraction(1, 2)):
            required, cumulant = path_required_K_enumerated(n, t)
            assert required == path_required_K_closed(n, t)
            assert cumulant == -2 * t ** (2 * n)
            assert 0 < required < Fraction(1, 2)
            paths.append({"edges": n, "tanh": str(t), "required_K": str(required)})
    return {"status": "passed", "single_site": local, "fixed_totals": totals,
            "endpoint_path": paths}
