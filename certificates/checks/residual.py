"""Exact finite checks for the residual variance comparison.

Rational exp(K_e) keeps independent spin and current calculations exact.
At most 5**7 joint edge states, streamed. At most five spins, all
induced subgraphs, and linear systems of order at most five. No sampler.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement, product

from .common import component_partition, current_configurations
from .common import submasks
from .common import inverse_and_det, matrix, multiply
from .common import spin_sum


def bit(i):
    return 1 << i


def block(partition, i):
    return next(k for k in partition if k & bit(i))


def transpose(a):
    return list(map(list, zip(*a)))


def subtract(a, b):
    return [[x - y for x, y in zip(u, v)] for u, v in zip(a, b)]


def matvec(a, v):
    return [sum(x * y for x, y in zip(row, v)) for row in a]


def positive_semidefinite(m):
    """Exact symmetric elimination including singular rows."""
    if m != transpose(m):
        return False
    while m:
        pivot = m[0][0]
        if pivot < 0 or (not pivot and any(m[0])):
            return False
        if pivot:
            m = [[m[i][j] - m[i][0] * m[0][j] / pivot
                  for j in range(1, len(m))] for i in range(1, len(m))]
        else:
            m = [row[1:] for row in m[1:]]
    return True


def projections(g, indicator, variance):
    n = len(g)
    obs = [i for i in range(n) if indicator & bit(i)]
    k = len(obs)
    a = matrix(k, k, lambda i, j: g[obs[i]][obs[j]] + (i == j) * variance)
    inv, det = inverse_and_det(a)
    assert det > 0
    c = matrix(k, n, lambda i, j: g[obs[i]][j])
    coeff = multiply(inv, c)
    w = matrix(n, n, lambda i, j: Q(i == j))
    for i, row in zip(obs, coeff):
        w[i] = [x - y for x, y in zip(w[i], row)]
    p = subtract(g, multiply(transpose(c), coeff))
    assert p == multiply(g, w)
    if not variance:
        assert not any(x for i in obs for x in p[i])
    return p, w, inv, obs


def direct_derivative(m, g, inv, obs):
    """Differentiate each of the three factors in the Schur complement."""
    n, k = len(g), len(obs)
    c = matrix(k, n, lambda i, j: g[obs[i]][j])
    dc = matrix(k, n, lambda i, j: m[obs[i]][j])
    da = matrix(k, k, lambda i, j: m[obs[i]][obs[j]])
    b = multiply(inv, c)
    t = multiply(transpose(dc), b)
    dt = multiply(transpose(b), multiply(da, b))
    return subtract(subtract(m, t), subtract(transpose(t), dt))


def checks(name, n, bonds):
    sites = range(n)
    full = bit(n) - 1
    totals = Counter()

    @cache
    def spin(domain, mask=0):
        return spin_sum(domain, bonds, mask)

    @cache
    def moment(domain, mask):
        return spin(domain, mask) / spin(domain)

    @cache
    def pair(domain, i, j):
        if not domain & bit(i) or not domain & bit(j):
            return Q(0)       # also for repeated deleted labels
        return moment(domain, bit(i) ^ bit(j))

    @cache
    def parts(domain):
        """The weight table uses one pair of currents for all source sets."""
        edges = [e for e in bonds if all(domain & bit(i) for i in e[:2])]
        partition = {}
        tab = defaultdict(Counter)
        for u, v, mask, w in current_configurations(edges):
            if u.bit_count() > 2 or v.bit_count() > 2:
                continue
            if mask not in partition:
                partition[mask] = component_partition(domain, edges, mask)
            tab[u, v][partition[mask]] += w
        den = sum(tab[0, 0].values())
        return {s: {p: Q(w, den) for p, w in counts.items()}
                for s, counts in tab.items()}

    @cache
    def removed(domain, i, j):
        if not domain & bit(i) or not domain & bit(j):
            return {}
        weights = Counter()
        for p, w in parts(domain).get((bit(i) ^ bit(j), 0), {}).items():
            k = block(p, i)
            assert k & bit(j)
            weights[k] += w
        assert sum(weights.values()) == pair(domain, i, j)
        return weights

    def loss(k, i, j):
        return pair(full, i, j) - pair(full ^ k, i, j)

    @cache
    def gram(domain):
        return matrix(n, n, lambda i, j: pair(domain, i, j))

    @cache
    def noisy(domain, observed):
        return projections(gram(domain), observed, Q(3, 2))[:2]

    g = gram(full)

    def exchange_check(joint, observed, deriv):
        """Compare a direct two-component sum with a single conditional sum.

        The exchange is algebraic for independent choices of (i) the
        penalty and (ii) the weight per clock site. They are chosen
        separately here, so all the equalities have rational inputs.
        """
        f = [Q((2 * i + 1) % 7, 7) for i in sites]
        retention = Q(3, 5)
        p, w, inv, obs = projections(g, observed, Q(3, 2))
        dp = direct_derivative(deriv, g, inv, obs)
        wf = matvec(w, f)
        d = sum(f[i] * x for i, x in enumerate(matvec(dp, f)))

        def marked(i, component):
            return f[i] * retention**((component & observed).bit_count())

        @cache
        def row_difference(k):
            h = full ^ k
            ph, wh = noisy(h, observed)
            left = subtract(p, ph)
            right = multiply(transpose(wh), multiply(subtract(g, gram(h)), w))
            assert left == right
            totals["deleted_resolvents"] += 1
            whf = matvec(wh, f)
            mismatch = matvec(gram(h), [x - y for x, y in zip(wf, whf)])
            after = matvec(ph, f)
            assert matvec(gram(h), whf) == after
            for j in sites:
                after[j] -= sum(t * marked(z, other) for z in sites
                                for other, t in removed(h, j, z).items())
            return mismatch, after

        weighted = mixed = switched = depletion = clock_error = Q(0)
        oriented = Counter()
        for i, j, a, z, k, other, prob in joint:
            first, second = marked(a, k), marked(z, other)
            weighted += prob * first * second
            oriented[i] += prob * (first * wf[z] - second * wf[a])
            mixed += prob * (wf[a] + first) * (wf[z] - second)
        for i, j in orientations:
            for a in sites:
                for k, prob in removed(full, i, a).items():
                    dl, dt = row_difference(k)
                    factor = prob * (wf[a] + marked(a, k))
                    depletion += factor * dl[j]
                    clock_error += factor * dt[j]
                    switched += prob * marked(a, k) * sum(
                        t * marked(z, other) for z in sites
                        for other, t in removed(full ^ k, j, z).items())
        assert weighted == switched
        assert sum(oriented.values()) == 0
        assert d - weighted == mixed == depletion + clock_error
        totals["two_arm_exchanges"] += 1
        totals["single_orientation_rejected"] += any(oriented.values())
        totals["both_remainders_nonzero"] += bool(depletion and clock_error)

    for u, v, _, _ in bonds:
        edge = bit(u) ^ bit(v)
        orientations = ((u, v), (v, u))
        deriv = matrix(n, n, lambda i, j: moment(full, edge ^ bit(i) ^ bit(j))
                       - g[u][v] * g[i][j])
        j2 = matrix(n, n, lambda i, j:
                    g[u][i] * g[v][j] + g[v][i] * g[u][j] - deriv[i][j])
        assert positive_semidefinite(j2)
        totals["signed_fourth_matrices"] += 1
        for extra in submasks(full ^ edge):
            indicator = edge | extra
            for var in (Q(0), Q(3, 2)):
                p, w, inv, obs = projections(g, indicator, var)
                dp = direct_derivative(deriv, g, inv, obs)
                assert dp == multiply(transpose(w), multiply(deriv, w))
                if var:
                    for i in obs:
                        assert all(var * (Q(i == j) - w[i][j]) == p[i][j]
                                   for j in sites)
                    totals["noisy_derivatives"] += 1
                else:
                    negative = [[-x for x in row] for row in dp]
                    assert positive_semidefinite(negative)
                    assert negative == multiply(transpose(w), multiply(j2, w))
                    totals["exact_derivatives"] += 1
                    totals["reversed_sign_rejected"] += not positive_semidefinite(dp)
        joint = []
        for a, z in product(sites, repeat=2):
            mass = Q(0)
            for i, j in orientations:
                direct = Counter()
                key = bit(i) ^ bit(a), bit(j) ^ bit(z)
                for part, prob in parts(full).get(key, {}).items():
                    first, second = block(part, i), block(part, j)
                    if first != second:
                        direct[first, second] += prob
                exposed = Counter()
                for k, w in removed(full, i, a).items():
                    for b, t in removed(full ^ k, j, z).items():
                        exposed[k, b] += w * t
                assert direct == exposed
                joint.extend((i, j, a, z, k, b, t) for (k, b), t in direct.items())
                totals["joint_disconnections"] += 1
                totals["nonempty_disconnections"] += bool(direct)
                mass += sum(direct.values())
            assert mass == deriv[a][z]
            totals["pair_derivatives"] += 1
            for y in sites:
                first = second = Q(0)
                for i, j in orientations:
                    for k, w in removed(full, i, a).items():
                        first += w * pair(full ^ k, j, z) * loss(k, z, y)
                        if k & bit(z):
                            second += w * pair(full ^ k, j, y)
                assert min(first, second) >= 0
                assert first + second == g[a][z] * deriv[z][y]
                totals["repeated_label_balances"] += 1
                totals["positive_surviving_row_loss"] += first > 0
                totals["omitted_indicator_rejected"] += second > 0
                totals["both_terms_positive"] += min(first, second) > 0
        for extra in submasks(full ^ edge):
            exchange_check(joint, edge | extra, deriv)

    for i, l in product(sites, repeat=2):
        vac = removed(full, l, l)
        for a in sites:
            assert sum(w * loss(k, i, a) for k, w in vac.items()) == g[i][l] * g[l][a]
            totals["single_jumps"] += 1
        for a, b in combinations_with_replacement(sites, 2):
            true = sum(w * loss(k, i, a) * loss(k, i, b) for k, w in vac.items())
            law = removed(full, a, b)
            via_pair = sum(w * loss(k, i, l)**2 for k, w in law.items())
            mean = sum(w * loss(k, i, l) for k, w in law.items())
            spin4 = moment(full, bit(a) ^ bit(b) ^ bit(i) ^ bit(l))
            assert 2 * mean == (g[i][a] * g[l][b] + g[i][b] * g[l][a]
                                + g[i][l] * g[a][b] - spin4)
            assert 0 <= true == via_pair <= g[i][l] * mean
            totals["polarized_squared_jumps"] += 1
            totals["strict_squared_jumps"] += true < g[i][l] * mean
            visits = sum(w for k, w in law.items() if k & bit(i) and k & bit(l))
            assert visits + via_pair == g[i][l] * (g[i][a] * g[l][b] + g[i][b] * g[l][a])
            totals["two_visit_chains"] += 1

    # Test every deterministic clocked set on every induced domain.
    # This implies the identity at every time by mixing over these sets.
    for domain in submasks(full):
        live = [i for i in sites if domain & bit(i)]
        for flags in submasks(domain):
            remaining = Counter()
            for p, weight in parts(domain)[0, 0].items():
                survivors = sum(k for k in p if not k & flags)
                remaining[survivors] += weight
            for i, j in combinations_with_replacement(live, 2):
                left = sum(weight * pair(d, i, j) for d, weight in remaining.items())
                right = sum(w for k, w in removed(domain, i, j).items() if not k & flags)
                assert left == right
                totals["deterministic_clock_pairs"] += 1
                totals["clock_zero_mass"] += not left
    assert all(totals[k] for k in ("both_terms_positive", "reversed_sign_rejected",
                                   "single_orientation_rejected", "both_remainders_nonzero",
                                   "omitted_indicator_rejected", "strict_squared_jumps"))
    return {"graph": name, "vertices": n, "edges": len(bonds), **dict(totals)}


def run():
    if not __debug__:
        raise RuntimeError("The exact checks require assertions")
    cases = [
        ("weighted tetrahedron", 4, [(0, 1, 4, 3), (0, 2, 6, 5), (1, 2, 3, 2),
                                     (1, 3, 5, 4), (0, 3, 7, 5), (2, 3, 8, 7)]),
        ("three paths and a chord", 5, [(0, 1, 7, 4), (1, 4, 8, 5), (0, 2, 6, 5),
                                         (2, 4, 3, 2), (0, 3, 5, 4), (3, 4, 7, 5),
                                         (1, 2, 5, 3)]),
        ("disconnected control", 5, [(0, 1, 7, 4), (1, 2, 8, 5), (0, 2, 6, 5),
                                      (3, 4, 3, 2)]),
    ]
    graphs = [checks(*spec) for spec in cases]
    result = {"status": "passed", "arithmetic": "exact rational", "graphs": graphs}
    return result
