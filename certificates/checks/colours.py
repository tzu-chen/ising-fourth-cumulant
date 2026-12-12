"""Exact sign, labelled-current and spin-sum checks for the one-bubble bound."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import prod

from .common import PAIRINGS, binary_splits, components


def walsh_transform(histogram):
    """Sum each binary character against the histogram in place."""
    width = 1
    while width < len(histogram):
        for start in range(0, len(histogram), 2 * width):
            for k in range(start, start + width):
                left, right = histogram[k], histogram[k + width]
                histogram[k], histogram[k + width] = left + right, left - right
        width *= 2


def binary_sign(bit):
    return 1 if bit % 2 == 0 else -1


def local_signs():
    histograms = defaultdict(Counter)
    for signs in product((-1, 1), repeat=8):
        left, right = signs[:4], signs[4:]
        phi = []
        for t, i in product(range(4), repeat=2):
            twice = binary_sign(i == 3) * sum(
                binary_sign((p & i).bit_count()) * left[p] * right[p ^ t] for p in range(4))
            assert twice % 2 == 0
            phi.append(twice // 2)
        support = tuple(j for j, v in enumerate(phi) if v)
        assert len(support) in (4, 16)
        magnitude = 2 if len(support) == 4 else 1
        assert all(abs(phi[j]) == magnitude for j in support)
        negatives = sum(1 << k for k, j in enumerate(support) if phi[j] < 0)
        histograms[support][negatives] += 1
    sizes = []
    for support, table in histograms.items():
        moments = [table.get(n, 0) for n in range(1 << len(support))]
        inputs = sum(moments)
        walsh_transform(moments)
        assert min(moments) >= 0
        # For each support stratum, a monomial meeting its complement vanishes.
        # Within the support, extra even powers multiply the character by a
        # positive constant. These are all possible monomial signs.
        sizes.append({"support_size": len(support), "inputs": inputs, "characters": len(moments),
                      "positive": sum(v > 0 for v in moments)})
    assert sum(s["inputs"] for s in sizes) == 256
    assert sum(s["support_size"] == 4 for s in sizes) == 8
    return sorted(sizes, key=lambda s: s["support_size"])


def labelled_graphs(size):
    """Every simple labelled graph of this size with precisely the four given odd sites."""
    complete = list(combinations(range(size), 2))
    checked = equal = 0
    marks = tuple(range(4))
    for edge_mask in binary_splits(size, complete, marks):
        edges = [edge for i, edge in enumerate(complete) if (edge_mask >> i) & 1]
        full = (1 << len(edges)) - 1
        vertices, _ = components(size, edges, full)
        if vertices[0] != (1 << size) - 1:
            continue
        counts = []
        for boundary in (marks, (0, 1), (0, 2), (0, 3)):
            raw = hit = 0
            for subset in binary_splits(size, edges, boundary):
                first, a = components(size, edges, subset)
                _, b = components(size, edges, full ^ subset)
                raw += a * b
                if len(boundary) == 4 and all(first[m] == first[0] for m in marks):
                    hit += a * b
            counts.append((raw, hit))
        all_four, meeting = counts[0]
        pair_counts = [pair[0] for pair in counts[1:]]
        assert 2 * meeting == sum(pair_counts) - all_four
        assert min(pair_counts) >= meeting
        gap = sum(r * r for r in pair_counts) - all_four ** 2
        assert gap >= 0
        deficient = [r - meeting for r in pair_counts]
        assert gap == 2 * (meeting ** 2 - sum(a * b for a, b in combinations(deficient, 2)))
        checked += 1
        equal += gap == 0
    return {"vertices": size, "connected_graphs": checked, "equality": equal}


def spin_test(size, edges):
    spins = list(product((-1, 1), repeat=size))
    weights = [prod(r if spin[a] == spin[b] else 1 for a, b, r in edges) for spin in spins]
    partition = sum(weights)

    @cache
    def moment(mask):
        sites = [a for a in range(size) if (mask >> a) & 1]
        return Fraction(sum(w * prod(s[a] for a in sites) for w, s in zip(weights, spins)), partition)

    pair = [[moment((1 << a) ^ (1 << b)) for b in range(size)] for a in range(size)]
    sites = range(size)
    bweights = [1 + (i % 3) for i in sites]
    # This comparison checks the finite spin inequality at its stated K by exact rational arithmetic.
    def test_ratio(top, bottom):
        if not bottom:
            assert top == 0
            return Fraction(0)
        ratio = top / bottom
        assert 3 * ratio <= 1 or 3 * (3 * ratio - 1) ** 2 <= 1
        return ratio

    tested = 0
    largest = Fraction(0)
    for marks in combinations_with_replacement(sites, 4):
        mask = 0
        for a in marks:
            mask ^= 1 << a
        rows = [pair[a] for a in marks]
        deficit = sum(pair[marks[i]][marks[j]] * pair[marks[k]][marks[l]]
                      for i, j, k, l in PAIRINGS) - moment(mask)
        top = sum(bweights[z] * prod(row[z] for row in rows) for z in sites) ** 2
        diagram = Fraction(0)
        for z, w in product(sites, repeat=2):
            terms = sum((rows[i][z] * rows[j][w] + rows[i][w] * rows[j][z]) *
                        (rows[k][z] * rows[l][w] + rows[k][w] * rows[l][z])
                        for i, j, k, l in PAIRINGS)
            diagram += bweights[z] * bweights[w] * pair[z][w] ** 2 * terms
        largest = max(largest, test_ratio(top, deficit * diagram / 2))
        tested += 1
    return {"quadruples_with_repetitions": tested, "largest_required_K": str(largest)}


def run():
    cycle = [(i, (i + 1) % 5, 3) for i in range(5)]
    dense = [(i, j, 2 + (i + j) % 3) for i, j in combinations(range(6), 2) if (i + j) % 4]
    totals = [labelled_graphs(size) for size in (4, 5, 6)]
    assert sum(row["connected_graphs"] for row in totals) == 923
    return {"status": "passed", "kind": "identity", "local_support_strata": local_signs(),
            "fixed_total_graphs": totals,
            "spin_tests": {"cycle": spin_test(5, cycle), "inhomogeneous": spin_test(6, dense)}}
