"""Exhaust the four-permutation family on four symbols, up to explicit relabellings."""
from collections import Counter
from itertools import combinations_with_replacement, permutations
from math import factorial, prod
import json

import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form as hnf

from Decide4 import analyze
from Magnus import reseaux
from verify import verify


PERMS = list(permutations(range(4)))


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def classes():
    """Yield the smallest multiset representative and its ordered multiplicity."""
    index = {p: i for i, p in enumerate(PERMS)}
    mul = [[index[tuple(a[b[t]] for t in range(4))] for b in PERMS] for a in PERMS]
    inv = [row.index(0) for row in mul]
    labels = range(24)
    pending = set(combinations_with_replacement(labels, 4))
    for rep in sorted(pending):
        if rep not in pending:
            continue
        # Left and right compositions permute positive and negative column labels.
        # Simultaneous inversion exchanges the two halves, negating their difference.
        orbit = {tuple(sorted(mul[l][mul[i][r]] for i in perm))
                 for perm in (rep, tuple(inv[i] for i in rep))
                 for l in labels for r in labels}
        check(orbit <= pending, "Overlapping symmetry orbits.")
        pending.difference_update(orbit)
        orderings = factorial(4) // prod(factorial(n) for n in Counter(rep).values())
        yield rep, len(orbit) * orderings
    check(not pending, "Some quadruples were omitted.")


def support(rep):
    return [[x] * 4 for x in range(4)] + [[PERMS[j][x] for j in rep] for x in range(4)]


def components(E):
    remaining = set(range(4))
    count = 0
    while remaining:
        roots = {min(remaining)}
        while True:
            added = {x for row in E if roots.intersection(row) for x in row}
            if roots == added:
                break
            roots = added
        remaining.difference_update(roots)
        count += 1
    return count


def run():
    totals = Counter()
    histogram = Counter()
    blocked = []
    natural = sp.Matrix([1] * 4 + [-1] * 4)
    for rep, weight in classes():
        E = support(rep)
        full, pointed = analyze(E), analyze(E, 0)
        data = {"questions": E, "targets": [1] + [0] * 7}
        claim = verify(data, full.certificate(data["targets"]))
        k = components(E)
        check(claim["K_rank"] == k, f"Component count mismatch for {rep}.")
        K, O = hnf(full.K), hnf(full.O)
        check(K == hnf(pointed.K) and O == hnf(pointed.O),
              f"Pointing changed a lattice for {rep}.")
        for order, family in enumerate(reseaux(E, 3), 1):
            actual = hnf(sp.Matrix(family).T) if family else sp.zeros(8, 0)
            check(actual == (K if order == 1 else O), f"Order {order} mismatch for {rep}.")
        check(hnf(K.row_join(natural)) == K, f"Missing margin vector for {rep}.")
        check(hnf(O.row_join(2 * natural)) == O, f"Missing doubled vector for {rep}.")
        idx = claim["K_over_O_size"]
        histogram[idx] += weight
        totals["classes"] += 1
        totals["ordered_tables"] += weight
        if k == 1 and len(set(rep)) == 4:
            totals["connected_distinct_classes"] += 1
        if hnf(O.row_join(natural)) != O:
            blocked.append({"permutations": [list(PERMS[i]) for i in rep],
                            "ordered_tables": weight, "K_over_O_size": idx})
    check(totals["ordered_tables"] == 24 ** 4, "Incorrect coverage.")
    return {**totals, "ordered_tables_by_index": dict(sorted(histogram.items())),
            "classes_blocking_the_natural_vector": blocked}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
