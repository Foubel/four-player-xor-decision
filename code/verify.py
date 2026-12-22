"""Verify four-reader degree-two lattice certificates with Python's standard library.

The verifier uses the instance, integer arithmetic, and the degree-two criterion.
It never imports the solver, Magnus jets or any linear algebra package.
"""
from __future__ import annotations

import argparse
from itertools import combinations
import json
from math import gcd
from pathlib import Path
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def _unique_object(pairs):
    obj = {}
    for key, value in pairs:
        require(key not in obj, f"Duplicate JSON key: {key}")
        obj[key] = value
    return obj


def load_json(path):
    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=_unique_object)


def _ints(vector, length, name):
    require(isinstance(vector, (list, tuple)) and len(vector) == length
            and all(type(value) is int for value in vector),
            f"{name} must contain exactly {length} integers.")


def _matrix(rows, height, width, name):
    require(isinstance(rows, list) and len(rows) == height,
            f"Wrong row count for {name}.")
    for row in rows:
        _ints(row, width, name)


def read_instance(data):
    require(isinstance(data, dict) and {"questions", "targets"} <= set(data)
            <= {"questions", "targets", "mod"}, "Use questions, targets and optional mod.")
    E = data["questions"]
    require(isinstance(E, (list, tuple)) and E, "Nonempty questions required.")
    for row in E:
        require(isinstance(row, (list, tuple)) and len(row) == 4,
                "Every clause must have exactly four questions.")
        require(all(type(x) in (str, int) for x in row),
                "A question must be a string or integer.")
    _ints(data["targets"], len(E), "targets")
    mod = data.get("mod", 2)
    require(type(mod) is int and mod >= 2, "mod must be an integer at least two.")
    return E, data["targets"], mod


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def _rank(rows):
    """Fraction-free elimination, used only for the rational rank of margins."""
    pivots = {}
    for original in rows:
        row = original[:]
        while any(row):
            i = next(i for i, a in enumerate(row) if a)
            if i not in pivots:
                pivots[i] = row
                break
            ref = pivots[i]
            row = [ref[i] * a - row[i] * b for a, b in zip(row, ref, strict=True)]
            content = gcd(*row)
            if content > 1:
                row = [a // content for a in row]
    return len(pivots)


def _ordered_count(row, x, y, u):
    """Evaluate the x-before-y count of the ordered block with exponents u."""
    earlier = result = 0
    for letter, exponent in zip(row, u, strict=True):
        if letter == x:
            earlier += exponent
        elif letter == y:
            result += exponent * earlier
    return result


def _linear_combination(columns, coeffs, length):
    result = [0] * length
    for coeff, col in zip(coeffs, columns, strict=True):
        for i in range(length):
            result[i] += coeff * col[i]
    return result


def verify(data, proof):
    E, target, r = read_instance(data)
    expected_keys = {"format", "base", "K_columns", "K_left_inverse", "H_columns",
                     "correction_columns", "denominator", "weights", "scalar_lift", "claim"}
    require(isinstance(proof, dict) and set(proof) == expected_keys,
            "Incomplete or unknown certificate fields.")
    require(proof["format"] == "four-reader-lattices-v1", "Unknown certificate format.")
    n, base = len(E), proof["base"]
    require(base is None or (type(base) is int and 0 <= base < n), "Invalid base.")
    rows = list(zip(*E, strict=True))
    active = [list(dict.fromkeys(row)) for row in rows]
    margins = [[int(a == x) for a in row]
               for row, alphabet in zip(rows, active, strict=True) for x in alphabet]
    k = n - _rank(margins)
    K, left = proof["K_columns"], proof["K_left_inverse"]
    _matrix(K, k, n, "K_columns")
    _matrix(left, k, n, "K_left_inverse")
    # K spans the rational kernel and has an integral left inverse, hence is saturated.
    for j, u in enumerate(K):
        require(all(dot(m, u) == 0 for m in margins), "A K-column has nonzero margins.")
        require(all(dot(lhs, u) == int(i == j) for i, lhs in enumerate(left)),
                "Invalid left inverse for K.")

    H, Z = proof["H_columns"], proof["correction_columns"]
    pairs = list(combinations([i for i in range(n) if i != base], 2)) if k else []
    _matrix(H, k, k, "H_columns")
    _matrix(Z, k, len(pairs), "correction_columns")
    free = [j for j in range(k) if H[j][j] == 2]
    pivots = set(range(k)) - set(free)
    for j, h in enumerate(H):
        if j in free:
            require(all(val == 2 * int(i == j) for i, val in enumerate(h)),
                    "A doubled coordinate must be exactly twice its unit vector.")
        else:
            require(all(val == int(i == j) if i <= j or i in pivots else val in (0, 1)
                        for i, val in enumerate(h)), "Invalid triangular H basis.")

    # Compute D by a prefix count. Commutators are evaluated independently.
    Drows, Crows = [], []
    if k:
        for row, alphabet in zip(rows, active, strict=True):
            letters = [x for x in alphabet if base is None or x != row[base]]
            for x, y in combinations(letters, 2):
                Drows.append([_ordered_count(row, x, y, u) for u in K])
                Crows.append([int(row[a] == x and row[b] == y)
                              - int(row[a] == y and row[b] == x) for a, b in pairs])
    for h, z in zip(H, Z, strict=True):
        require(all(dot(area, h) == dot(bracket, z)
                    for area, bracket in zip(Drows, Crows, strict=True)),
                "A correction fails to cancel the ordered counts.")

    # Each nonpivot row has an independent parity restriction. The dual certifies it.
    m, weights = proof["denominator"], proof["weights"]
    require(type(m) is int and m >= 2 and m % 2 == 0,
            "The certificate denominator must be positive and even.")
    _matrix(weights, len(free), len(Drows), "weights")
    for i, alpha in zip(free, weights, strict=True):
        require(all(0 <= a < m for a in alpha), "Use canonical weight residues.")
        require(all(value % m == 0
                    for value in _linear_combination(Crows, alpha, len(pairs))),
                "A dual weight fails on a commutator.")
        lhs = _linear_combination(Drows, alpha, k)
        for j in range(k):
            ell = int(i == j) - (H[j][i] if j in pivots else 0)
            require((lhs[j] - (m // 2) * ell) % m == 0,
                    "A dual weight fails on a K-column.")

    O = [_linear_combination(K, h, n) for h in H]
    residues = [dot(target, u) % r for u in O]
    answer = {
        "K_rank": k,
        "K_over_O_size": 2 ** len(free),
        "scalar_phase_factorization": all(dot(target, u) % r == 0 for u in K),
        "perfect": not any(residues),
        "O_basis": O,
    }
    if any(residues):
        answer["obstruction"] = O[next(i for i, x in enumerate(residues) if x)]
    lift = proof["scalar_lift"]
    if answer["scalar_phase_factorization"]:
        require(isinstance(lift, dict) and set(lift) == {"modulus", "letter_exponents"},
                "A scalar phase witness is required.")
        q, values = lift["modulus"], lift["letter_exponents"]
        require(type(q) is int and q >= r and q % r == 0,
                "The local phase modulus must extend the target modulus.")
        _ints(values, len(margins), "letter_exponents")
        require(all(0 <= a < q for a in values), "Use canonical local phase exponents.")
        actual = _linear_combination(margins, values, n)
        require(all((actual[i] - (q // r) * target[i]) % q == 0 for i in range(n)),
                "The proposed local phases do not reproduce the targets.")
    else:
        require(lift is None, "A scalar witness contradicts the margin obstruction.")
    # Compare JSON encodings to rule out booleans in place of integers.
    require(json.dumps(answer, sort_keys=True) == json.dumps(proof["claim"], sort_keys=True),
            "The decision or basis in the certificate is inconsistent.")
    return answer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    answer = verify(load_json(args.instance), load_json(args.certificate))
    print(json.dumps({"verified": True, **answer}, indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, ArithmeticError) as error:
        print(f"verify: {error}", file=sys.stderr)
        sys.exit(2)
