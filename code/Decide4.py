"""Small exact four-reader decision procedure.

Use all active letters unless a zero-based column is selected with --base.
The criterion is integral. See README.md for the two kernels and certificates.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from itertools import combinations
import json
from math import lcm
from pathlib import Path
import sys

import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp


def _check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def _table(E, base):
    if not isinstance(E, (list, tuple)) or not E:
        raise ValueError("A nonempty list of four-reader clauses is required.")
    for row in E:
        if not isinstance(row, (list, tuple)) or len(row) != 4:
            raise ValueError("Every clause must have exactly four questions.")
        if any(type(x) not in (int, str) for x in row):
            raise ValueError("Questions must be integers or strings, excluding booleans.")
    if base is not None and (type(base) is not int or not 0 <= base < len(E)):
        raise ValueError("The base must be an existing zero-based column index.")


def _target(n, targets, mod):
    if type(mod) is not int or mod < 2:
        raise ValueError("mod must be an integer at least two.")
    if (not isinstance(targets, (list, tuple)) or len(targets) != n
            or any(type(x) is not int for x in targets)):
        raise ValueError("One integer target per clause is required.")


@dataclass
class Smith:
    diagonal: sp.Matrix
    left: sp.Matrix
    right: sp.Matrix
    rank: int

    @property
    def nullspace(self):
        return self.right[:, self.rank:]


def _smith(A):
    """Integral kernel via U A W = S, including matrices with zero dimensions."""
    if not A.rows or not A.cols or A.is_zero_matrix:
        return Smith(A.copy(), sp.eye(A.rows), sp.eye(A.cols), 0)
    domain = DomainMatrix.from_Matrix(A).convert_to(sp.ZZ)
    S, U, W = (m.to_Matrix() for m in smith_normal_decomp(domain))
    _check(U * A * W == S, "Incorrect Smith decomposition.")
    _check(abs(U.det(method="domain-ge")) == abs(W.det(method="domain-ge")) == 1,
           "The Smith transforms must be unimodular.")
    rank = sum(S[i, i] != 0 for i in range(min(S.shape)))
    _check(all((S[i, j] != 0) == (i == j and i < rank)
               for i in range(S.rows) for j in range(S.cols)),
           "Unexpected Smith pivot order.")
    _check(A * W[:, rank:] == sp.zeros(A.rows, A.cols - rank),
           "Invalid integer kernel.")
    return Smith(S, U, W, rank)


def kernel(A):
    """Return a column basis of the full integral kernel."""
    return _smith(A).nullspace


def _coordinates(E, active, base):
    letters = [[x for x in active[j] if base is None or x != E[base][j]]
               for j in range(4)]
    coords = [(j, x, y) for j in range(4)
              for x, y in combinations(letters[j], 2)]
    pairs = list(combinations((i for i in range(len(E)) if i != base), 2))
    return coords, pairs


def _classes(E, K, coords, pairs):
    """D contains the areas of K-columns. C contains basic commutator areas."""
    # Unlike a test modulo 2, this computation retains the integer image of C.
    B = sp.zeros(len(coords), len(pairs))
    C = sp.zeros(len(coords), len(pairs))
    for row, (j, x, y) in enumerate(coords):
        for col, (a, b) in enumerate(pairs):
            if E[a][j] == x and E[b][j] == y:
                B[row, col] = C[row, col] = 1
            elif E[a][j] == y and E[b][j] == x:
                C[row, col] = -1
    Q = sp.Matrix(len(pairs), K.cols,
                  lambda i, j: K[pairs[i][0], j] * K[pairs[i][1], j])
    D = B * Q
    # The symmetric sum vanishes by the zero margins of each K-column.
    _check(C * Q == 2 * D, "The integral doubling identity failed.")
    return D, C, Q


def _lifted_basis(second, Q):
    """Reduce only the projected kernel modulo 2, retaining integer lifts.

    Each pair (h,z) satisfies D h = C z. The known lifts (2 e_i, Q_i)
    let us reduce h mod 2 while tracking z. RREF gives a triangular basis H.
    """
    k = Q.cols
    pivots = {}

    def reduce_pair(h, z):
        half = h.applyfunc(lambda a: a // 2)
        return h - 2 * half, z - Q * half

    L = second.nullspace
    for j in range(L.cols):
        h, z = reduce_pair(L[:k, j], L[k:, j])
        for i in sorted(pivots):
            if h[i]:
                u, v = pivots[i]
                h, z = reduce_pair(h - u, z - v)
        pivot = next((i for i in range(k) if h[i]), None)
        if pivot is None:
            continue
        for i, (u, v) in list(pivots.items()):
            if u[pivot]:
                pivots[i] = reduce_pair(u - h, v - z)
        pivots[pivot] = (h, z)
        if len(pivots) == k:
            break

    H, Z = 2 * sp.eye(k), Q.copy()
    for i, (h, z) in pivots.items():
        H[:, i], Z[:, i] = h, z
    return H, Z


def _columns(A):
    return [[int(x) for x in A[:, i]] for i in range(A.cols)]


def _lattice_key(A):
    return hermite_normal_form(A)


def _from_generators(rows, vectors):
    return sp.Matrix(vectors).T if vectors else sp.zeros(rows, 0)


@dataclass
class Lattices:
    base: int | None
    first: Smith
    second: Smith | None
    H: sp.Matrix
    Z: sp.Matrix

    @property
    def K(self):
        return self.first.nullspace

    @property
    def O(self):
        return self.K * self.H

    @property
    def missing(self):
        return [i for i in range(self.H.rows) if self.H[i, i] == 2]

    def decision(self, targets, mod=2):
        """Reuse the lattices for any integer targets or modulus."""
        K, O = self.K, self.O
        _target(K.rows, targets, mod)
        t = sp.Matrix([targets])
        scalar = all(a % mod == 0 for a in t * K)
        residues = [int(a % mod) for a in t * O]
        result = {
            "K_rank": K.cols,
            "K_over_O_size": 1 << len(self.missing),
            "scalar_phase_factorization": scalar,
            "perfect": not any(residues),
            "O_basis": _columns(O),
        }
        if any(residues):
            j = next(i for i, val in enumerate(residues) if val)
            result["obstruction"] = result["O_basis"][j]
        return result

    def _dual(self):
        """Prove that every admissible coefficient vector belongs to H."""
        if not self.missing:
            return 2, []
        k = self.H.cols
        S = self.second
        _check(S is not None, "A parity restriction needs a second kernel.")
        weights = []
        denominator = 2
        for i in self.missing:
            # ell(a) = a_i - sum_{j pivot} H_ij a_j must be even.
            ell = sp.zeros(1, S.right.rows)
            ell[i] = 1
            for j in range(k):
                if self.H[j, j] == 1:
                    ell[j] = -self.H[i, j]
            row = ell * S.right
            _check(all(row[j] % 2 == 0 for j in range(S.rank, row.cols)),
                   "A claimed parity condition fails on the kernel.")
            dual = sp.zeros(1, S.left.rows)
            for j in range(S.rank):
                dual[j] = row[j] / (2 * S.diagonal[j, j])
            dual = dual * S.left
            weights.append(dual)
            denominator = lcm(denominator, *(int(a.q) for a in dual))
        return denominator, [
            [int(a * denominator) % denominator for a in row] for row in weights
        ]

    def _scalar_lift(self, targets, mod):
        """Construct local root phases. They may require more than mod roots."""
        first = self.first
        row = sp.Matrix([targets]) * first.right
        if any(row[j] % mod for j in range(first.rank, row.cols)):
            return None
        coefficients = sp.zeros(1, first.left.rows)
        for i in range(first.rank):
            coefficients[i] = row[i] / (mod * first.diagonal[i, i])
        coefficients *= first.left
        extension = lcm(mod, *(int(x.q) for x in coefficients))
        return {
            "modulus": extension,
            "letter_exponents": [int(x * extension) % extension for x in coefficients],
        }

    def certificate(self, targets, mod=2):
        claim = self.decision(targets, mod)
        rank = self.first.rank
        left_inverse = self.first.right.inv(method="DM")[rank:, :]
        denominator, weights = self._dual()
        return {
            "format": "four-reader-lattices-v1",
            "base": self.base,
            "K_columns": _columns(self.K),
            "K_left_inverse": [[int(x) for x in row] for row in left_inverse.tolist()],
            "H_columns": _columns(self.H),
            "correction_columns": _columns(self.Z),
            "denominator": denominator,
            "weights": weights,
            "scalar_lift": self._scalar_lift(targets, mod),
            "claim": claim,
        }


def analyze(E, base=None):
    """Compute K and O with all letters, or point at one existing column."""
    _table(E, base)
    active = [list(dict.fromkeys(row[j] for row in E)) for j in range(4)]
    M = sp.Matrix([[int(row[j] == x) for row in E]
                   for j in range(4) for x in active[j]])
    first = _smith(M)
    K = first.nullspace
    if not K.cols:
        return Lattices(base, first, None, sp.eye(0), sp.zeros(0, 0))
    coords, pairs = _coordinates(E, active, base)
    if not coords:
        return Lattices(base, first, None, sp.eye(K.cols), sp.zeros(len(pairs), K.cols))
    D, C, Q = _classes(E, K, coords, pairs)
    second = _smith(D.row_join(-C))
    H, Z = _lifted_basis(second, Q)
    _check(D * H == C * Z, "Incorrect integral correction lifts.")
    # Compare against the original projected-kernel HNF algorithm.
    T = second.nullspace[:K.cols, :]
    _check(_lattice_key(H) == _lattice_key(T), "Projected lattice mismatch.")
    _check(all(a.q == 1 for a in 2 * H.inv()), "The quotient must be killed by two.")
    return Lattices(base, first, second, H, Z)


def networks(E, base=None):
    result = analyze(E, base)
    return result.K, result.O


def cross_check(E, result):
    """Compare entire column lattices in both models and with integer Magnus jets."""
    from Magnus import reseaux
    other = analyze(E, 0 if result.base is None else None)
    jets = list(reseaux(E, 2))
    for i, (observed, alternate) in enumerate(((result.K, other.K), (result.O, other.O))):
        magnus = _from_generators(len(E), jets[i])
        _check(_lattice_key(observed) == _lattice_key(alternate) == _lattice_key(magnus),
               f"Integral lattices disagree at degree {i + 1}.")


def decide(questions, targets, mod=2, *, base=None, check=False):
    _table(questions, base)
    _target(len(questions), targets, mod)
    result = analyze(questions, base)
    if check:
        cross_check(questions, result)
    return result.decision(targets, mod)


def _demo():
    for name in ("klein", "cyclic", "duplicates", "isolated", "phase_extension"):
        path = Path(__file__).with_name("examples") / (name + ".json")
        data = json.loads(path.read_text(encoding="utf-8"))
        answer = decide(**data, check=True)
        print(name, json.dumps(answer, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, nargs="?", help="JSON instance, or omit for demos")
    parser.add_argument("--base", type=int, help="Omit the letters of this zero-based column")
    parser.add_argument("--check", action="store_true", help="Compare unpointed, pointed and Magnus")
    parser.add_argument("--certificate", type=Path, help="Write an independently checkable proof")
    args = parser.parse_args()
    if args.input is None:
        if args.base is not None or args.certificate or args.check:
            parser.error("Options require a JSON input file.")
        _demo()
        return
    from verify import load_json, read_instance, verify
    data = load_json(args.input)
    E, target, mod = read_instance(data)
    result = analyze(E, args.base)
    if args.check:
        cross_check(E, result)
    answer = result.decision(target, mod)
    if args.certificate:
        if args.certificate.resolve() == args.input.resolve():
            raise ValueError("Choose distinct paths for the instance and certificate.")
        proof = result.certificate(target, mod)
        _check(verify(data, proof) == answer, "Certificate verification failed.")
        args.certificate.write_text(json.dumps(proof, indent=2, sort_keys=True) + "\n",
                                    encoding="utf-8")
    print(json.dumps(answer, indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, ArithmeticError) as error:
        print(f"Decide4: {error}", file=sys.stderr)
        sys.exit(2)
