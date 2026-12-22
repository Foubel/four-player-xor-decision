"""Decide perfect four-reader games by two kernels modulo m = r*s*u.

Only the Python standard library is needed. All active letters are kept.
Matrices A, C and D are stored by rows. U and V are lists of generating
columns, not necessarily bases. Generators of the modular relation module
need not be integral relations. See analyze() for the complete calculation.

For n columns, the two systems have O(n) and O(n^2) rows and columns.
Each kernel step adds at most one generator and reduces vectors modulo m.
Bareiss entries are minors. Column norms at most two give
s*u <= 2**(n*(n+1)//2), so log(m) is O(log(r) + n^2). No step enumerates
residues, factors a modulus or divides by a nonunit in Z/m.
"""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
from itertools import combinations
import json
from pathlib import Path
import sys


Vector = tuple[int, ...]
Matrix = tuple[Vector, ...]


def _check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def _modulus(m):
    if type(m) is not int or m < 2:
        raise ValueError("The modulus must be an integer at least two.")


def _vector(v, width):
    if (not isinstance(v, (tuple, list)) or len(v) != width
            or any(type(a) is not int for a in v)):
        raise ValueError(f"Expected a vector of {width} integers.")


def _dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


@dataclass(frozen=True)
class Minor:
    """Selected row and column indices in pivot order, both zero-based."""
    rows: Vector
    cols: Vector
    absdet: int

    @property
    def rank(self):
        return len(self.rows)


def full_rank_minor(matrix) -> Minor:
    """Select a maximal-rank minor by rectangular Bareiss elimination.

    Skip pivotless columns. A trailing entry after k pivots is a bordered
    minor on the selected rows and columns, including their pivot order.
    Hence the last pivot gives the determinant of our selected square.
    """
    if not matrix:
        return Minor((), (), 1)
    width = len(matrix[0])
    for row in matrix:
        _vector(row, width)
    a = [list(row) for row in matrix]
    order = list(range(len(a)))
    cols = []
    previous = 1
    for j in range(width):
        k = len(cols)
        if k == len(a):
            break
        p = next((i for i in range(k, len(a)) if a[i][j]), None)
        if p is None:
            continue
        a[k], a[p] = a[p], a[k]
        order[k], order[p] = order[p], order[k]
        pivot = a[k][j]
        for i in range(k + 1, len(a)):
            entry = a[i][j]
            if not entry and pivot == previous:
                continue
            for t in range(j + 1, width):
                num = pivot * a[i][t] - entry * a[k][t]
                a[i][t], rem = divmod(num, previous)
                _check(rem == 0, "Inexact Bareiss division.")
            a[i][j] = 0
        cols.append(j)
        previous = pivot
    return Minor(tuple(order[:len(cols)]), tuple(cols), abs(previous))


def _bezout(a, b):
    """Return d, x, y with a*x + b*y = d = gcd(a,b), for a,b >= 0."""
    x, u, y, v = 1, 0, 0, 1
    while b:
        q, rem = divmod(a, b)
        a, b = b, rem
        x, u = u, x - q * u
        y, v = v, y - q * v
    return a, x, y


@dataclass(frozen=True)
class KernelStep:
    """Residues of the old columns, Bezout data, then the new columns."""
    values: Vector
    d: int
    y: Vector
    columns: Matrix


def kernel_mod(rows, width, m, *, on_step=None) -> Matrix:
    """Generate the kernel over Z/m. Specify width even for zero rows.

    If supplied, on_step receives a KernelStep after each input row.
    The returned tuple contains columns in canonical residues.
    """
    _modulus(m)
    if type(width) is not int or width < 0:
        raise ValueError("Expected a nonnegative matrix width.")
    columns = tuple(tuple(int(i == j) for i in range(width)) for j in range(width))
    for row in rows:
        _vector(row, width)
        values = tuple(_dot(row, v) % m for v in columns)
        # Maintain f(y) = d mod m and y in the current span. Reducing y
        # at every Bezout update avoids accumulating large coefficients.
        d, y = m, (0,) * width
        for a, v in zip(values, columns, strict=True):
            if a % d:
                d, p, q = _bezout(d, a)
                y = tuple((p * b + q * c) % m for b, c in zip(y, v, strict=True))
                if d == 1:
                    break
        _check(_dot(row, y) % m == d % m, "Invalid Bezout lift.")
        if d != m:
            updated = []
            for a, v in zip(values, columns, strict=True):
                t, rem = divmod(a, d)
                _check(rem == 0, "The row gcd must divide every residue.")
                updated.append(tuple((b - t * c) % m for b, c in zip(v, y, strict=True))
                               if t else v)
            # If sum l_i f(v_i) = 0 mod m, then sum l_i (a_i/d) is a
            # multiple of m/d. The following column supplies that multiple.
            updated.append(tuple(((m // d) * c) % m for c in y))
            columns = tuple(dict.fromkeys(v for v in updated if any(v)))
        # If d=m the entire span already satisfies this row.
        if on_step is not None:
            on_step(KernelStep(values, d, y, columns))
    return columns


def _matrices(questions):
    """Return the full incidence and commutator matrices in input order."""
    if not isinstance(questions, (list, tuple)) or not questions:
        raise ValueError("Expected a nonempty four-reader table.")
    for row in questions:
        if (not isinstance(row, (list, tuple)) or len(row) != 4
                or any(type(a) not in (int, str) for a in row)):
            raise ValueError("Each row needs four integer or string questions.")
    pairs = tuple(combinations(range(len(questions)), 2))
    A, C = [], []
    for letters in zip(*questions, strict=True):
        alphabet = tuple(dict.fromkeys(letters))
        A.extend(tuple(int(q == x) for q in letters) for x in alphabet)
        for x, y in combinations(alphabet, 2):
            C.append(tuple(int(letters[i] == x and letters[j] == y)
                           - int(letters[i] == y and letters[j] == x)
                           for i, j in pairs))
    return tuple(A), tuple(C)


def _areas(C, U, m):
    """Compute D_j = b(U_j). In a fixed coordinate B(e,f)=1 iff C_ef=1."""
    products = tuple(tuple((a * b) % m for a, b in combinations(v, 2)) for v in U)
    D = []
    for row in C:
        forward = [j for j, sign in enumerate(row) if sign == 1]
        areas = tuple(sum(q[j] for j in forward) % m for q in products)
        # Check 2D=CQ without cancelling two, even for an even modulus.
        _check(all((2 * area - _dot(row, q)) % m == 0
                   for area, q in zip(areas, products, strict=True)),
               "The modular doubling identity failed.")
        D.append(areas)
    return tuple(D)


def _combination(columns, coeffs, n, m):
    result = [0] * n
    for a, v in zip(coeffs, columns, strict=True):
        if a:
            for i, b in enumerate(v):
                result[i] = (result[i] + a * b) % m
    return tuple(result)


@dataclass(frozen=True)
class Reduction:
    """Numerical data for replaying both kernels at a fixed target modulus."""
    n: int
    r: int
    minor_A: Minor
    minor_C: Minor
    A: Matrix
    C: Matrix
    U: Matrix
    D: Matrix
    V: Matrix
    counts: Matrix

    @property
    def m(self):
        return self.r * self.minor_A.absdet * self.minor_C.absdet

    def decision(self, targets):
        """Check target charges. A negative witness is a relation modulo m."""
        _vector(targets, self.n)
        t = tuple(a % self.r for a in targets)
        answer = {"perfect": True, "mod": self.r, "m": self.m,
                  "s": self.minor_A.absdet, "u": self.minor_C.absdet}
        for v, count in zip(self.V, self.counts, strict=True):
            charge = _dot(t, count) % self.r
            if charge:
                k = len(self.U)
                answer["perfect"] = False
                answer["modular_obstruction"] = {
                    "blocks": list(v[:k]), "commutators": list(v[k:]),
                    "counts": list(count), "charge": charge,
                }
                break
        return answer


def analyze(questions, mod=2) -> Reduction:
    """Compute a reusable modular test for the given table and output modulus.

    For a valid game character, the integral area identity and dilation
    give descent modulo r*s*u. Conversely integral relations reduce to
    modular ones. All first coordinates of the sorted U-blocks vanish
    modulo m, so their central coordinates add. The second kernel gives
    all products of these blocks corrected by commutators with plus sign.
    """
    _modulus(mod)
    A, C = _matrices(questions)
    n = len(questions)
    a, c = full_rank_minor(A), full_rank_minor(C)
    m = mod * a.absdet * c.absdet
    U = kernel_mod(A, n, m)
    _check(all(_dot(row, v) % m == 0 for row in A for v in U),
           "Invalid first kernel generator.")
    D = _areas(C, U, m)
    combined = tuple(x + y for x, y in zip(D, C, strict=True))
    k = len(U)
    V = kernel_mod(combined, k + n * (n - 1) // 2, m)
    _check(all(_dot(row, v) % m == 0 for row in combined for v in V),
           "Invalid second kernel generator.")
    counts = tuple(_combination(U, v[:k], n, m) for v in V)
    return Reduction(n, mod, a, c, A, C, U, D, V, counts)


def decide(questions, targets, mod=2):
    """Return the perfect-play decision on the same input schema as Decide4."""
    if isinstance(questions, (list, tuple)):
        _vector(targets, len(questions))
    return analyze(questions, mod).decision(targets)


def main():
    from verify import load_json, read_instance  # Shared standard-library JSON schema.
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="Four-reader JSON instance")
    parser.add_argument("--details", action="store_true",
                        help="Include selected minors, matrices and generating columns")
    args = parser.parse_args()
    E, t, r = read_instance(load_json(args.input))
    data = analyze(E, r)
    answer = data.decision(t)
    if args.details:
        answer["details"] = asdict(data)
    print(json.dumps(answer, indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, ArithmeticError) as error:
        print(f"modular: {error}", file=sys.stderr)
        sys.exit(2)
