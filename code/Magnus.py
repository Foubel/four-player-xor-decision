"""Independent exact Magnus check for four readers.

Only orders 1, 2 and 3 are needed. Neither SymPy nor Decide4 is imported.
"""
from __future__ import annotations

from itertools import combinations
from math import gcd


class Jets:
    """Truncated noncommutative products. Each polynomial stores the jet minus 1."""

    def __init__(self, E, order=2, base=0):
        if (not isinstance(E, (list, tuple)) or not E
                or any(not isinstance(e, (list, tuple)) or len(e) != 4
                       or any(type(a) not in (int, str) for a in e) for e in E)):
            raise ValueError("A nonempty four-reader table is required.")
        if type(order) is not int or order not in (1, 2, 3):
            raise ValueError("The audit uses orders 1, 2, or 3.")
        if base is not None and (type(base) is not int or not 0 <= base < len(E)):
            raise ValueError("Invalid base column.")
        self.n, self.order = len(E), order
        self.indices = [i for i in range(len(E)) if i != base]
        self.neutral = ((0,) * self.n, tuple({} for _ in range(4)))
        codes = [{a: i for i, a in enumerate(dict.fromkeys(row))}
                 for row in zip(*E, strict=True)]
        self.X = {}
        for a in self.indices:
            exponents = tuple(int(i == a) - int(i == base) for i in range(self.n))
            images = tuple({} if base is not None and E[a][j] == E[base][j]
                           else {(codes[j][E[a][j]],): 1} for j in range(4))
            self.X[a] = (exponents, images)

    def jet(self, P, Q):
        R = P.copy()
        for v, b in Q.items():
            R[v] = R.get(v, 0) + b
            for u, a in P.items():
                if len(u) + len(v) <= self.order:
                    R[u + v] = R.get(u + v, 0) + a * b
        return {u: a for u, a in R.items() if a}

    def mul(self, g, h):
        return (tuple(a + b for a, b in zip(g[0], h[0], strict=True)),
                tuple(self.jet(P, Q) for P, Q in zip(g[1], h[1], strict=True)))

    def inv(self, g):
        # (1+P)^{-1}-1 = -P + P^2 - P^3 through the selected order.
        def rev(P):
            R = {}
            for _ in range(self.order):
                Q = {u: -a for u, a in P.items()}
                for u, a in P.items():
                    for v, b in R.items():
                        if len(u) + len(v) <= self.order:
                            Q[u + v] = Q.get(u + v, 0) - a * b
                R = {u: a for u, a in Q.items() if a}
            return R
        return tuple(-a for a in g[0]), tuple(rev(P) for P in g[1])

    def power(self, g, k):
        if k < 0:
            g, k = self.inv(g), -k
        if k == 1:
            return g
        h = self.neutral
        while k:
            if k % 2:
                h = self.mul(h, g)
            k //= 2
            if k:
                g = self.mul(g, g)
        return h

    def bracket(self, g, h):
        if not any(h[1]):
            return self.neutral
        p, q = self.mul(g, h), self.mul(h, g)
        return self.neutral if p == q else self.mul(p, self.inv(q))

    def ordered(self, exponents):
        """Ordered word on columns. The base power is omitted in the pointed model."""
        if len(exponents) != self.n:
            raise ValueError("Incorrect number of exponents.")
        word = self.neutral
        for a in self.indices:
            word = self.mul(word, self.power(self.X[a], exponents[a]))
        return word

    def corrected(self, blocks, powers, correction):
        """Evaluate the compressed word represented by a proof column."""
        word = self.neutral
        for block, power in zip(blocks, powers, strict=True):
            if power:
                word = self.mul(word, self.power(self.ordered(block), power))
        for (i, j), val in zip(combinations(self.indices, 2), correction, strict=True):
            if val:
                bracket = self.bracket(self.X[i], self.X[j])
                word = self.mul(word, self.power(bracket, -val))
        return word

    def dedup(self, words):
        unique = {}
        for g in words:
            if g != self.neutral:
                key = (g[0], tuple(frozenset(p.items()) for p in g[1]))
                unique.setdefault(key, g)
        return list(unique.values())

    @staticmethod
    def leading(g, j):
        return min(((i, u) for i, p in enumerate(g[1]) for u in p if len(u) == j),
                   default=None)

    def kernel(self, words, j):
        # Euclidean column operations on degree-j coefficients. Multiplication
        # of lifted words preserves their higher-order jets during elimination.
        pivots = {}
        for g in words:
            while True:
                k = self.leading(g, j)
                if k is None:
                    yield g
                    break
                if k not in pivots:
                    pivots[k] = g
                    break
                h = pivots[k]
                i, u = k
                q, remainder = divmod(g[1][i][u], h[1][i][u])
                if q:
                    g = self.mul(g, self.power(h, -q))
                if remainder:
                    pivots[k], g = g, h

    def generators(self):
        X = list(self.X.values())
        A = X
        for j in range(1, self.order + 1):
            lifts = list(self.kernel(A, j))
            comm = ([self.bracket(x, y) for x in X for y in A]
                    if j < self.order else [])
            A = self.dedup(lifts + comm)
            if any(len(u) <= j for g in A for p in g[1] for u in p):
                raise ArithmeticError("A low-degree Magnus coefficient survived.")
            yield [g[0] for g in A if any(g[0])]


def reseaux(E, s=2, *, base=0):
    """Yield integer generating families at successive orders, one through s."""
    yield from Jets(E, s, base=base).generators()


def checks():
    for name, operation, expected in (
        ("Cyclic", lambda x, j: (x + j) % 4, [1, 1, 1]),
        ("Klein", lambda x, j: x ^ j, [1, 2, 2]),
    ):
        E = [[i] * 4 for i in range(4)] + [
            [operation(i, j) for j in range(4)] for i in range(4)
        ]
        for base in (0, None):
            observed = []
            for generators in reseaux(E, 3, base=base):
                if not all(list(v) == [v[0]] * 4 + [-v[0]] * 4 for v in generators):
                    raise ArithmeticError("Unexpected direction in a rank-one example.")
                observed.append(gcd(*(v[0] for v in generators)))
            if observed != expected:
                raise ArithmeticError(f"{name}, base {base}: {observed}")
            print(name, "base", base, observed)


if __name__ == "__main__":
    checks()
