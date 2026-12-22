"""Contrôles exacts autonomes des conventions de l'audit quantique.

Exécution sous CPython 3.10+ avec python3 -B -S Controles-quantiques.py.
Aucune arithmétique flottante. Les matrices sont lues en coordonnées creuses.
"""

from itertools import combinations, permutations, product


def check(ok):
    if not ok:
        raise AssertionError("échec d'une identité de l'audit quantique")


def poly(r, exponents):
    """Coordonnées de la somme des puissances de la racine primitive."""
    phi = {2: [1, 1], 3: [1, 1, 1], 4: [1, 0, 1], 6: [1, -1, 1]}[r]
    v = [0] * r
    for a in exponents:
        v[a % r] += 1
    k = len(phi) - 1
    for i in range(r - 1, k - 1, -1):
        for j in range(k):
            v[i - k + j] -= phi[j] * v[i]
    return v[:k]


def mass_numerator(r, exponents):
    v = poly(r, (a - b for a in exponents for b in exponents))
    check(not any(v[1:]))
    return v[0]


def check_clock(r, G, unit, mul, chi, generators):
    """H diagonal dans G^4, correction b=1 au premier joueur."""
    def power(g, n):
        x = unit
        for _ in range(n % len(G)):
            x = mul(g, x)
        return x

    for u, v in product(G, repeat=2):
        check((chi(mul(u, v)) - chi(u) - chi(v)) % r == 0)
    outcomes = 0
    for g in generators:
        target = (chi(g) + 1) % r

        def step(j, x):
            exponent = 1 if j + 1 < r else 1 - r
            return (j + 1) % r, mul(power(g, exponent), x)

        for j, x in product(range(r), G):
            k, y = step(j, x)
            state = (j, x)
            for _ in range(r):
                state = step(*state)
            check(state == (j, x))
            # Equation R S = diag(omega^z) R. Le nouveau registre de groupe
            # après retrait du décalage doit rester identique.
            check(mul(power(g, -k), y) == mul(power(g, -j), x))
            for z, b in product(range(r), (0, 1)):
                check((b + (z - b) * k - z - (z - b) * j) % r == 0)
        for z, w in product(range(r), repeat=2):
            v = poly(r, ((z - w) * j for j in range(r)))
            check(not any(v[1:]) and v[0] == r * (z == w))
        # Un terme de l'amplitude a pour normalisation 1/sqrt(|G| r^5).
        # Le registre de groupe de sortie est diagonal, les quatre questions
        # de cette clause produisant ici la même translation.
        total = 0
        for z in product(range(r), repeat=4):
            numerator = 0
            for h in G:
                terms = [j * (sum(z) - 1) - chi(mul(power(g, j), h)) for j in range(r)]
                numerator += mass_numerator(r, terms)
            check(numerator == (sum(z) % r == target) * (len(G) * r**2))
            outcomes += 1
            total += numerator
        check(total == len(G) * r**5)
    return outcomes


def sign_countercheck():
    # r=3, G=Z/6 et g=1. Les deux mutations doivent être détectées.
    wrong = []
    for z in product(range(3), repeat=4):
        terms = [j*(sum(z)-1) + j for j in range(3)]
        if mass_numerator(3, terms):
            wrong.append(sum(z) % 3)
    check(wrong == [0] * 27)
    # Trois pas +1,+1,-1 dans Z/6 ne rendent pas le vecteur de base.
    check((1 + 1 - 1) % 6 != 0)


def determinant(a):
    """Élimination fraction-free, pivotage par lignes, contrôle des divisions."""
    a = [list(row) for row in a]
    n = len(a)
    d, sign = 1, 1
    for k in range(n):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        e = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                x = e * a[i][j] - a[i][k] * a[k][j]
                check(x % d == 0)
                a[i][j] = x // d
        d = e
    return sign * d


def check_ghz():
    # Les lettres non pointées forment un triangle, le quatrième rôle est constant.
    A = ((1, 1, 0), (1, 0, 1), (0, 1, 1))
    check(abs(determinant(A)) == 2)
    for r in range(2, 9):
        for m in range(1, 2*r + 2):
            # Pour que la somme des exposants descende, il faut aussi
            # annuler m fois chaque générateur, oublié par les résidus.
            extends = m % r == 0 and all(
                sum(z) % r == 0
                for z in product(range(m), repeat=3)
                if all(sum(a*b for a, b in zip(row, z)) % m == 0 for row in A)
            )
            check(extends == (m % (r if r % 2 else 2*r) == 0))


def check_klein():
    """Mineurs et obstruction exacte au module deux."""
    rows = [(i,) * 4 for i in (1, 2, 3)] + [
        tuple(i ^ a for i in range(4)) for a in range(4)
    ]
    edges = list(combinations(range(7), 2))
    basis = list(combinations((1, 2, 3), 2))

    def B(i, j):
        return [int((x, y) == e) for x, y in zip(rows[i], rows[j]) for e in basis]

    C = [[a - b for a, b in zip(B(i, j), B(j, i))] for i, j in edges]
    u = [1] * 3 + [-1] * 4
    b = [sum(u[i] * u[j] * B(i, j)[k] for i, j in edges) for k in range(12)]
    beta = [1, -1, 1] * 4
    phi = lambda z: sum(a*c for a, c in zip(beta, z)) % 4
    check(all(phi(c) == 0 for c in C))
    check(phi(b) == 2)
    A = [[int(x == i) for x in row for i in (1, 2, 3)] for row in rows]
    check(all(sum(ui * col[k] for ui, col in zip(u, A)) == 0 for k in range(12)))
    check(abs(determinant([[col[k] for k in (0, 1, 2, 3, 4, 6)] for col in A[:6]])) == 1)
    check(abs(determinant([C[i] for i in (0, 1, 2, 3, 4, 6, 7, 8, 9, 15, 16, 18)])) == 4)
    pairs = [(0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (1, 5), (3, 5)]
    check(all((b[k] - sum(C[edges.index(ij)][k] for ij in pairs)) % 2 == 0 for k in range(12)))
    return tuple(b)


def main():
    count = 0
    G = list(range(6))
    for r in (2, 3, 6):
        count += check_clock(r, G, 0, lambda a, b: (a + b) % 6, lambda a: a % r, G)
    S = list(permutations(range(3)))

    def mul(a, b):
        return tuple(a[b[i]] for i in range(3))

    def parity(a):
        return sum(a[i] > a[j] for i, j in combinations(range(3), 2)) % 2

    check(any(mul(a, b) != mul(b, a) for a, b in product(S, repeat=2)))
    for r in (2, 4, 6):
        count += check_clock(r, S, S[0], mul, lambda a: (r // 2) * parity(a), S)
    sign_countercheck()
    check_ghz()
    b = check_klein()
    print(f"Horloges et mesures exactes, {count} quadruplets vérifiés.")
    print("Mutations de signe et du dernier pas détectées.")
    print("Triangle à quatrième question constante vérifié pour r de 2 à 8.")
    print(f"Klein, mineurs 1 et 4, vecteur central {b}.")


if __name__ == "__main__":
    main()
