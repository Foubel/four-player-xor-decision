"""Audit the modular four-reader algorithm. All small oracles are independent.

Running with -S checks the standard-library solver against brute force, the
saved proofs and Magnus. With SymPy, also compare the entire projected images
modulo r against the integral lattices computed by Decide4.
"""
from __future__ import annotations

from importlib.util import find_spec
from itertools import combinations, combinations_with_replacement, product
import json
from math import gcd
from pathlib import Path
import random
import subprocess
import sys
import unittest

from Magnus import Jets, reseaux
from modular import analyze, decide, full_rank_minor, kernel_mod
from verify import load_json, read_instance, verify

ROOT = Path(__file__).resolve().parent
EXAMPLES = ROOT / "examples"
NAMES = ("klein", "cyclic", "duplicates", "isolated", "mixed",
         "phase_extension", "ternary_extension")


def fixture(name):
    return load_json(EXAMPLES / f"{name}.json")


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def det(rows):
    """Laplace expansion, only for the small minor tests."""
    if not rows:
        return 1
    return sum((-1) ** j * x * det([r[:j] + r[j+1:] for r in rows[1:]])
               for j, x in enumerate(rows[0]) if x)


def minor(matrix, rows, cols):
    return det([[matrix[i][j] for j in cols] for i in rows])


def span(columns, width, m):
    """Enumerate a small modular image for test purposes only."""
    result = {(0,) * width}
    for v in set(columns):
        if not any(a % m for a in v):
            continue
        result = {tuple((x + k * y) % m for x, y in zip(w, v, strict=True))
                  for w in result for k in range(m)}
    return result


def prefix_areas(E, U, m):
    """Independent sorted-word area calculation by running letter counts."""
    rows = []
    for letters in zip(*E, strict=True):
        for x, y in combinations(dict.fromkeys(letters), 2):
            values = []
            for v in U:
                earlier = area = 0
                for a, b in zip(letters, v, strict=True):
                    if a == x:
                        earlier += b
                    if a == y:
                        area += earlier * b
                values.append(area % m)
            rows.append(tuple(values))
    return tuple(rows)


class ArithmeticTests(unittest.TestCase):
    def test_selected_minors_and_rank(self):
        big = 2 ** 640 + 15
        cases = [[], [[], []], [[0] * 5] * 3, [[0, 0, 3], [0, -2, -1]],
                 [[0, 0, 0, 1], [1, 0, 0, 1], [0, 0, -2, 0], [3, 0, 2, 1]],
                 [[big, -1, 0], [0, big, 1], [1, 2, -big]]]
        rng = random.Random(67573)
        for h, w in product(range(1, 6), repeat=2):
            for _ in range(4):
                cases.append([[rng.choice([-3, -1, 0, 0, 0, 2]) for _ in range(w)]
                              for _ in range(h)])
        for rows in cases:
            a = full_rank_minor(rows)
            self.assertEqual(a.rank, len(a.cols))
            self.assertGreater(a.absdet, 0)
            self.assertEqual(a.absdet, abs(minor(rows, a.rows, a.cols)))
            # All minors of order rank+1 vanish.
            k = a.rank + 1
            for I in combinations(range(len(rows)), k):
                for J in combinations(range(len(rows[0])), k):
                    self.assertEqual(minor(rows, I, J), 0)

    def test_last_column_is_essential(self):
        steps = []
        self.assertEqual(kernel_mod([[2]], 1, 4, on_step=steps.append), ((2,),))
        step, = steps
        self.assertEqual((step.d, step.values, step.y), (2, (2,), (1,)))
        # The corrected old generator alone would be zero.
        self.assertEqual(1 - (step.values[0] // step.d) * step.y[0], 0)
        self.assertEqual(kernel_mod([[4, 6], [0, 0]], 2, 12),
                         kernel_mod([[4, 6]], 2, 12))
        b = 2 ** 258 + 33
        c = 2 ** 121 + 7
        # A negative entry may produce both c and -c modulo b*c.
        # The generating family is allowed to be redundant.
        generators = kernel_mod([[-b, 0]], 2, b*c)
        self.assertIn((0, 1), generators)
        self.assertEqual(gcd(b*c, *(x for x, _ in generators)), c)

    def test_every_kernel_step_by_enumeration(self):
        rng = random.Random(3923)
        for m in (2, 3, 4, 5, 6, 8, 9, 10, 12):
            for width in range(4):
                for _ in range(4):
                    rows = [[rng.randrange(-2*m, 3*m) for _ in range(width)]
                            for _ in range(4)]
                    trace = []
                    final = kernel_mod(rows, width, m, on_step=trace.append)
                    old = kernel_mod([], width, m)
                    expected = set(product(range(m), repeat=width))
                    for f, step in zip(rows, trace, strict=True):
                        values = tuple(dot(f, v) % m for v in old)
                        self.assertEqual(step.values, values)
                        self.assertEqual(step.d, gcd(m, *values))
                        self.assertIn(step.y, expected)
                        self.assertEqual(dot(f, step.y) % m, step.d % m)
                        self.assertLessEqual(len(step.columns), len(old) + 1)
                        self.assertTrue(all(0 <= a < m for v in step.columns for a in v))
                        expected = {v for v in expected if dot(f, v) % m == 0}
                        self.assertEqual(span(step.columns, width, m), expected)
                        old = step.columns
                    self.assertEqual(final, old)

    def test_empty_shapes_and_validation(self):
        self.assertEqual(kernel_mod([], 0, 7), ())
        self.assertEqual(kernel_mod([[], []], 0, 8), ())
        self.assertEqual(kernel_mod([], 2, 4), ((1, 0), (0, 1)))
        self.assertEqual(kernel_mod([[0, 0]], 2, 4), ((1, 0), (0, 1)))
        for bad in (0, -1, True, 2.5):
            with self.assertRaises(ValueError):
                kernel_mod([], 2, bad)
        with self.assertRaises(ValueError):
            kernel_mod([[1, 2]], 1, 4)
        with self.assertRaises(ValueError):
            full_rank_minor([[1, 2], [1]])


class GameTests(unittest.TestCase):
    def check_replay(self, E, t, r):
        data = analyze(E, r)
        k, n, m = len(data.U), data.n, data.m
        self.assertEqual(m, r * data.minor_A.absdet * data.minor_C.absdet)
        self.assertLessEqual(m, r * 2 ** (n * (n + 1) // 2))
        self.assertEqual(len(data.A), sum(len(set(row)) for row in zip(*E)))
        self.assertTrue(all(sum(col) == 4 for col in zip(*data.A, strict=True)))
        self.assertEqual(data.D, prefix_areas(E, data.U, m))
        self.assertLessEqual(k, n + len(data.A))
        self.assertLessEqual(len(data.V), k + n*(n-1)//2 + len(data.C))
        jets = Jets(E, 2, base=None)
        for v, count in zip(data.V, data.counts, strict=True):
            z, w = v[:k], v[k:]
            self.assertTrue(all((dot(d, z) + dot(c, w)) % m == 0
                                for d, c in zip(data.D, data.C, strict=True)))
            # Jets.corrected uses negative commutator powers. The system
            # here uses [D|C], so reverse the sign of its final arguments.
            powers, images = jets.corrected(data.U, z, [-x for x in w])
            self.assertEqual(count, tuple(x % m for x in powers))
            for image in images:
                # The class-two coordinates keep only distinct-letter pairs.
                # A diagonal binomial coefficient may survive for even m.
                for key, value in image.items():
                    if len(key) == 1 or key[0] != key[1]:
                        self.assertEqual(value % m, 0)
        answer = data.decision(t)
        if not answer["perfect"]:
            witness = answer["modular_obstruction"]
            pair = (tuple(witness["blocks"] + witness["commutators"]), tuple(witness["counts"]))
            self.assertIn(pair, list(zip(data.V, data.counts, strict=True)))
            self.assertEqual(witness["charge"], dot(t, witness["counts"]) % r)
            self.assertNotEqual(witness["charge"], 0)
        return answer

    def test_all_saved_proofs_and_modular_replay(self):
        for name in NAMES:
            with self.subTest(name=name):
                game = fixture(name)
                E, t, r = read_instance(game)
                truth = verify(game, load_json(EXAMPLES / f"{name}.proof.json"))
                answer = self.check_replay(E, t, r)
                self.assertEqual(answer, decide(**game))
                self.assertEqual(answer["perfect"], truth["perfect"])

    def test_magnus_images_and_extensions(self):
        # Equality of the images modulo r tests every target simultaneously.
        for name in NAMES:
            E, t, r = read_instance(fixture(name))
            integral = list(reseaux(E, 2, base=None))[-1]
            for mod in (2, 3, 4, 6, 8, 9, 12):
                data = analyze(E, mod)
                with self.subTest(name=name, mod=mod):
                    self.assertEqual(span(data.counts, len(E), mod),
                                     span(integral, len(E), mod))
            expected = decide(E, t, r)["perfect"]
            for factor in (2, 3, 5, 2 ** 96 + 6):
                target = [factor * (a + (j-3)*r) for j, a in enumerate(t)]
                self.assertEqual(decide(E, target, factor*r)["perfect"], expected)
        # Exercise the integer API independently of JSON decimal digit limits.
        r = (1 << 16500) + 2
        data = analyze(fixture("klein")["questions"], r)
        self.assertTrue(data.decision([r//2] + [0]*7)["perfect"])
        self.assertFalse(data.decision([r//2 + 1] + [0]*7)["perfect"])

    def test_four_rows_with_binary_questions(self):
        # Flip letters independently to make the first row zero, then
        # sort the remaining rows. Repeated rows remain distinct columns.
        checked = 0
        for tail in combinations_with_replacement(product(range(2), repeat=4), 3):
            E = [(0,)*4, *tail]
            integral = list(reseaux(E, 2, base=None))[-1]
            for r in (2, 3, 4, 6):
                counts = analyze(E, r).counts
                self.assertEqual(span(counts, 4, r), span(integral, 4, r), (E, r))
                checked += 1
        self.assertEqual(checked, 816 * 4)

    def test_direct_finite_word_enumeration(self):
        # Two letters per reader. Track all four counts and the four
        # ordered 0-before-1 coordinates directly while appending letters.
        # Positive words suffice because every generator has finite order.
        E = [(0, 0, 0, 0), (1, 1, 1, 1), (1, 0, 1, 0), (0, 1, 0, 1)]
        for r in (2, 3, 4):
            data = analyze(E, r)
            self.assertEqual(data.m, r)
            zero = (0,) * 4
            seen = {(zero, zero)}
            pending = list(seen)
            relations = set()
            while pending:
                count, area = pending.pop()
                left = tuple(sum(count[j] for j in range(4) if not E[j][i]) % r
                             for i in range(4))
                if left == area == zero and sum(count) % r == 0:
                    relations.add(count)
                for j, row in enumerate(E):
                    u = tuple((count[i] + int(i == j)) % r for i in range(4))
                    c = tuple((area[i] + left[i] * row[i]) % r for i in range(4))
                    if (u, c) not in seen:
                        seen.add((u, c))
                        pending.append((u, c))
            self.assertEqual(relations, span(data.counts, 4, r))

    def test_reducing_only_modulo_r_can_fail(self):
        for name in ("klein", "isolated", "ternary_extension"):
            E, t, r = read_instance(fixture(name))
            correct = analyze(E, r)
            self.assertTrue(correct.decision(t)["perfect"])
            U = kernel_mod(correct.A, len(E), r)
            D = prefix_areas(E, U, r)
            system = [a + b for a, b in zip(D, correct.C, strict=True)]
            V = kernel_mod(system, len(U) + len(E)*(len(E)-1)//2, r)
            charges = [dot(t, v) for v in U]
            self.assertTrue(any(dot(charges, v[:len(U)]) % r for v in V))

    def test_modular_counts_need_not_lift_integrally(self):
        for name in ("phase_extension", "ternary_extension"):
            E, t, r = read_instance(fixture(name))
            data = analyze(E, r)
            self.assertEqual(data.minor_A.rank, len(E))
            # The integral margin kernel is zero. Nonzero relations in
            # the finite group exist, but vanish after reduction to r.
            self.assertTrue(any(any(v) for v in data.counts))
            self.assertTrue(all(x % r == 0 for v in data.counts for x in v))
            self.assertTrue(data.decision(t)["perfect"])

    def test_empty_coordinates_duplicates_and_mixed_types(self):
        self.assertTrue(decide([["x", 0, 1, 2]], [-23], 15)["perfect"])
        E = [(42, "a", 0, "0")] * 5
        data = analyze(E, 4)
        self.assertEqual((data.minor_C.rank, data.minor_C.absdet), (0, 1))
        self.assertTrue(data.decision([1, -3, 5, 1, 9])["perfect"])
        self.assertFalse(data.decision([1, -3, 5, 1, 8])["perfect"])
        E = [[x, y, "fixed", -1] for x, y in product((1, "1"), repeat=2)]
        self.assertFalse(decide(E, [0, 0, 0, 1], 6)["perfect"])
        self.assertTrue(decide(E, [0, 1, 2, 3], 6)["perfect"])

    def test_disjoint_torsion_components(self):
        E = fixture("klein")["questions"]
        E = E + [[x+4 for x in e] for e in E]
        for r in (2, 3, 6, 10):
            data = analyze(E, r)
            for x, y in product({0, 1, r//2, r}, repeat=2):
                t = [x] + [0]*7 + [y] + [0]*7
                self.assertEqual(data.decision(t)["perfect"], 2*x % r == 2*y % r == 0)

    def test_bad_instances(self):
        for bad in ([], [0], [[0]*3], [[1]*5], [[True]*4], [[None]*4], [[1.0]*4]):
            with self.assertRaises(ValueError):
                analyze(bad)
        E = [[0]*4]
        for t in ([], [1, 2], [False], [0.0], ["1"]):
            with self.assertRaises(ValueError):
                decide(E, t)
        for r in (0, 1, -1, 2.0, False):
            with self.assertRaises(ValueError):
                decide(E, [0], r)

    def test_cli_with_only_standard_library(self):
        p = subprocess.run([sys.executable, "-B", "-S", "-O", "modular.py",
                            "examples/cyclic.json", "--details"], cwd=ROOT,
                           capture_output=True, check=True, text=True)
        answer = json.loads(p.stdout)
        self.assertEqual({k: v for k, v in answer.items() if k != "details"},
                         decide(**fixture("cyclic")))
        self.assertFalse(answer["perfect"])
        self.assertEqual(answer["details"]["minor_A"]["absdet"], answer["s"])
        self.assertEqual(answer["details"]["minor_C"]["absdet"], answer["u"])
        self.assertIn(answer["modular_obstruction"]["counts"], answer["details"]["counts"])


@unittest.skipUnless(find_spec("sympy"), "Install requirements.txt for Decide4 comparisons")
class IntegralTests(unittest.TestCase):
    def compare_images(self, E, moduli):
        import sympy as sp
        from sympy.matrices.normalforms import hermite_normal_form as hnf
        from Decide4 import analyze as integral
        result = integral(E)
        n = len(E)
        for r in moduli:
            data = analyze(E, r)
            cols = sp.Matrix(data.counts).T if data.counts else sp.zeros(n, 0)
            # Equality of the two inverse images in Z^n, for every target.
            self.assertEqual(hnf(cols.row_join(r * sp.eye(n))),
                             hnf(result.O.row_join(r * sp.eye(n))))
            t = [(-1)**i * (7*i + 3) for i in range(n)]
            self.assertEqual(data.decision(t)["perfect"], result.decision(t, r)["perfect"])

    def test_all_examples_against_integral_solver(self):
        for name in NAMES:
            with self.subTest(name=name):
                self.compare_images(fixture(name)["questions"],
                                    [2, 3, 4, 6, 9, 10, 12, 25, 30, 2**88 + 6])

    def test_permutation_representatives(self):
        from scan_permutations import classes, support
        covered = 0
        for rep, weight in classes():
            with self.subTest(rep=rep):
                self.compare_images(support(rep), [2, 6, 9])
            covered += weight
        self.assertEqual(covered, 24 ** 4)

    def test_seeded_four_reader_tables(self):
        rng = random.Random(71937)
        for j in range(32):
            d = rng.randint(2, 5)
            perms = [rng.sample(range(d), d) for _ in range(4)]
            E = [[i]*4 for i in range(d)] + [list(row) for row in zip(*perms)]
            if j % 2:
                for q in E:
                    q[1] //= 2
            if j % 3 == 0:
                E.append(rng.choice(E)[:])
            if j % 5 == 0:
                E.append(["separate"]*4)
            rng.shuffle(E)
            with self.subTest(case=j):
                self.compare_images(E, [2, 6, 9, 20])


if __name__ == "__main__":
    unittest.main(verbosity=2)
