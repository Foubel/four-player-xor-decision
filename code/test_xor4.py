"""Deterministic four-reader audit of lattices, certificates and challenge cases."""
from __future__ import annotations

from copy import deepcopy
from itertools import combinations, permutations, product
import json
from math import lcm
from pathlib import Path
import random
import subprocess
import sys
import unittest

import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form as hnf

from Decide4 import analyze, decide, kernel, networks
from Magnus import Jets, reseaux
from verify import load_json, read_instance, verify

ROOT = Path(__file__).resolve().parent
EXAMPLES = ROOT / "examples"
NAMES = ("klein", "cyclic", "duplicates", "isolated", "mixed",
         "phase_extension", "ternary_extension")


def fixture(name):
    return load_json(EXAMPLES / f"{name}.json")


def matrix(n, columns):
    return sp.Matrix(columns).T if columns else sp.zeros(n, 0)


def in_span_mod_2(rows, col):
    """Separate binary elimination. The Klein instance fools this weaker test."""
    def bits(v):
        return sum((int(a) & 1) << i for i, a in enumerate(v))

    pivots = {}
    for value in map(bits, rows):
        while value:
            i = value.bit_length() - 1
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
    value = bits(col)
    while value:
        i = value.bit_length() - 1
        if i not in pivots:
            return False
        value ^= pivots[i]
    return True


class FourReaderTests(unittest.TestCase):
    def assert_lattices(self, result, K, O):
        self.assertEqual(hnf(result.K), hnf(K))
        self.assertEqual(hnf(result.O), hnf(O))

    def assert_jets(self, E, result, order=2, base=0):
        for j, cols in enumerate(reseaux(E, order, base=base), 1):
            expected = result.K if j == 1 else result.O
            self.assertEqual(hnf(matrix(len(E), cols)), hnf(expected),
                             f"Magnus lattice mismatch at degree {j}, base {base}.")

    def proof_check(self, E, result, target=None, mod=2):
        if target is None:
            target = [1] + [0] * (len(E) - 1)
        data = {"questions": E, "targets": target, "mod": mod}
        proof = result.certificate(target, mod)
        answer = verify(data, json.loads(json.dumps(proof)))
        self.assertEqual(answer, result.decision(target, mod))
        # Replay every compressed relation using noncommutative integer jets.
        jets = Jets(E, 2, base=result.base)
        for h, z, u in zip(proof["H_columns"], proof["correction_columns"],
                           answer["O_basis"], strict=True):
            exponents, images = jets.corrected(proof["K_columns"], h, z)
            self.assertEqual(list(exponents), u)
            self.assertFalse(any(images))
        return proof

    def test_examples_and_saved_certificates(self):
        expected = {
            "klein": (1, 2, False, True),
            "cyclic": (1, 1, False, False),
            "duplicates": (1, 1, False, False),
            "isolated": (1, 2, False, True),
            "mixed": (2, 2, False, False),
            "phase_extension": (0, 1, True, True),
            "ternary_extension": (0, 1, True, True),
        }
        for name in NAMES:
            with self.subTest(name=name):
                data = fixture(name)
                E, t, r = read_instance(data)
                answer = verify(data, load_json(EXAMPLES / f"{name}.proof.json"))
                self.assertEqual((answer["K_rank"], answer["K_over_O_size"],
                                  answer["scalar_phase_factorization"], answer["perfect"]),
                                 expected[name])
                unpointed = analyze(E)
                pointed = analyze(E, 0)
                self.assertEqual(answer, unpointed.decision(t, r))
                self.assert_lattices(pointed, unpointed.K, unpointed.O)
                self.proof_check(E, unpointed, t, r)
                self.proof_check(E, pointed, t, r)
                self.assert_jets(E, unpointed)

    def test_rank_zero_and_empty_ordered_pairs(self):
        for E in ([[0] * 4], [[i, i, 0, "x"] for i in range(5)]):
            for base in (None, 0):
                result = analyze(E, base)
                proof = self.proof_check(E, result, [-7] * len(E), 3)
                self.assertEqual(result.K.shape, (len(E), 0))
                self.assertTrue(proof["claim"]["perfect"])
                self.assertTrue(proof["claim"]["scalar_phase_factorization"])
        self.assertEqual(kernel(sp.zeros(0, 3)), sp.eye(3))
        self.assertEqual(kernel(sp.zeros(4, 0)).shape, (0, 0))
        self.assertEqual(kernel(sp.zeros(4, 3)), sp.eye(3))

    def test_copies_are_distinct_columns(self):
        E = [(42, 0, "0", "a")] * 5
        K, O = networks(E)
        self.assertEqual(K.cols, 4)
        self.assertEqual(hnf(O), hnf(K))
        self.assertTrue(decide(E, [1, -3, 5, 1, 9], 4)["perfect"])
        bad = decide(E, [1, 1, 1, 1, 2], 4)
        self.assertFalse(bad["perfect"])
        self.assertEqual(sum(bad["obstruction"]), 0)
        E = fixture("mixed")["questions"]
        result = analyze(E)
        proof = self.proof_check(E, result, [0] * 8 + [1])
        self.assertEqual(proof["H_columns"], [[1, 1], [0, 2]])
        self.assertFalse(proof["claim"]["perfect"])
        # Equal residues on the copies preserve the Klein obstruction.
        answer = result.decision([0, 1] + [0] * 5 + [4, -4], 2)
        self.assertTrue(answer["perfect"])
        self.assertFalse(answer["scalar_phase_factorization"])
        self.assertEqual(answer["K_over_O_size"], 2)

    def test_constant_readers_and_mixed_label_types(self):
        E = [[a, b, "fixed", -1] for a, b in product((1, "1"), repeat=2)]
        result = analyze(E)
        self.assertEqual(result.K.cols, 1)
        self.assertFalse(result.decision([0, 0, 0, 1])["perfect"])
        self.proof_check(E, result)
        self.assert_jets(E, result, 3, base=None)
        self.assert_jets(E, result, 3, base=2)

    def test_klein_torsion_needs_integral_corrections(self):
        E = fixture("klein")["questions"]
        result = analyze(E)
        u = [1] * 4 + [-1] * 4
        self.assert_lattices(result, sp.Matrix(u), 2 * sp.Matrix(u))
        proof = self.proof_check(E, result)
        self.assertEqual(proof["denominator"] % 4, 0)
        # Rebuild the unpointed area directly from ordered signed occurrences.
        def B(a, b):
            return [int(E[a][i] == x and E[b][i] == y)
                    for i in range(4) for x, y in combinations(range(4), 2)]

        C, area = [], [0] * 24
        for a, b in combinations(range(8), 2):
            forward, backward = B(a, b), B(b, a)
            C.append([x - y for x, y in zip(forward, backward, strict=True)])
            for j, v in enumerate(forward):
                area[j] += u[a] * u[b] * v
        self.assertTrue(in_span_mod_2(C, area))
        self.assertEqual(sp.Matrix(C).rank(), sp.Matrix(C + [area]).rank())
        self.assertFalse(result.decision([1] + [0] * 7)["scalar_phase_factorization"])
        for base in (None, 0):
            self.assert_jets(E, result, 3, base)

    def test_explicit_mod_four_witness_for_every_order(self):
        # This hand-sized detector does not depend on either solver.
        E = fixture("klein")["questions"]
        beta = {(1, 2): 1, (1, 3): -1, (2, 3): 1}
        B = [[sum(beta.get((x, y), 0) for x, y in zip(a, b, strict=True)) % 4
              for b in E] for a in E]
        self.assertTrue(all(B[i][i] == 0 for i in range(8)))
        self.assertTrue(all(B[i][j] == B[j][i] for i, j in combinations(range(8), 2)))
        signs = [1] * 4 + [-1] * 4
        signed = [[signs[i] * signs[j] * B[i][j] for j in range(8)] for i in range(8)]
        residues = {sum(signed[i][j] for i, j in combinations(order, 2)) % 4
                    for order in permutations(range(8))}
        self.assertEqual(residues, {2})

    def test_nine_columns_lattice_and_mixed_commutator(self):
        E = fixture("isolated")["questions"]
        result = analyze(E)
        u = [1] * 4 + [-1] * 4 + [0]
        self.assert_lattices(result, sp.Matrix(u), 2 * sp.Matrix(u))
        self.assertTrue(result.decision([0] * 8 + [1], 17)["perfect"])
        self.assert_jets(E, result, 3, base=0)
        self.assert_jets(E, result, 2, base=8)
        # x=[w,r] from Section 3. It has no coefficients of degrees 1 or 2.
        jets = Jets(E, 3, base=0)
        w = jets.ordered(u)
        x = jets.bracket(w, jets.X[8])
        self.assertEqual(x[0], (0,) * 9)
        self.assertEqual({len(key) for jet in x[1] for key in jet}, {3})
        self.assertTrue(any(x[1]))

    def test_two_disjoint_torsion_components(self):
        E = fixture("klein")["questions"]
        E = E + [[x + 4 for x in row] for row in E]
        result = analyze(E)
        u = [1] * 4 + [-1] * 4
        expected = matrix(16, [u + [0] * 8, [0] * 8 + u])
        self.assert_lattices(result, expected, 2 * expected)
        proof = self.proof_check(E, result, [1] + [0] * 7 + [1] + [0] * 7)
        self.assertEqual(proof["claim"]["K_over_O_size"], 4)
        self.assertEqual(len(proof["weights"]), 2)
        self.assert_jets(E, result, 2)

    def test_modulus_extensions_and_scalar_phases(self):
        for name in ("klein", "cyclic"):
            E = fixture(name)["questions"]
            result = analyze(E)
            scale = 2 if name == "klein" else 1
            for r in list(range(2, 15)) + [25, 30, 2 ** 80 + 6, 2 ** 89 - 1]:
                for a in {-4 * r - 1, -r, 0, 1, r // 2, r, 2 * r + 1}:
                    t = [a] + [0] * 7
                    expected = result.decision(t, r)
                    self.assertEqual(expected["perfect"], (scale * a) % r == 0)
                    self.assertEqual(expected["scalar_phase_factorization"], a % r == 0)
                    for multiplier in (2, 3, 10):
                        extended = [multiplier * x + (i - 3) * r * multiplier
                                    for i, x in enumerate(t)]
                        self.assertEqual(result.decision(extended, multiplier * r), expected)
        # A scalar target obtained by summing arbitrary one-letter contributions.
        E = fixture("klein")["questions"]
        t = [sum((i + 2) * x * x for i, x in enumerate(e)) for e in E]
        self.assertTrue(decide(E, t, 35)["scalar_phase_factorization"])
        self.proof_check(E, analyze(E), t, 35)

    def test_local_phases_can_require_larger_roots(self):
        E = fixture("phase_extension")["questions"]
        result = analyze(E)
        # Every question occurs an even number of times, but the four signs
        # multiply to -1. Local signs are impossible. Fourth roots suffice.
        self.assertTrue(all(row.count(x) % 2 == 0 for row in zip(*E) for x in set(row)))
        for r in (2, 4, 6, 8, 10, 12, 14, 30, 2 ** 80 + 2):
            target = [0, r // 2, r // 2, r // 2]
            proof = self.proof_check(E, result, target, r)
            self.assertEqual(proof["scalar_lift"]["modulus"], lcm(r, 4))
            self.assertTrue(proof["claim"]["scalar_phase_factorization"])
        E = fixture("ternary_extension")["questions"]
        result = analyze(E)
        # After subtracting the first equation, each binary difference occurs
        # three times. The right sides sum to one, so roots of order 2r cannot
        # suffice when r is divisible by three.
        for r in (3, 6, 9, 12, 15, 27):
            proof = self.proof_check(E, result, [0, 1, 0, 0, 0], r)
            self.assertEqual(proof["scalar_lift"]["modulus"], 3 * r)

    def test_exhaustive_scan_orbit_accounting(self):
        from scan_permutations import classes, components, run, support
        family = list(classes())
        self.assertEqual(len(family), 62)
        self.assertEqual(sum(weight for _, weight in family), 24 ** 4)
        self.assertEqual(sum(components(support(rep)) == 1 and len(set(rep)) == 4
                             for rep, _ in family), 31)
        summary = load_json(EXAMPLES / "permutation-summary.json")
        self.assertEqual(json.loads(json.dumps(run())), summary)
        self.assertEqual(summary["ordered_tables_by_index"], {"1": 331632, "2": 144})
        self.assertEqual(summary["classes"], len(family))

    def test_all_bases_and_reader_permutations(self):
        data = fixture("isolated")
        E, t, r = read_instance(data)
        full = analyze(E)
        for base in range(len(E)):
            result = analyze(E, base)
            self.assert_lattices(result, full.K, full.O)
            self.proof_check(E, result, t, r)
        rng = random.Random(741)
        for player_order in permutations(range(4)):
            order = list(range(len(E)))
            rng.shuffle(order)
            new = [[(str(E[i][j]) if j % 2 else -3 * E[i][j] - 1)
                    for j in player_order] for i in order]
            result = analyze(new, 0)
            inverse = [order.index(i) for i in range(len(E))]
            self.assertEqual(hnf(result.K[inverse, :]), hnf(full.K))
            self.assertEqual(hnf(result.O[inverse, :]), hnf(full.O))
            self.assertTrue(result.decision([t[i] for i in order], r)["perfect"])

    def test_contraction_preserves_labels(self):
        before = [[0, 0, 0, 0], [1, 1, 1, 0], [0, 0, 0, 1], [1, 1, 1, 1]]
        after = [[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 1]]
        quotient = sp.Matrix([[1, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
        first, second = analyze(before), analyze(after)
        self.assert_lattices(second, quotient * first.K, quotient * first.O)
        self.assertEqual(first.K.cols, 1)
        self.assertEqual(analyze(after[:2]).K.cols, 0)
        self.assert_jets(before, first, 3, base=0)
        self.assert_jets(after, second, 3, base=0)

    def test_random_permutations_mergers_and_duplicates(self):
        # Matched positive and negative margins force nontrivial test lattices.
        rng = random.Random(812704)
        for iteration in range(32):
            n = rng.randint(2, 5)
            perms = [rng.sample(range(n), n) for _ in range(4)]
            E = [[i] * 4 for i in range(n)] + [list(row) for row in zip(*perms)]
            if iteration % 2 == 0:
                role = rng.randrange(4)
                for row in E:
                    row[role] //= 2
            if iteration % 3 == 0:
                E.append(E[rng.randrange(len(E))][:])
            if iteration % 5 == 0:
                E.append(["isolated"] * 4)
            rng.shuffle(E)
            with self.subTest(iteration=iteration, size=len(E)):
                full = analyze(E)
                chosen = rng.randrange(len(E))
                pointed = analyze(E, chosen)
                self.assert_lattices(pointed, full.K, full.O)
                self.assertGreaterEqual(full.K.cols, 1)
                self.assert_jets(E, full, 2)
                if iteration % 8 == 0:
                    self.assert_jets(E, full, 3, base=chosen)
                target = [rng.randrange(-11, 12) for _ in E]
                mod = rng.randrange(2, 13)
                proof = self.proof_check(E, full, target, mod)
                expected = proof["claim"]
                other = self.proof_check(E, pointed, target, mod)["claim"]
                for key in ("K_rank", "K_over_O_size", "scalar_phase_factorization", "perfect"):
                    self.assertEqual(expected[key], other[key])

    def test_bad_instances_and_bases(self):
        good = fixture("klein")
        for arity in (0, 1, 2, 3, 5, 6, 8):
            E = [[0] * arity]
            with self.assertRaises(ValueError):
                decide(E, [0])
            with self.assertRaises(ValueError):
                list(reseaux(E))
        for E in ([], [0], [[0] * 4, [1] * 3], [[False] * 4], [[None] * 4],
                  [[{}] * 4], [[0.0] * 4], ["1234"]):
            with self.assertRaises(ValueError):
                networks(E)
        for mod in (0, 1, -2, False, 2.0, "4"):
            with self.assertRaises(ValueError):
                decide(good["questions"], good["targets"], mod)
        for target in ([0], [False] * 8, ["0"] * 8, [1.5] * 8):
            with self.assertRaises(ValueError):
                decide(good["questions"], target)
        for base in (-1, 8, True, 0.0):
            with self.assertRaises(ValueError):
                networks(good["questions"], base)
        for order in (-1, 0, 4, True):
            with self.assertRaises(ValueError):
                list(reseaux(good["questions"], order))

    def test_certificate_tampering(self):
        data = fixture("klein")
        proof = load_json(EXAMPLES / "klein.proof.json")
        changes = [
            ("K_columns", 0, 0), ("K_left_inverse", 0, 0),
            ("H_columns", 0, 0), ("correction_columns", 0, 0), ("weights", 0, 0),
        ]
        for key, i, j in changes:
            altered = deepcopy(proof)
            altered[key][i][j] += 1
            with self.subTest(key=key), self.assertRaises(ValueError):
                verify(data, altered)
        for field, new in (("base", False), ("denominator", 3), ("weights", []),
                           ("format", "unknown"), ("K_left_inverse", [[]])):
            with self.subTest(field=field), self.assertRaises(ValueError):
                verify(data, {**proof, field: new})
        altered = deepcopy(proof)
        altered["claim"]["perfect"] = 1
        with self.assertRaises(ValueError):
            verify(data, altered)
        with self.assertRaises(ValueError):
            verify({**data, "mod": 3}, proof)
        with self.assertRaises(ValueError):
            verify(fixture("cyclic"), proof)
        corrupted = load_json(EXAMPLES / "mixed.proof.json")
        corrupted["claim"]["obstruction"][0] += 1
        with self.assertRaises(ValueError):
            verify(fixture("mixed"), corrupted)
        scalar = load_json(EXAMPLES / "phase_extension.proof.json")
        scalar["scalar_lift"]["letter_exponents"][0] ^= 1
        with self.assertRaises(ValueError):
            verify(fixture("phase_extension"), scalar)

    def test_stdlib_verifier_and_cli(self):
        good = subprocess.run(
            [sys.executable, "-B", "-S", "verify.py", "examples/klein.json",
             "examples/klein.proof.json"], cwd=ROOT, capture_output=True, check=True, text=True)
        self.assertTrue(json.loads(good.stdout)["verified"])
        bad = subprocess.run(
            [sys.executable, "-B", "-S", "-O", "verify.py", "examples/cyclic.json",
             "examples/klein.proof.json"], cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(bad.returncode, 2)
        checked = subprocess.run(
            [sys.executable, "-B", "Decide4.py", "examples/isolated.json", "--base", "8",
             "--check"], cwd=ROOT, capture_output=True, check=True, text=True)
        self.assertEqual(json.loads(checked.stdout)["K_over_O_size"], 2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
