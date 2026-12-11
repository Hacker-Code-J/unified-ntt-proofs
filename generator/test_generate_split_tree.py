"""Generation, reference-execution, corruption, and freshness regressions."""

import copy
import hashlib
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import unittest

import generate_split_tree as generator


def small_profile(**changes):
    profile = {"schema_version": 1, "name": "example", "q": 17,
               "n": 8, "leaf_degree": 1, "generator": 3, "order": 16,
               "root_kind": "negacyclic", "radices": [2, 2, 2]}
    profile.update(changes)
    return profile


def divide_remainder(coefficients, degree, root, q):
    """Polynomial long division by the monic polynomial X^degree-root."""
    work = list(coefficients)
    for i in range(len(work) - 1, degree - 1, -1):
        coefficient = work[i]
        work[i] -= coefficient
        work[i - degree] += root * coefficient
    return [value % q for value in work[:degree]]


class SplitTreeGenerationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.profiles = json.loads(generator.PROFILES.read_text())
        cls.outputs = generator.render_all(cls.profiles)

    def test_output_hashes_match_published_manifest_and_inventory_is_complete(self):
        expected = generator.LAB / "manifests/split-tree.json"
        self.assertEqual(self.outputs["manifest.json"], expected.read_text())
        manifest = json.loads(self.outputs["manifest.json"])
        self.assertEqual(set(manifest["main_inventory"]),
                         {name for name in self.outputs if name.endswith(".ec")})
        self.assertEqual(set(manifest["generated_sha256"]),
                         set(self.outputs) - {"manifest.json"})
        for name, expected in manifest["generated_sha256"].items():
            actual = hashlib.sha256(self.outputs[name].encode()).hexdigest()
            self.assertEqual(actual, expected)
        for name, expected in manifest["source_sha256"].items():
            actual = hashlib.sha256((generator.LAB / name).read_bytes()).hexdigest()
            self.assertEqual(actual, expected)
        for profile, record in zip(self.profiles, manifest["profiles"]):
            tree = generator.build_tree(profile)
            self.assertEqual(json.loads(self.outputs[record["ir"]]), tree)
            self.assertEqual(record["factor_certificates"],
                             len(tree["nodes"]) - len(tree["leaves"]))
            self.assertEqual(record["path_certificates"], len(tree["leaves"]))
            self.assertIn("reference_component", self.outputs[record["reference"]])
            self.assertIn("reference_remainder_witness",
                          self.outputs[record["reference"]])
            self.assertIn("whole_tree_factorization", self.outputs[record["product"]])
            for node in tree["nodes"]:
                self.assertIn(f"lemma subtree_{node['id']}_correct",
                              self.outputs[record["product"]])

    def test_paths_use_actual_branch_degree_and_constant(self):
        for profile in self.profiles:
            tree = generator.build_tree(profile)
            q, d = profile["q"], profile["leaf_degree"]
            for k, leaf in enumerate(tree["leaves"]):
                gamma = tree["nodes"][leaf]["value"]
                blocks = profile["n"] // d
                for arity, half, root in generator.instructions(tree, k):
                    self.assertEqual(blocks, arity * half)
                    self.assertEqual(pow(gamma, half, q), root)
                    blocks = half
                self.assertEqual(blocks, 1)

    def test_each_factor_certificate_preserves_the_literal_root(self):
        for profile in self.profiles:
            tree = generator.build_tree(profile)
            stem = generator.identifier(profile["name"])
            text = generator.render_factors(tree, stem, [0])
            n, q = profile["n"], profile["q"]
            if profile["root_kind"] == "negacyclic":
                self.assertIn(f"(x^{n}+1) %% {q}", text)
                self.assertIn(f"binary_factor_mod {q} {n // 2} (-1)", text)
            else:
                self.assertIn(f"(x^{n}-x^{n // 2}+1) %% {q}", text)
                self.assertIn("trinomial_factor_mod", text)

    def test_rejects_wrong_root_leaf_order_arity_and_path(self):
        with self.assertRaises(ValueError):
            generator.render_all([small_profile(generator=2)])
        with self.assertRaises(ValueError):
            generator.render_all([small_profile(radices=[2, 3, 2])])
        tree = generator.build_tree(small_profile())
        bad = copy.deepcopy(tree)
        bad["leaves"][-2:] = reversed(bad["leaves"][-2:])
        with self.assertRaises(ValueError):
            generator.render_tree(bad)

        bad = copy.deepcopy(tree)
        bad["nodes"][-1]["value"] += 1
        with self.assertRaises(ValueError):
            generator.render_tree(bad)
        bad = copy.deepcopy(tree)
        bad["leaf_paths"][0][-1] = bad["leaf_paths"][1][-1]
        with self.assertRaises(ValueError):
            generator.render_tree(bad)

    def test_ternary_first_root_is_the_literal_negacyclic_polynomial(self):
        profile = small_profile(q=7, n=3, generator=3, order=6, radices=[3])
        tree = generator.build_tree(profile)
        stem = generator.identifier(profile["name"])
        text = generator.render_factors(tree, stem, [0])
        self.assertIn("(x^3+1) %% 7", text)
        self.assertIn("ternary_factor_mod 7 1 (-1)", text)

    def test_name_is_only_an_identifier(self):
        for original in self.profiles:
            renamed = dict(original, name="unregistered label / α ; require Evil.")
            left = generator.render_tree(generator.build_tree(original))
            right = generator.render_tree(generator.build_tree(renamed))
            old, new = (generator.identifier(profile["name"])
                        for profile in (original, renamed))
            self.assertNotEqual(old, new)
            for name, content in left.items():
                if name.endswith(".ec"):
                    self.assertEqual(content.replace(old, new),
                                     right[name.replace(old, new)])
        with self.assertRaisesRegex(ValueError, "unique"):
            generator.render_all([small_profile(), small_profile()])

    def test_data_only_profiles_vary_degree_radices_and_modulus(self):
        profiles = [
            small_profile(),
            small_profile(name="degree2", leaf_degree=2, radices=[2, 2]),
            small_profile(name="unsplit", leaf_degree=8, radices=[]),
            small_profile(name="ternary", q=7, n=3, generator=3, order=6, radices=[3]),
            small_profile(name="mixed", q=13, n=6, generator=2, order=12,
                          radices=[3, 2]),
            small_profile(name="trinomial", q=37, n=12, generator=2, order=36,
                          leaf_degree=2, root_kind="trinomial", radices=[2, 3]),
            small_profile(name="composite", q=25, n=2, generator=7, order=4,
                          radices=[2]),
        ]
        outputs = generator.render_all(profiles)
        self.assertEqual(len(json.loads(outputs["manifest.json"])["profiles"]),
                         len(profiles))
        rng = random.Random(1804)
        for profile in profiles + self.profiles:
            tree = generator.build_tree(profile)
            n, q, d = (profile[key] for key in ("n", "q", "leaf_degree"))
            vectors = [[0] * n, [1] + [0] * (n - 1),
                       [rng.randrange(-2 * q, 2 * q) for _ in range(n)]]
            for coefficients in vectors:
                expected = []
                for leaf in tree["leaves"]:
                    expected.extend(divide_remainder(coefficients, d,
                                                     tree["nodes"][leaf]["value"], q))
                self.assertEqual(generator.execute_reference(tree, coefficients),
                                 expected)

    def test_reference_checks_integer_input_length(self):
        tree = generator.build_tree(small_profile())
        for bad in ([0] * 7, [False] * 8, [1.0] * 8, tuple([0] * 8)):
            with self.assertRaises(ValueError):
                generator.execute_reference(tree, bad)

    def test_check_never_rewrites_missing_stale_or_extra_files(self):
        with tempfile.TemporaryDirectory(prefix="split-tree-generation-") as temp:
            output = Path(temp) / "output"
            profiles = Path(temp) / "profiles.json"
            profiles.write_text(json.dumps([small_profile()]))
            command = [sys.executable, str(generator.LAB / "generate_split_tree.py"),
                       "--profiles", str(profiles), "--output-dir", str(output)]
            missing = subprocess.run(command + ["--check"], capture_output=True)
            self.assertEqual(missing.returncode, 1)
            self.assertFalse(output.exists())
            made = subprocess.run(command, capture_output=True)
            self.assertEqual(made.returncode, 0, made.stderr)
            checked = subprocess.run(command + ["--check"], capture_output=True)
            self.assertEqual(checked.returncode, 0)
            stale = output / "SplitTree_exampleData.ec"
            stale.write_bytes(b"stale\n")
            before = {path.name: path.read_bytes() for path in output.iterdir()}
            checked = subprocess.run(command + ["--check"], capture_output=True)
            self.assertEqual(checked.returncode, 1)
            after = {path.name: path.read_bytes() for path in output.iterdir()}
            self.assertEqual(before, after)
            generator.generate([small_profile()], output)
            extra = output / "unexpected.ec"
            extra.write_text("untracked")
            with self.assertRaisesRegex(ValueError, "unexpected"):
                generator.generate([small_profile()], output, check=True)
            self.assertEqual(extra.read_text(), "untracked")


if __name__ == "__main__":
    unittest.main()
