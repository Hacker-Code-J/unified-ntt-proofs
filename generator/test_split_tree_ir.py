"""Independent polynomial, ordering, schema, and tampering checks for the IR."""

import copy
import json
from pathlib import Path
import re
import unittest
from unittest.mock import patch

import split_tree_ir as ir

LAB = Path(__file__).resolve().parent


def small_profile(**changes):
    profile = {"schema_version": 1, "name": "arbitrary example", "q": 17,
               "n": 8, "leaf_degree": 1, "generator": 3, "order": 16,
               "root_kind": "negacyclic", "radices": [2, 2, 2]}
    profile.update(changes)
    return profile


def multiply(left, right, q):
    """Independent sparse coefficient multiplication, in ascending degree."""
    product = {}
    for i, a in left.items():
        for j, b in right.items():
            product[i + j] = (product.get(i + j, 0) + a * b) % q
    return {degree: coefficient for degree, coefficient in product.items()
            if coefficient}


def polynomial(node, q):
    if node["kind"] == "trinomial":
        return {node["degree"]: 1, node["degree"] // 2: q - 1, 0: 1}
    return {node["degree"]: 1, 0: -node["value"] % q}


class SplitTreeIRTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.profiles = json.loads((LAB / "split_tree_profiles.json").read_text())
        cls.trees = [ir.build_tree(profile) for profile in cls.profiles]

    def assert_bad_profile(self, profile, message=None):
        for check in (ir.profile_validate, ir.build_tree):
            with self.subTest(check=check.__name__):
                if message is None:
                    with self.assertRaises(ValueError):
                        check(profile)
                else:
                    with self.assertRaisesRegex(ValueError, message):
                        check(profile)

    def test_registered_counts_degrees_and_layout(self):
        self.assertEqual(len(self.profiles), 4)
        expected = [(511, 256, 1), (511, 256, 1), (255, 128, 2), (381, 192, 4)]
        for tree, (nodes, leaves, degree) in zip(self.trees, expected):
            with self.subTest(name=tree["profile"]["name"]):
                self.assertIsNone(ir.validate_tree(tree))
                self.assertEqual(len(tree["nodes"]), nodes)
                self.assertEqual(len(tree["edges"]), nodes - 1)
                self.assertEqual(len(tree["leaves"]), leaves)
                self.assertEqual([tree["nodes"][i]["degree"] for i in tree["leaves"]],
                                 [degree] * leaves)
                self.assertEqual([tree["nodes"][i]["offset"] for i in tree["leaves"]],
                                 list(range(0, tree["profile"]["n"], degree)))

    def test_json_round_trip_and_input_detachment(self):
        for tree in self.trees:
            round_trip = json.loads(json.dumps(tree))
            self.assertEqual(round_trip, tree)
            self.assertIsNone(ir.validate_tree(round_trip))
        profile = small_profile()
        validated = ir.profile_validate(profile)
        tree = ir.build_tree(profile)
        profile["radices"].clear()
        self.assertEqual(validated["radices"], [2, 2, 2])
        self.assertEqual(tree["profile"]["radices"], [2, 2, 2])

    def test_names_do_not_affect_computation(self):
        for profile, original in zip(self.profiles, self.trees):
            renamed = copy.deepcopy(profile)
            renamed["name"] = "unknown algorithm / arbitrary label"
            actual = ir.build_tree(renamed)
            actual["profile"]["name"] = profile["name"]
            self.assertEqual(actual, original)

    def test_known_leaf_order_from_existing_certificates(self):
        sources = [("HAETAEEvaluationPoints.ec", "evaluation_point"),
                   ("MLDSAEvaluationPoints.ec", "evaluation_point"),
                   ("MLKEMResiduePoints.ec", "residue_point"),
                   ("NTRUMixedResiduePoints.ec", "leaf_point")]
        for tree, (filename, function) in zip(self.trees, sources):
            text = (LAB / "generated" / filename).read_text()
            pattern = (rf"lemma {function}_value_(\d+)\s*:\s*"
                       rf"{function}\s+(\d+)\s*=\s*(\d+)\.")
            values = [(int(i), int(j), int(value))
                      for i, j, value in re.findall(pattern, text)]
            count = len(tree["leaves"])
            self.assertEqual([(i, j) for i, j, _ in values],
                             [(i, i) for i in range(count)])
            self.assertEqual([tree["nodes"][i]["value"] for i in tree["leaves"]],
                             [value for _, _, value in values])

    def test_independent_closed_form_leaf_exponents(self):
        for tree in self.trees[:3]:
            bits = len(tree["profile"]["radices"])
            expected = [2 * int(f"{k:0{bits}b}"[::-1], 2) + 1
                        for k in range(1 << bits)]
            self.assertEqual([tree["nodes"][i]["exponent"] for i in tree["leaves"]],
                             expected)
        tree = self.trees[3]
        base = [1, 7, 13, 5, 11, 17]
        expected = [base[k // 32] + 18 * int(f"{k % 32:05b}"[::-1], 2)
                    for k in range(192)]
        self.assertEqual([tree["nodes"][i]["exponent"] for i in tree["leaves"]],
                         expected)

    def test_independent_local_and_whole_polynomial_products(self):
        for tree in self.trees:
            q = tree["profile"]["q"]
            children = {}
            for edge in tree["edges"]:
                children.setdefault(edge["parent"], []).append(edge["child"])
            for parent_id, child_ids in children.items():
                product = {0: 1}
                for child_id in child_ids:
                    child_poly = polynomial(tree["nodes"][child_id], q)
                    product = multiply(product, child_poly, q)
                self.assertEqual(product, polynomial(tree["nodes"][parent_id], q))
            product = {0: 1}
            for leaf_id in tree["leaves"]:
                product = multiply(product, polynomial(tree["nodes"][leaf_id], q), q)
            self.assertEqual(product, polynomial(tree["nodes"][0], q))

    def test_validator_does_not_rebuild_tree(self):
        error = AssertionError("must not rebuild")
        with patch.object(ir, "build_tree", side_effect=error):
            for tree in self.trees:
                self.assertIsNone(ir.validate_tree(copy.deepcopy(tree)))

    def test_varied_small_profiles_need_no_algorithm_registration(self):
        profiles = [small_profile(), small_profile(n=8, leaf_degree=2, radices=[2, 2]),
                    small_profile(n=8, leaf_degree=8, radices=[]),
                    small_profile(q=7, n=3, generator=3, order=6, radices=[3]),
                    small_profile(q=13, n=6, generator=2, order=12, radices=[3, 2]),
                    small_profile(q=13, n=6, generator=2, order=12, radices=[2, 3]),
                    small_profile(q=7, n=2, generator=3, order=6,
                                  root_kind="trinomial", radices=[2]),
                    small_profile(q=37, n=12, generator=2, order=36, leaf_degree=2,
                                  root_kind="trinomial", radices=[2, 3]),
                    small_profile(q=25, n=2, generator=7, order=4, radices=[2])]
        for profile in profiles:
            with self.subTest(profile=profile):
                tree = ir.build_tree(profile)
                self.assertIsNone(ir.validate_tree(tree))
                q = profile["q"]
                product = {0: 1}
                for leaf in tree["leaves"]:
                    product = multiply(product, polynomial(tree["nodes"][leaf], q), q)
                self.assertEqual(product, polynomial(tree["nodes"][0], q))

    def test_profile_requires_exact_schema_and_json_types(self):
        profile = small_profile()
        for field in profile:
            bad = copy.deepcopy(profile)
            del bad[field]
            with self.subTest(missing=field):
                self.assert_bad_profile(bad)
        bad = dict(profile, extension=1)
        self.assert_bad_profile(bad)
        for bad in (None, [], "profile", tuple(profile.items())):
            self.assert_bad_profile(bad)
        for field in ("schema_version", "q", "n", "leaf_degree", "generator", "order"):
            for value in (True, False, 1.0, "1", None):
                with self.subTest(field=field, value=value):
                    self.assert_bad_profile(dict(profile, **{field: value}))
        for value in (None, "222", (2, 2, 2), [True, 2, 2], [2.0, 2, 2]):
            self.assert_bad_profile(dict(profile, radices=value))
        for value in (None, True, "", "x" * (ir.MAX_NAME_LENGTH + 1)):
            self.assert_bad_profile(dict(profile, name=value))

    def test_bad_numeric_bounds_and_root_parameters(self):
        profile = small_profile()
        for field, values in {
            "schema_version": [0, 2], "q": [-1, 0, 1], "n": [-1, 0],
            "leaf_degree": [-1, 0, 3, 16], "generator": [-1, 0, 17, 18],
            "order": [-1, 0, 15], "root_kind": ["binomial", "", True, None],
        }.items():
            for value in values:
                with self.subTest(field=field, value=value):
                    self.assert_bad_profile(dict(profile, **{field: value}))
        self.assert_bad_profile(dict(profile, generator=1),
                                "exact multiplicative order")
        self.assert_bad_profile(dict(profile, order=32), "exact multiplicative order")
        self.assert_bad_profile(dict(profile, order=8), "supplied period")
        self.assert_bad_profile(small_profile(q=7, n=3, generator=2, order=3,
                                             radices=[3]), "even order")

    def test_wrong_degree_nondivisible_and_wrong_terminal_schedules(self):
        for radices in ([3, 2], [2, 2], [2, 2, 2, 2], [4, 2], [1, 2], []):
            with self.subTest(radices=radices):
                self.assert_bad_profile(small_profile(radices=radices))
        self.assert_bad_profile(small_profile(q=7, n=6, leaf_degree=1, generator=3,
                                             order=6, radices=[2, 3]),
                                "exponent division is not exact")

    def test_trinomial_root_preconditions(self):
        for changes in ({"root_kind": "trinomial"},
                        {"q": 7, "n": 3, "generator": 3, "order": 6,
                         "radices": [3], "root_kind": "trinomial"},
                        {"q": 7, "n": 6, "generator": 3, "order": 6,
                         "radices": [3, 2], "root_kind": "trinomial"},
                        {"q": 7, "n": 2, "leaf_degree": 2, "generator": 3,
                         "order": 6, "radices": [], "root_kind": "trinomial"}):
            self.assert_bad_profile(small_profile(**changes))

    def test_composite_modulus_powers_do_not_imply_factorization(self):
        # All three children cube to -1; their sum is 6 rather than 0 modulo 9.
        values = [pow(2, e, 9) for e in (1, 3, 5)]
        self.assertEqual([pow(value, 3, 9) for value in values], [8, 8, 8])
        self.assertEqual(sum(values) % 9, 6)
        self.assertNotEqual(multiply(multiply({1: 1, 0: -values[0] % 9},
                                             {1: 1, 0: -values[1] % 9}, 9),
                                    {1: 1, 0: -values[2] % 9}, 9), {3: 1, 0: 1})
        self.assert_bad_profile(small_profile(q=9, n=3, generator=2, order=6,
                                             radices=[3]),
                                "coefficient factor identity")

    def test_resource_limits_are_checked_before_expansion(self):
        for changes in ({"n": ir.MAX_N + 1}, {"order": ir.MAX_ORDER + 1},
                        {"q": 1 << ir.MAX_INTEGER_BITS},
                        {"radices": [2] * (ir.MAX_LEVELS + 1)}):
            with self.subTest(changes=changes):
                self.assert_bad_profile(small_profile(**changes), "resource limit")
        profile = small_profile(n=ir.MAX_N, leaf_degree=ir.MAX_N // 8)
        self.assertEqual(len(ir.build_tree(profile)["leaves"]), 8)
        with patch.object(ir, "MAX_NODES", 14):
            self.assert_bad_profile(small_profile(), "node resource limit")

    def test_tree_schema_and_array_lengths_are_strict(self):
        original = ir.build_tree(small_profile())
        for field in original:
            bad = copy.deepcopy(original)
            del bad[field]
            with self.subTest(missing=field), self.assertRaises(ValueError):
                ir.validate_tree(bad)
        for field in ("nodes", "edges", "levels", "leaves", "leaf_paths"):
            for replacement in (None, (), [], original[field][:-1],
                                original[field] + [original[field][0]]):
                bad = copy.deepcopy(original)
                bad[field] = replacement
                with self.subTest(field=field), self.assertRaises(ValueError):
                    ir.validate_tree(bad)
        for field, value in (("schema_version", True), ("schema_version", 2),
                             ("profile", None), ("extension", 1)):
            bad = copy.deepcopy(original)
            bad[field] = value
            with self.assertRaises(ValueError):
                ir.validate_tree(bad)

    def test_node_schema_types_and_values_are_strict(self):
        original = ir.build_tree(small_profile())
        mutations = [("id", True), ("id", 1), ("level", True), ("level", 0),
                     ("degree", True), ("degree", 2), ("offset", True),
                     ("offset", 1), ("parent", True), ("parent", 7),
                     ("child_index", True), ("child_index", 1),
                     ("kind", True), ("kind", "trinomial"),
                     ("exponent", True), ("exponent", -1), ("exponent", 16),
                     ("value", True), ("value", 0), ("extension", 1)]
        for field, value in mutations:
            bad = copy.deepcopy(original)
            bad["nodes"][7][field] = value
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                ir.validate_tree(bad)
        bad = copy.deepcopy(original)
        del bad["nodes"][7]["id"]
        with self.assertRaises(ValueError):
            ir.validate_tree(bad)

    def test_root_representation_cannot_change(self):
        for original in (self.trees[0], self.trees[3]):
            for field, value in (("parent", 0), ("child_index", 0),
                                 ("degree", 1), ("offset", 1), ("exponent", True),
                                 ("value", True), ("kind", "invalid")):
                bad = copy.deepcopy(original)
                bad["nodes"][0][field] = value
                with self.subTest(field=field), self.assertRaises(ValueError):
                    ir.validate_tree(bad)

    def test_missing_duplicate_reordered_nodes_and_layout_are_rejected(self):
        original = ir.build_tree(small_profile())
        mutations = [lambda t: t["nodes"].pop(),
                     lambda t: t["nodes"].append(copy.deepcopy(t["nodes"][-1])),
                     lambda t: t["nodes"].__setitem__(2, copy.deepcopy(t["nodes"][1])),
                     lambda t: t["nodes"].__setitem__(
                         slice(1, 3), t["nodes"][1:3][::-1]),
                     lambda t: t["levels"][1].reverse(),
                     lambda t: t["levels"][1].__setitem__(1, 1),
                     lambda t: t["nodes"][8].__setitem__("offset", 0),
                     lambda t: t["nodes"][8].__setitem__("offset", 2),
                     lambda t: t["nodes"][3].__setitem__("parent", 7)]
        for mutation in mutations:
            bad = copy.deepcopy(original)
            mutation(bad)
            with self.assertRaises(ValueError):
                ir.validate_tree(bad)

    def test_child_value_swap_is_rejected_even_with_matching_powers(self):
        bad = ir.build_tree(small_profile())
        for field in ("exponent", "value"):
            bad["nodes"][1][field], bad["nodes"][2][field] = (
                bad["nodes"][2][field], bad["nodes"][1][field])
        self.assertEqual(pow(bad["nodes"][1]["value"], 2, 17), 16)
        self.assertEqual(pow(bad["nodes"][2]["value"], 2, 17), 16)
        with self.assertRaisesRegex(ValueError, "exponent relation"):
            ir.validate_tree(bad)

    def test_edge_schema_bools_duplicates_cycles_and_order(self):
        original = ir.build_tree(small_profile())
        for field, value in (("parent", True), ("child", True), ("child_index", False),
                             ("parent", 1), ("child", 0), ("child_index", 1),
                             ("extension", 1)):
            bad = copy.deepcopy(original)
            bad["edges"][0][field] = value
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                ir.validate_tree(bad)
        for mutation in (lambda t: t["edges"].reverse(),
                         lambda t: t["edges"].__setitem__(1, dict(t["edges"][0])),
                         lambda t: t["edges"][0].pop("parent")):
            bad = copy.deepcopy(original)
            mutation(bad)
            with self.assertRaises(ValueError):
                ir.validate_tree(bad)

    def test_leaf_membership_and_complete_paths_are_checked(self):
        original = ir.build_tree(small_profile())
        mutations = [lambda t: t["leaves"].reverse(),
                     lambda t: t["leaves"].__setitem__(1, t["leaves"][0]),
                     lambda t: t["leaves"].__setitem__(0, True),
                     lambda t: t["leaf_paths"][0].__setitem__(0, False),
                     lambda t: t["leaf_paths"][0].__setitem__(1, 2),
                     lambda t: t["leaf_paths"][0].__setitem__(2, 1),
                     lambda t: t["leaf_paths"][0].__setitem__(-1, 8),
                     lambda t: t["leaf_paths"][0].pop(),
                     lambda t: t["leaf_paths"].reverse(),
                     lambda t: t["levels"][0].__setitem__(0, False)]
        for mutation in mutations:
            bad = copy.deepcopy(original)
            mutation(bad)
            with self.assertRaises(ValueError):
                ir.validate_tree(bad)


if __name__ == "__main__":
    unittest.main()
