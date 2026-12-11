"""Coordinate, stride, normalization and certificate inventory regressions."""
import copy
import hashlib
import json
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

import generate_source_refinement as generator
import generate_split_tree as split_tree


class SourceRefinementTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        root = Path(directory.name)
        profiles = json.loads(split_tree.PROFILES.read_text())
        split_tree.generate(profiles, root / "generated/split-tree")
        patch_root = patch.object(generator, "LAB", root)
        patch_root.start()
        cls.addClassCleanup(patch_root.stop)
        cls.cases = generator.load_cases()

    def test_complete_inventory_and_deterministic_bytes(self):
        outputs = generator.render_all(self.cases)
        expected = split_tree.LAB / "manifests/source-refinement.json"
        self.assertEqual(outputs["manifest.json"], expected.read_text())
        manifest = json.loads(outputs["manifest.json"])
        inventory = sorted(name for case in manifest["cases"]
                           for name in case["main_inventory"])
        self.assertEqual(manifest["main_inventory"], inventory)
        self.assertEqual(len(inventory), 34)
        self.assertEqual(set(inventory), set(outputs) - {"manifest.json"})
        for name, expected in manifest["generated_sha256"].items():
            self.assertEqual(hashlib.sha256(outputs[name].encode()).hexdigest(),
                             expected)

    def test_all_paths_have_native_geometry_and_complete_residue_coverage(self):
        edges = 0
        for case in self.cases:
            profile = case["source"]["profile"]
            n, d = profile["n"], profile["leaf_degree"]
            self.assertEqual(len(case["paths"]), n // d)
            covered = []
            for k, path in enumerate(case["paths"]):
                self.assertEqual(path[0]["parentbase"], 0)
                for previous, current in zip(path, path[1:]):
                    self.assertEqual(previous["childbase"], current["parentbase"])
                for edge in path:
                    edges += 1
                    self.assertEqual(edge["width"], d * edge["h"])
                    self.assertEqual(edge["parentbase"],
                                     edge["radix"] * edge["width"] * edge["b"])
                    self.assertEqual(edge["childbase"],
                                     edge["parentbase"] + edge["side"] * edge["width"])
                self.assertEqual(path[-1]["childbase"], d * k)
                covered.extend(d * k + r for r in range(d))
            self.assertEqual(covered, list(range(n)))
        self.assertEqual(edges, 6336)

    def test_shifted_tree_slice_is_rejected(self):
        raw = json.loads(generator.CASES.read_text())["cases"][0]
        prepared = copy.deepcopy(self.cases[0]["source"])
        prepared["tree"]["nodes"][prepared["tree"]["levels"][1][0]]["offset"] += 1
        with patch.object(generator.composition, "prepare_case", return_value=prepared):
            with self.assertRaisesRegex(ValueError, "coordinate|offset"):
                generator.prepare_case(raw)

    def test_frozen_reference_stride_mismatch_is_rejected(self):
        raw = next(c for c in json.loads(generator.CASES.read_text())["cases"]
                   if c["label"] == "MLKEM")
        original = generator.LAB / "generated/split-tree/SplitTree_MLKEMData.ec"
        with tempfile.TemporaryDirectory(prefix="refinement-reference-") as directory:
            lab = Path(directory)
            target = lab / "generated/split-tree/SplitTree_MLKEMData.ec"
            target.parent.mkdir(parents=True)
            text = original.read_text().replace("(2,64,1729)", "(2,128,1729)", 1)
            target.write_text(text)
            with patch.object(generator, "LAB", lab):
                with self.assertRaisesRegex(ValueError, "path instruction"):
                    generator.prepare_case(raw)

    def test_normalization_projects_seven_edges_to_actual_output(self):
        case = next(c for c in self.cases if c["label"] == "MLKEM")
        states = generator.path_states(case, 1)
        self.assertEqual(len(states), 8)
        self.assertIn("observe out", states[-1])
        self.assertTrue(states[-1].endswith(" 2"))
        adapter = generator.adapter_text(case)
        statement = adapter.split("lemma final_output_congr", 1)[1]
        statement = statement.split("proof.", 1)[0]
        self.assertIn("nth witness trace 7", statement)
        self.assertNotIn("nth witness trace 6", statement)
        leaf = generator.leaf_text(case, 1)
        self.assertIn("edge_output_congr", leaf)
        self.assertIn("observe out (2+r)", leaf)

    def test_witness_is_uniform_in_x_and_source_preconditions_are_retained(self):
        for case in self.cases:
            outputs, manifest = generator.render_case(case)
            text = outputs[manifest["final_theory"] + ".ec"]
            self.assertIn("exists corrections, forall x", text)
            self.assertNotIn("forall x, exists corrections", text)
            self.assertIn("lemma actual_source_remainder_total", text)
            self.assertIn("source_reference_result", text)
            self.assertIn(".actual_source_staged_total", text)
            if case["adapter_kind"] == "external_word":
                self.assertIn("rp=rp0 /\\ ap=ap0", text)

    def test_leaf_arithmetic_uses_closed_facts_before_rich_contracts(self):
        for case in self.cases:
            for k in (0, 1, len(case["paths"]) - 1):
                text = generator.leaf_text(case, k)
                self.assertNotRegex(text, r"first\s+\d+\s+done")
                self.assertNotIn("_ _ _", text)
                self.assertIn(".stride_positive", text)
                self.assertIn(f".leaf_index_{k}", text)
                self.assertIn("rewrite Hfst Hlst in H", text)
                self.assertNotIn("/final_state /slice /= Hfirst", text)

    def test_no_old_source_bridge_or_binding_is_imported(self):
        for case in self.cases:
            outputs, _ = generator.render_case(case)
            for name, text in outputs.items():
                for imported in re.findall(r"^require(?: import)? (.+)\.", text, re.M):
                    with self.subTest(name=name, imported=imported):
                        self.assertNotRegex(
                            imported, r"Bridge|Correctness|SourceBinding|Prior"
                        )

    def test_probe_registration_tracks_nonzero_leaf_chunk(self):
        case = copy.deepcopy(next(c for c in self.cases if c["label"] == "MLKEM"))
        case["chunk_size"] = 1
        outputs, entry = generator.render_case(case)
        self.assertTrue(entry["coordinate_probe"]["file"].endswith("Leaves0_1.ec"))
        self.assertTrue(entry["stride_probe"]["file"].endswith("Leaves1_2.ec"))
        for field in ("coordinate_probe", "stride_probe", "normalization_probe"):
            probe = entry[field]
            text = outputs[probe["file"]]
            statement = text.split("lemma " + probe["lemma"], 1)[1]
            statement = statement.split("proof.", 1)[0]
            self.assertEqual(statement.count(probe["old"]), 1)
            self.assertNotEqual(probe["old"], probe["new"])

    def test_labels_only_rename_generated_namespace(self):
        original = self.cases[0]
        renamed = copy.deepcopy(original)
        renamed["label"] = "UnrecognizedScheme"
        old_outputs, _ = generator.render_case(original)
        new_outputs, _ = generator.render_case(renamed)
        old_prefix = "SourceRefinement_" + original["label"]
        new_prefix = "SourceRefinement_" + renamed["label"]
        for name, text in old_outputs.items():
            new_name = name.replace(old_prefix, new_prefix)
            self.assertEqual(new_outputs[new_name].replace(new_prefix, old_prefix),
                             text)

    def test_freshness_gate_rejects_changed_extra_and_missing_files(self):
        with tempfile.TemporaryDirectory(prefix="refinement-output-") as directory:
            output = Path(directory)
            with self.assertRaises(ValueError):
                generator.generate(output, check=True)
            generator.generate(output)
            generator.generate(output, check=True)
            path = next(output.glob("*Adapter.ec"))
            original = path.read_text()
            path.write_text(original + "\n(* stale *)\n")
            with self.assertRaises(ValueError):
                generator.generate(output, check=True)
            self.assertTrue(path.read_text().endswith("(* stale *)\n"))
            path.write_text(original)
            extra = output / "Unexpected.ec"
            extra.write_text("require import AllCore.")
            with self.assertRaises(ValueError):
                generator.generate(output, check=True)
            extra.unlink()
            path.unlink()
            with self.assertRaises(ValueError):
                generator.generate(output, check=True)


if __name__ == "__main__":
    unittest.main()
