"""Geometry, root ordering, interface typing and freshness controls for M13."""
import copy
import hashlib
import json
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

import generate_source_composition as generator


class SourceCompositionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = generator.load_cases()

    def altered_metadata(self, case, change):
        directory = tempfile.TemporaryDirectory(prefix="source-composition-meta-")
        self.addCleanup(directory.cleanup)
        original = generator.data_file(case["adapter"]["metadata_path"])
        data = json.loads(original.read_text())
        change(data)
        path = Path(directory.name) / "meta.json"
        path.write_text(json.dumps(data))
        modified = copy.deepcopy(case)
        modified["adapter"]["metadata_sha256"] = hashlib.sha256(
            path.read_bytes()
        ).hexdigest()
        return modified, path

    def test_outputs_are_reproducible_and_manifest_binds_every_file(self):
        outputs = generator.render_all(self.cases)
        expected = generator.LAB / "manifests/source-composition.json"
        self.assertEqual(outputs["manifest.json"], expected.read_text())
        manifest = json.loads(outputs["manifest.json"])
        self.assertEqual(len(manifest["main_inventory"]), 4)
        self.assertEqual(set(manifest["generated_sha256"]),
                         set(outputs) - {"manifest.json"})
        for name, digest in manifest["generated_sha256"].items():
            self.assertEqual(hashlib.sha256(outputs[name].encode()).hexdigest(), digest)

    def test_labels_do_not_select_renderer_logic(self):
        for case in self.cases:
            renamed = copy.deepcopy(case)
            renamed["label"] = "UnrecognizedAlgorithmLabel"
            with self.subTest(case=case["label"]):
                original = generator.render_case(case)
                new = generator.render_case(renamed)
                self.assertEqual(original[f"SourceComposition_{case['label']}.ec"],
                                 new["SourceComposition_UnrecognizedAlgorithmLabel.ec"])

    def test_native_width_keeps_degree_two_and_four_scaling(self):
        by_label = {c["label"]: generator.prepare_case(c) for c in self.cases}
        self.assertEqual([s["width"] for s in by_label["MLKEM"]["stages"]],
                         [128, 64, 32, 16, 8, 4, 2])
        self.assertEqual([s["width"] for s in by_label["NTRU768"]["stages"]],
                         [384, 128, 64, 32, 16, 8, 4])
        for label in ("MLKEM", "NTRU768"):
            case = next(c for c in self.cases if c["label"] == label)
            tree = copy.deepcopy(by_label[label]["tree"])
            degree = tree["profile"]["leaf_degree"]
            for index in tree["levels"][1]:
                tree["nodes"][index]["degree"] //= degree
            with patch.object(generator, "build_tree", return_value=tree):
                with self.assertRaises(ValueError):
                    generator.prepare_case(case)

    def test_rehashed_wrong_root_order_and_width_are_rejected(self):
        case = self.cases[0]
        for change in (
            lambda data: data[0].__setitem__("width", 64),
            lambda data: data[1]["roots"].reverse(),
            lambda data: data[1].__setitem__("input_limit", 1),
        ):
            bad, path = self.altered_metadata(case, change)
            with patch.object(generator, "data_file", return_value=path):
                with self.assertRaises(ValueError):
                    generator.prepare_case(bad)

    def test_ternary_order_and_binary_native_width_are_rejected(self):
        case = next(c for c in self.cases
                    if c["adapter"]["kind"] == "plain_staged_calls")
        for change in (
            lambda data: data["ternary"]["output_roots"].reverse(),
            lambda data: data["binary"][0].__setitem__("step", 16),
        ):
            bad, path = self.altered_metadata(case, change)
            with patch.object(generator, "data_file", return_value=path):
                with self.assertRaises(ValueError):
                    generator.prepare_case(bad)

    def test_control_origins_normalization_and_separate_input_are_bound(self):
        for case in self.cases:
            bad = copy.deepcopy(case)
            if bad["adapter"]["kind"] == "plain_staged_calls":
                bad["adapter"]["separate_input"] = False
            else:
                bad["adapter"]["counter_origin"] += 1
            with self.subTest(case=case["label"]), self.assertRaises(ValueError):
                generator.prepare_case(bad)
        case = next(c for c in self.cases if c["adapter"].get("normalization"))
        bad = copy.deepcopy(case)
        bad["adapter"]["normalization"] = None
        with self.assertRaisesRegex(ValueError, "normalization"):
            generator.prepare_case(bad)

    def test_opaque_proof_text_and_identifier_injection_are_rejected(self):
        for key, value in (("proof", "admit."),
                           ("source_equivalence", "lemma x : false. admit.")):
            bad = copy.deepcopy(self.cases[0])
            bad["adapter"][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                generator.prepare_case(bad)

    def test_generated_mains_exclude_old_whole_correctness_imports(self):
        outputs = generator.render_all(self.cases)
        for name, text in outputs.items():
            if not name.endswith(".ec"):
                continue
            imports = re.findall(r"^require(?: import)? ([^.]+)\.", text, re.M)
            for imported in imports:
                self.assertNotRegex(
                    imported, r"Composition|Correctness|Bridge|Prior|Binding"
                )
            self.assertIn("lemma actual_source_staged_total", text)
            self.assertIn("lemma source_root_row_0", text)
            self.assertIn("lemma source_child_row_", text)

    def test_check_rejects_missing_changed_extra_outputs_without_overwrite(self):
        with tempfile.TemporaryDirectory(prefix="source-composition-output-") as tmp:
            output = Path(tmp)
            with self.assertRaises(ValueError):
                generator.generate(output, check=True)
            generator.generate(output)
            generator.generate(output, check=True)
            target = next(output.glob("*.ec"))
            stale = target.read_text().replace("size trace =", "size trace <>..", 1)
            target.write_text(stale)
            with self.assertRaises(ValueError):
                generator.generate(output, check=True)
            self.assertEqual(target.read_text(), stale)
            generator.generate(output)
            (output / "Unexpected.ec").write_text("require import AllCore.")
            with self.assertRaises(ValueError):
                generator.generate(output, check=True)


if __name__ == "__main__":
    unittest.main()
