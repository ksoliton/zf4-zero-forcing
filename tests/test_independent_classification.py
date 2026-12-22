"""Independent classification completeness, failure-path, and math-lemma tests."""
import copy
import json
from math import comb
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "audit"))
import classification45 as cls_audit


class TestIndependentClassificationAndFailurePaths(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.json_path = ROOT / "build" / "minimal45.json"
        cls.cores_path = ROOT / "build" / "cores11.txt"
        cls.base_data = json.loads(cls.json_path.read_text(encoding="ascii"))

    def _write_temp_json(self, tmpdir, payload, name="minimal45.json"):
        path = Path(tmpdir) / name
        path.write_text(json.dumps(payload, separators=(",", ":")) + "\n", encoding="ascii")
        return path

    def test_valid_minimal45_passes_independent_audit(self):
        res = cls_audit.verify_minimal45_json(
            self.json_path, cores_path=self.cores_path, check_zf=True
        )
        self.assertEqual(res["expected"], 112)
        self.assertEqual(res["entries"], 112)
        self.assertEqual(res["duplicates"], 0)
        self.assertEqual(res["missing"], 0)
        self.assertEqual(res["extra"], 0)
        self.assertEqual(res["depths"], {1: 61, 2: 32, 3: 13, 4: 5, 5: 1})

    def test_vertex_relabeling_is_recognized_as_isomorphic(self):
        data = copy.deepcopy(self.base_data)
        rng = random.Random(20261222)
        perm = list(range(45))
        rng.shuffle(perm)
        for idx in (0, 5, 42, 111):
            relabeled = []
            for u, v in data["classes"][idx]["H_edges"]:
                a, b = perm[u], perm[v]
                relabeled.append([a, b] if a < b else [b, a])
            relabeled.sort()
            data["classes"][idx]["H_edges"] = relabeled
        with tempfile.TemporaryDirectory() as tmp:
            path = self._write_temp_json(tmp, data)
            res = cls_audit.verify_minimal45_json(path, check_zf=True)
            self.assertEqual(res["expected"], 112)
            self.assertEqual(res["duplicates"], 0)
            self.assertEqual(res["missing"], 0)

    def test_failure_delete_one_valid_class(self):
        data = copy.deepcopy(self.base_data)
        data["classes"].pop(10)
        with tempfile.TemporaryDirectory() as tmp:
            path = self._write_temp_json(tmp, data)
            with self.assertRaisesRegex(ValueError, "missing=1"):
                cls_audit.verify_minimal45_json(path, check_zf=False)

    def test_failure_duplicate_existing_class(self):
        data = copy.deepcopy(self.base_data)
        data["classes"].append(copy.deepcopy(data["classes"][0]))
        with tempfile.TemporaryDirectory() as tmp:
            path = self._write_temp_json(tmp, data)
            with self.assertRaisesRegex(ValueError, "duplicates=1"):
                cls_audit.verify_minimal45_json(path, check_zf=False)

    def test_failure_delete_one_and_duplicate_another_preserving_count_112(self):
        data = copy.deepcopy(self.base_data)
        data["classes"][50] = copy.deepcopy(data["classes"][0])
        self.assertEqual(len(data["classes"]), 112)
        with tempfile.TemporaryDirectory() as tmp:
            path = self._write_temp_json(tmp, data)
            with self.assertRaisesRegex(ValueError, r"duplicates=1.*missing=1"):
                cls_audit.verify_minimal45_json(path, check_zf=False)

    def test_failure_modify_one_edge(self):
        data = copy.deepcopy(self.base_data)
        # Replace an edge inside the 11-vertex core so it ceases to be isomorphic to D.
        edges = data["classes"][0]["H_edges"]
        edges[0] = [0, 5]  # (0,5) is non-edge in D; replaces (0,1)
        with tempfile.TemporaryDirectory() as tmp:
            path = self._write_temp_json(tmp, data)
            with self.assertRaises(ValueError):
                cls_audit.verify_minimal45_json(path, check_zf=True)

    def test_failure_modify_margin(self):
        data = copy.deepcopy(self.base_data)
        data["classes"][0]["margin"] = 4
        with tempfile.TemporaryDirectory() as tmp:
            path = self._write_temp_json(tmp, data)
            with self.assertRaisesRegex(ValueError, "Margin mismatch"):
                cls_audit.verify_minimal45_json(path, check_zf=False)

    def test_failure_modify_polynomial_coefficients(self):
        data = copy.deepcopy(self.base_data)
        data["classes"][0]["c0_to_5"][2] += 1
        with tempfile.TemporaryDirectory() as tmp:
            path = self._write_temp_json(tmp, data)
            with self.assertRaisesRegex(ValueError, "c0_to_5 mismatch"):
                cls_audit.verify_minimal45_json(path, check_zf=False)

    def test_failure_modify_core_permutation(self):
        data = copy.deepcopy(self.base_data)
        perm = data["core_maps"][0]["to_core11"]
        perm[0], perm[1] = perm[1], perm[0]
        with tempfile.TemporaryDirectory() as tmp:
            path = self._write_temp_json(tmp, data)
            with self.assertRaisesRegex(ValueError, "Invalid core isomorphism"):
                cls_audit.verify_minimal45_json(path, check_zf=False)

    def test_failure_invalid_vertex_index(self):
        for bad_edge in ([0, 45], [-1, 2]):
            data = copy.deepcopy(self.base_data)
            data["classes"][0]["H_edges"].append(bad_edge)
            with tempfile.TemporaryDirectory() as tmp:
                path = self._write_temp_json(tmp, data)
                with self.assertRaisesRegex(ValueError, "Vertex out of range"):
                    cls_audit.verify_minimal45_json(path, check_zf=False)

    def test_failure_self_loop(self):
        data = copy.deepcopy(self.base_data)
        data["classes"][0]["H_edges"].append([7, 7])
        with tempfile.TemporaryDirectory() as tmp:
            path = self._write_temp_json(tmp, data)
            with self.assertRaisesRegex(ValueError, "Self-loop"):
                cls_audit.verify_minimal45_json(path, check_zf=False)

    def test_failure_duplicate_edge(self):
        data = copy.deepcopy(self.base_data)
        u, v = data["classes"][0]["H_edges"][0]
        data["classes"][0]["H_edges"].append([v, u])
        with tempfile.TemporaryDirectory() as tmp:
            path = self._write_temp_json(tmp, data)
            with self.assertRaisesRegex(ValueError, "Duplicate edge"):
                cls_audit.verify_minimal45_json(path, check_zf=False)

    def test_failure_truncated_json(self):
        raw = self.json_path.read_text(encoding="ascii")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "truncated.json"
            path.write_text(raw[: len(raw) // 2], encoding="ascii")
            with self.assertRaisesRegex(ValueError, "Malformed/truncated JSON"):
                cls_audit.verify_minimal45_json(path, check_zf=False)

    def test_failure_empty_file_and_empty_classes(self):
        with tempfile.TemporaryDirectory() as tmp:
            empty_path = Path(tmp) / "empty.json"
            empty_path.write_text("", encoding="ascii")
            with self.assertRaisesRegex(ValueError, "Empty JSON"):
                cls_audit.verify_minimal45_json(empty_path, check_zf=False)

            data = copy.deepcopy(self.base_data)
            data["classes"] = []
            empty_classes = self._write_temp_json(tmp, data, "empty_classes.json")
            with self.assertRaisesRegex(ValueError, "non-empty list"):
                cls_audit.verify_minimal45_json(empty_classes, check_zf=False)

    def test_cli_rejects_corrupted_input_under_python_O(self):
        data = copy.deepcopy(self.base_data)
        data["classes"].pop(0)
        with tempfile.TemporaryDirectory() as tmp:
            path = self._write_temp_json(tmp, data)
            proc = subprocess.run(
                [sys.executable, "-O", str(ROOT / "audit" / "classification45.py"),
                 "--json", str(path), "--skip-zf"],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(proc.returncode, 0)

    def test_cycle_rank_triangle_bound_lemma_5_1_integers(self):
        """Verify T(nu) - T(nu - a) >= C(a + 1, 2) and exact K-difference for 0 <= nu <= 500."""
        def T_and_zb(nu):
            z = 1
            while comb(z + 1, 2) <= nu:
                z += 1
            b = nu - comb(z, 2)
            K = comb(z, 3) + comb(b, 2)
            return nu + K, K, z, b

        for nu in range(0, 501):
            T_nu, K_nu, z, b = T_and_zb(nu)
            for a in range(0, z):
                T_prev, K_prev, _, _ = T_and_zb(nu - a)
                k_diff = K_nu - K_prev - comb(a, 2)
                expected = a * (b - a) if a <= b else (a - b) * (z - 1 - a)
                self.assertEqual(k_diff, expected)
                self.assertGreaterEqual(k_diff, 0)
                self.assertGreaterEqual(T_nu - T_prev, comb(a + 1, 2))

    def test_opposite_side_clique_lemma_values(self):
        """Check the Opposite-Side Clique Lemma on the remaining k=14 candidate and |X|<=8."""
        def min_opp_edges(x_size, y_size, q_x):
            t0 = max(0, (q_x - y_size + 2) // 3)
            if x_size <= 7:
                return comb(t0, 2)
            if x_size == 8:
                return comb(t0, 2) - t0 // 2
            return 0

        # Order-14 remaining candidate: |X|=|Y|=7, (p_X, q_X)=(19, 25), (p_Y, q_Y)=(6, 0).
        self.assertEqual(min_opp_edges(7, 7, 25), 15)
        self.assertGreater(min_opp_edges(7, 7, 25), 6)
        # Bipartite order-13 extreme survivors from degree_audit:
        self.assertGreater(min_opp_edges(6, 7, 20), 9)
        self.assertGreater(min_opp_edges(7, 6, 20), 8)
        self.assertGreater(min_opp_edges(8, 5, 20), 7)

    def test_full_catalog_cross_check_if_precomputed_present(self):
        """If classes2..12.txt and profiles2..12.txt exist locally, verify all 748,584 profiles."""
        main_dir = ROOT / "build"
        alt_dir = ROOT / "audit"
        have_all = all((main_dir / f"profiles{k}.txt").is_file() for k in range(2, 13)) and all(
            (alt_dir / f"classes{k}.txt").is_file() for k in range(2, 13)
        )
        if not have_all:
            self.skipTest("Full profiles10..12.txt / classes10..12.txt not present in working tree")
        res = cls_audit.verify_catalogs(main_dir, alt_dir)
        self.assertEqual(res["total_profiles"], 748584)
        self.assertEqual(res["total_connected"], 7643971)
        self.assertEqual(res["cheap_types"], 13)


if __name__ == "__main__":
    unittest.main()
