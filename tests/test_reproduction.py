"""Reproducibility, failure-path, Lean audit, digest, and Markdown link tests."""
from hashlib import sha256
from pathlib import Path
import posixpath
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
PY = sys.executable


def sha256_lf(path):
    h = sha256()
    with path.open("rb") as f:
        for line in f:
            h.update(line.replace(b"\r\n", b"\n"))
    return h.hexdigest()


def strip_lean_comments(src):
    # Remove nested /- ... -/ block comments and -- line comments.
    out = []
    i = 0
    depth = 0
    n = len(src)
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            i = n if j == -1 else j + 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)


class TestReproducibility(unittest.TestCase):
    def test_lean_files_free_of_trust_bypass(self):
        forbidden = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|partial)\b")
        lean_files = [ROOT / "lean" / "ZF4.lean"] + sorted((ROOT / "lean" / "ZF4").glob("*.lean"))
        self.assertGreaterEqual(len(lean_files), 4)
        for path in lean_files:
            code = strip_lean_comments(path.read_text(encoding="utf-8"))
            match = forbidden.search(code)
            self.assertIsNone(match, f"Forbidden token {match.group(0) if match else ''} in {path.name}")

    def test_reproduce_rejects_invalid_arguments(self):
        for bad_args in (
            ["--jobs", "0"],
            ["--minimum", "--cross"],
            ["--minimum", "--degree-audit"],
            ["--cross", "--degree-audit"],
        ):
            proc = subprocess.run(
                [PY, str(ROOT / "reproduce.py"), *bad_args],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(proc.returncode, 0, f"Expected failure for {bad_args}")

    def test_python_optimized_mode_does_not_bypass_checks(self):
        # Verify critical checks still fail under `python -O`.
        code = (
            "import sys; sys.path.insert(0, 'audit'); import check45; "
            "check45.check(11, '0'*55, 45, [0]*6)"
        )
        proc = subprocess.run([PY, "-O", "-c", code], cwd=ROOT, capture_output=True, text=True)
        self.assertNotEqual(proc.returncode, 0)

        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "empty.txt"
            bad.write_text("", encoding="ascii")
            for script in (ROOT / "proof" / "inspect.py", ROOT / "proof" / "bounds" / "extra.py"):
                # Empty input: inspect.py must fail (P != 39088); malformed must fail in both.
                malformed = Path(tmp) / "malformed.txt"
                malformed.write_text("13 20 10 10 0101\n", encoding="ascii")
                p_bad = subprocess.run([PY, "-O", str(script), str(malformed)], cwd=ROOT, capture_output=True, text=True)
                self.assertNotEqual(p_bad.returncode, 0, f"{script.name} accepted malformed input under -O")
            p_empty = subprocess.run([PY, "-O", str(ROOT / "proof" / "inspect.py"), str(bad)], cwd=ROOT, capture_output=True, text=True)
            self.assertNotEqual(p_empty.returncode, 0)
            p_empty_extra = subprocess.run([PY, "-O", str(ROOT / "proof" / "bounds" / "extra.py"), str(bad)], cwd=ROOT, capture_output=True, text=True)
            self.assertNotEqual(p_empty_extra.returncode, 0)

            missing = Path(tmp) / "does_not_exist.txt"
            p_missing = subprocess.run([PY, "-O", str(ROOT / "proof" / "bounds" / "extra.py"), str(missing)], cwd=ROOT, capture_output=True, text=True)
            self.assertNotEqual(p_missing.returncode, 0)

    def test_tracked_profile_digests_and_audit_match(self):
        expected = {}
        for line in (ROOT / "components" / "expected.sha256").read_text(encoding="ascii").splitlines():
            digest, name = line.split()
            expected[name] = digest

        for k in range(2, 10):
            prof = ROOT / "components" / f"profiles{k}.txt"
            self.assertTrue(prof.is_file(), f"Missing {prof}")
            self.assertEqual(sha256_lf(prof), expected[f"profiles{k}.txt"])
            # Cross-check first 7 columns against independent audit/classes{k}.txt
            cls_file = ROOT / "audit" / f"classes{k}.txt"
            p_rows = [ln.split()[:7] for ln in prof.read_text(encoding="ascii").splitlines()]
            c_rows = [ln.split()[:7] for ln in cls_file.read_text(encoding="ascii").splitlines()]
            self.assertEqual(p_rows, c_rows, f"Profile mismatch at k={k}")

    def test_markdown_relative_links_exist(self):
        md_files = [
            ROOT / "README.md",
            ROOT / "README_zh.md",
            ROOT / "REPORT.md",
            ROOT / "paper" / "paper_en.md",
            ROOT / "paper" / "paper_zh.md",
            ROOT / "audit" / "README.md",
            ROOT / "audit" / "literature.md",
            ROOT / "audit" / "bipartite.md",
            ROOT / "components" / "README.md",
            ROOT / "components" / "TREE.md",
            ROOT / "proof" / "bounds" / "README.md",
            ROOT / "search" / "CLASSES.md",
        ]
        for extra_doc in (ROOT / "REPRODUCIBILITY.md", ROOT / "VERIFICATION.md"):
            if extra_doc.is_file():
                md_files.append(extra_doc)

        link_re = re.compile(r"\]\(([^)\s]+)\)")
        for md in md_files:
            text = md.read_text(encoding="utf-8")
            rel_parent = md.relative_to(ROOT).parent.as_posix()
            for dest in link_re.findall(text):
                if dest.startswith(("http://", "https://", "#", "mailto:")):
                    continue
                target_rel = dest.split("#", 1)[0]
                if not target_rel:
                    continue
                norm = posixpath.normpath(posixpath.join(rel_parent, target_rel))
                self.assertTrue((ROOT / norm).exists(), f"Broken link in {md.relative_to(ROOT)}: {dest} -> {norm}")

    def test_markdown_inline_math_gfm_compatible(self):
        md_files = [
            ROOT / "README.md",
            ROOT / "README_zh.md",
            ROOT / "REPORT.md",
            ROOT / "REPRODUCIBILITY.md",
            ROOT / "VERIFICATION.md",
            ROOT / "paper" / "paper_en.md",
            ROOT / "paper" / "paper_zh.md",
            ROOT / "audit" / "README.md",
            ROOT / "audit" / "literature.md",
            ROOT / "audit" / "bipartite.md",
            ROOT / "components" / "README.md",
            ROOT / "components" / "TREE.md",
            ROOT / "proof" / "bounds" / "README.md",
            ROOT / "search" / "CLASSES.md",
        ]
        inline_math_re = re.compile(r"(?<!\$)\$(?!\$)([^\$\n]+?)(?<!\$)\$(?!\$)")
        for md in md_files:
            if not md.is_file():
                continue
            in_code = False
            for lineno, line in enumerate(md.read_text(encoding="utf-8").splitlines(), 1):
                sline = line.strip()
                if sline.startswith("```") or sline.startswith("~~~"):
                    in_code = not in_code
                    continue
                if in_code or sline.startswith("$$"):
                    continue
                clean = re.sub(r"`[^`]*`", lambda m: " " * len(m.group(0)), line)
                is_table = sline.startswith("|") and sline.endswith("|")
                for m in inline_math_re.finditer(clean):
                    inner = m.group(1)
                    prev = clean[m.start() - 1] if m.start() > 0 else " "
                    nxt = clean[m.end()] if m.end() < len(clean) else " "
                    self.assertFalse(
                        ord(prev) >= 128,
                        f"Non-ASCII char before opening $ in {md.relative_to(ROOT)}:{lineno}: {prev}{m.group(0)}",
                    )
                    self.assertFalse(
                        inner.startswith(" ") or inner.endswith(" "),
                        f"Space inside $ delimiters in {md.relative_to(ROOT)}:{lineno}: {m.group(0)}",
                    )
                    self.assertFalse(
                        nxt.isdigit(),
                        f"Digit immediately after closing $ in {md.relative_to(ROOT)}:{lineno}: {m.group(0)}{nxt}",
                    )
                    if is_table:
                        self.assertIsNone(
                            re.search(r"(?<!\\)\|", inner),
                            f"Unescaped pipe inside table math in {md.relative_to(ROOT)}:{lineno}: {m.group(0)}",
                        )


if __name__ == "__main__":
    unittest.main()
