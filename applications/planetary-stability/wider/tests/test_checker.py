"""Small fail-closed tests of the post-processing driver.

The axiom names in these tests are strings, never Lean declarations.
"""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check


def annual(i, length=128):
    name = f"LongFrom{128*i}To{128*i+length}"
    return f"_private.{name}.0.{name}.passed._native.native_decide.ax_1_1"


class CheckerTest(unittest.TestCase):
    def setUp(self):
        home = tempfile.TemporaryDirectory()
        self.addCleanup(home.cleanup)
        self.root = Path(home.name)
        self.log = self.root / "example.log"
        self.header = "'test' depends on axioms:"
        self.standard = "Classical.choice, propext, Quot.sound"

    def read(self, text, count=0):
        self.log.write_text(text)
        check.assumptions(self.log, ["test"], count)

    def test_generic_and_multiline(self):
        self.read(f"{self.header} [{self.standard}]\n")
        self.read(f"{self.header}\n [{annual(1)},\n  {self.standard},\n {annual(0)}]\n", 2)

    def test_unexpected_axioms(self):
        for line in [
            self.standard + ", sorryAx",
            self.standard + ", Quot.sound",
            "propext, Classical.choice",
            self.standard + ", " + annual(0),
        ]:
            with self.subTest(line), self.assertRaises(ValueError):
                self.read(f"{self.header} [{line}]\n")

    def test_wrong_annual_provenance(self):
        for names in [
            [annual(0)], [annual(1), annual(1)], [annual(0), annual(2)],
            [annual(0), annual(1, 129)], [annual(0), annual(1).replace("128", "127")],
            [annual(0), annual(1).replace("256", "300", 1)],
            [annual(0), annual(1).replace("ax_1_1", "ax_2_1")],
            [annual(0), annual(1) + ".extension"],
        ]:
            with self.subTest(names), self.assertRaises(ValueError):
                self.read(f"{self.header} [{self.standard}, {', '.join(names)}]\n", 2)

    def test_truncation_or_warnings(self):
        line = f"{self.header} [{self.standard}]"
        for text in [line[:-1], line + "\nwarning", line + "\n" + line, line.replace("test", "x")]:
            with self.subTest(text), self.assertRaises(ValueError):
                self.read(text)

    def test_missing_and_changed_root(self):
        name = "LongFrom0To128"
        folder = self.root / name
        folder.mkdir()
        obj = folder / (name + ".olean")
        obj.write_bytes(b"fixture")
        rec = {"roots": [{"first": 0, "last": 128, "olean": check.sha(obj)}]}
        with patch.object(check, "REC", rec):
            self.assertEqual(check.roots_at(self.root), {name: obj.resolve()})
            obj.write_bytes(b"changed")
            with self.assertRaises(ValueError):
                check.roots_at(self.root)
            obj.unlink()
            with self.assertRaises(ValueError):
                check.roots_at(self.root)

    def test_published_dimensions(self):
        r = check.REC
        self.assertEqual([(t["first"], t["last"]) for t in r["roots"]],
                         [(0, 19200000), (19200000, 128000000)])
        self.assertEqual(r["years"], r["native_decisions"])
        self.assertEqual(r["years"], 1000000)
        self.assertEqual(r["steps"], sum(t["steps"] for t in r["roots"]))
        self.assertEqual(r["steps"], 128455600)
        self.assertTrue(check.NATIVE.fullmatch(annual(999999)))

    def test_complete_source_tree(self):
        files = [src for _, src in check.modules(elements=True)]
        self.assertCountEqual(files, (check.BASE / "SS9Wide").glob("*.lean"))


if __name__ == "__main__":
    unittest.main()
