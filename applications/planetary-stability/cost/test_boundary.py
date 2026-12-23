"""Test the production checkpoint, both levels of joins and the printed assumptions."""
from pathlib import Path
import json
import shutil
import tempfile
import unittest

if __package__:
    from . import boundary as b
else:
    import boundary as b


class Proof(unittest.TestCase):
    def setUp(self):
        cache = tempfile.TemporaryDirectory()
        self.addCleanup(cache.cleanup)
        self.work = Path(cache.name)/"measurement"
        shutil.copytree(b.BASE,self.work)

    def wrong(self,name,edit):
        dst = self.work/name
        data = json.loads(dst.read_bytes())
        edit(data)
        dst.write_text(json.dumps(data))
        with self.assertRaises(ValueError):
            b.review(self.work)

    def test_completed_run(self):
        q = b.review(self.work)
        self.assertEqual((q["years"],q["decisions"],q["first_level_two_years"]),(275,275,256))
        self.assertEqual(q["steps"],35590)
        self.assertEqual(q["checkpoint_year"],250)
        self.assertEqual(len(q["common_endpoint"]),64)
        self.assertGreater(q["cpu_seconds"]["worker"],q["cpu_seconds"]["upper"])

    def test_bad_checkpoint(self):
        self.wrong("annual.json",lambda a:a[0]["artifacts"].update({"left.txt":"0"*64}))

    def test_bad_level_two(self):
        self.wrong("joins.json",lambda a:a[-1]["children"].reverse())

    def test_wrong_tail(self):
        self.wrong("composition.json",lambda a:a["inputs"]["children"][-1].update(last=0))

    def test_wrong_cached_object(self):
        self.wrong("imports.json",lambda a:a[-1].update(olean="f"*64))

    def test_unrelated_decision(self):
        file = self.work/"assumptions.txt"
        before = file.read_text()
        after = before.replace("LongFrom32000To32128","LongFrom32000To32129",1)
        self.assertNotEqual(before,after)
        file.write_text(after)
        with self.assertRaisesRegex(ValueError,"annual decision"):
            b.review(self.work)


if __name__=="__main__":
    unittest.main()
