"""Short controls for conversion of archived sign changes to compiled Lean input."""
import json
import unittest
from unittest.mock import patch
from . import anniversaries as a


class EventLists(unittest.TestCase):
    def setUp(self):
        self.lines = (a.ROOT/"ticks.jsonl").read_bytes().splitlines()

    def test_comparison_lengths(self):
        originals = [a.assembled(y) for y in (200000,250000)]
        self.assertNotEqual(*originals)
        for data in originals:
            self.assertEqual(len(data),4212*8*11)
            self.assertTrue(all(48<=d<=111 for d in data))

    def test_adjacent_year(self):
        # The second sign change on the anniversary is included in the old year.
        years = a.dates(b"\n".join(self.lines))
        self.assertEqual(len(years),4210)
        self.assertNotIn(575131,years)
        self.assertIn(10,years)

    def test_direct_data(self):
        for index,value in [(0,0),(1,0),(1,-1.0),(2,-2.0)]:
            row = json.loads(self.lines[0])
            row[index] = value
            with self.assertRaises(ValueError):
                a.dates(b"\n".join([json.dumps(row).encode()]+self.lines[1:]))
        with self.assertRaises(ValueError):
            a.dates(b"\n".join(self.lines[::-1]))

    def test_year_and_direction(self):
        read = a.record
        for year in (200000,250000):
            key = f"radial-{year}-full"
            for index in (0,1):
                change = read(key)
                change["changes"][-1][index] += 1
                with patch.object(a,"record",lambda k:change if k==key else read(k)):
                    with self.assertRaisesRegex(ValueError,"annual bracket"):
                        a.assembled(year)


if __name__=="__main__":
    unittest.main()
