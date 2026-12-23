"""Short checks for units, distance subdivision and the return equations."""
import unittest
from effective import conclusions
from frame import A, DIR, ID, R, complete_return
from series import AP, center, distance, panel, setup
from close import column


class Checks(unittest.TestCase):
    def setUp(self):
        setup()

    def test_return(self):
        x = center(DIR/'focus/center.json')
        self.assertEqual(len(x),17)
        complete_return(column(x[:16]))
        with self.assertRaises(ArithmeticError):
            complete_return(column([A(0)]*16))

    def test_distance(self):
        # This is 0.15 + (u - 0.5)^2. The constant term minus the sum of
        # coefficient sizes is negative, but subdivision proves the bound.
        distance(AP([A("0.4"),-1,1]),True)
        distance(AP([A("0.12")]),False)
        with self.assertRaises(ArithmeticError):
            distance(AP([A("0.12")]),True)
        with self.assertRaises(ArithmeticError):
            distance(AP([A("0.37"),-1,1]),True)

    def test_panel(self):
        x = center(DIR/'focus/center.json')
        result,_,_ = panel(x[:16],ID(16),ID(8))
        self.assertLess(result[-1],A('1e-80'))

    def test_times(self):
        boxes = conclusions()['boxes']
        self.assertEqual([(b['radius'],b['years_each_direction']) for b in boxes],
                         [(R(1,10**k),10**(2*k-22)) for k in range(14,19)])


if __name__=='__main__':
    unittest.main()
