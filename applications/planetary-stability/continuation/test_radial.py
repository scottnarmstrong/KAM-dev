"""Synthetic tests of the annual exclusion and two-root logic."""
import unittest
from radial import R,GRID,positive_year,chord_test,endpoint

class Radial(unittest.TestCase):
    def test_exact_conics(self):
        # f(t)=x+d*t+k*t^2/2 on [0,1], with positive endpoints.
        hits=set()
        for k in range(1,21):
            for d in range(-24,7):
                for x in range(1,16):
                    X=2*x
                    Y=X+2*d+k
                    if Y<=0:continue
                    a=[X,X,2*d,2*d]
                    b=[Y,Y,2*(d+k),2*(d+k)]
                    want=0
                    if -k<d<0:
                        disc=d*d-2*k*x
                        want=2 if disc>0 else None if disc==0 else 0
                    n,why=positive_year(a,b,2*k,2*k)
                    self.assertEqual(n,want,(a,b,k,why))
                    hits.add(n)
                    # Widening the enclosures may only make the test inconclusive.
                    m,_=positive_year([X-1,X+1,2*d-1,2*d+1],
                              [Y-1,Y+1,2*(d+k)-1,2*(d+k)+1],k,3*k)
                    self.assertTrue(m is None or m==want,(a,b,k,m,want))
        self.assertEqual(hits,{0,2,None})

    def test_tangent(self):
        self.assertFalse(chord_test(1,1,8))
        self.assertTrue(chord_test(1,1,7))
        self.assertFalse(chord_test(1,1,9))
        self.assertEqual(positive_year([1,1,-4,-4],[1,1,4,4],8,8)[0],None)

    def test_snapshot_direction(self):
        # Neptune at x=30, Pluto at x=31 and moving outward by 1 AU/year.
        row=[0]*55
        row[22]=30*GRID
        row[25]=31*GRID
        row[52]=GRID//32
        a,b,c,d=endpoint(row)
        self.assertLess(a,61*GRID**2)
        self.assertLess(61*GRID**2,b)
        self.assertLess(c,62*GRID**2)
        self.assertLess(62*GRID**2,d)
        row[25]=row[22]
        with self.assertRaises(ArithmeticError):endpoint(row)

if __name__=='__main__':unittest.main()
