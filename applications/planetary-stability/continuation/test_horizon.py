"""Exact regression and malformed-input tests for the long-time comparisons."""
import unittest
from copy import deepcopy
from horizon import backward, scenarios, verify_future, R, CAPGRID, charge, max_start, U

CASES={v['name']:v for v in scenarios()}

class Horizon(unittest.TestCase):
    def test_constant_budget(self):
        for name,rho,cap in (('million_point','4e-31','2e-21'),('ten_million','5e-33','8e-23')):
            v=CASES[name]
            T,B,C=v['years'],R(v['B']),R(v['C'])
            q=C*(R(rho)+U)
            self.assertLessEqual(q+charge(v,32*T,B,C,R(cap)),R(cap))
            self.assertGreaterEqual(max_start(v,T,R(cap))[0],q)

    def test_split_is_helpful(self):
        for name in ('million_point','million_mean','ten_million'):
            v=CASES[name]
            x=backward(v,0,v['years'])
            y=backward(v,0,25000)
            self.assertGreater(y[0][2],x[0][2]*3)
            self.assertEqual(len(y),v['years']//25000)
            self.assertTrue(all(a[1]==b[0] and a[3]==b[2] for a,b in zip(y,y[1:])))
        v=CASES['ten_million_wider_frame']
        self.assertIsNone(backward(v,0,v['years']))
        self.assertIsNotNone(backward(v,0,25000))

    def test_future_only(self):
        v=CASES['million_mean']
        table=backward(v,100250,25000)
        self.assertEqual(table[0][:2],[100250,125000])
        self.assertEqual(table[-1][1],1000000)
        self.assertGreater(R(table[0][2],CAPGRID),R('6.27e-21'))
        self.assertLess(R(table[0][2],CAPGRID),R('6.28e-21'))
        verify_future(v,100250,table)

    def test_tampering(self):
        v=CASES['million_mean']
        table=backward(v,100250,25000)
        for i,k,a in ((0,0,0),(2,0,0),(2,2,-1),(2,3,10**40),(0,2,table[0][3])):
            changed=deepcopy(table)
            changed[i][k]=a
            with self.assertRaises(ArithmeticError):verify_future(v,100250,changed)
        # One last unit of roundoff is significant at the backward limit.
        changed=deepcopy(table)
        changed[0][2]+=1
        with self.assertRaises(ArithmeticError):verify_future(v,100250,changed)
        with self.assertRaises(ArithmeticError):verify_future(v,100250,table[:-1])
        with self.assertRaises(ArithmeticError):backward(v,0,0)
        with self.assertRaises(ArithmeticError):backward(v,v['years'],1)
        with self.assertRaises(ArithmeticError):verify_future(dict(v,sup_E=v['E']/2),100250,table)

    def test_no_positive_allowance(self):
        v=CASES['million_mean']
        self.assertIsNone(max_start(v,25000,R('1e-50')))
        self.assertIsNone(max_start(dict(v,D=R(1)),25000,R('1e-15')))

    def test_reciprocal_comparison(self):
        # Independent endpoint evaluation of the sufficient inequalities in Lean.
        for name,base,d,k,g,rho in (
            ('million_point','6.51e-21','1.3e-21','3.1e-8','4.75e12','5.2e-30'),
            ('million_mean','6.5e-21','8.45e-23','3.1e-8','4.75e12','6.4e-30'),
            ('ten_million','3.25e-22','8.45e-23','3.1e-9','9.5e12','1.2e-31')):
            v=CASES[name]
            a,d,k,g,rho=map(R,(base,d,k,g,rho))
            T=v['years']*32
            B,C=R(v['B']),R(v['C'])
            self.assertLess(C*(rho+U),a-d)
            self.assertGreater(1-k*T,0)
            self.assertLess(g*a*k/4,(k-g*a)*(1-k*T))
            for u in (R(1,4),R(T,2),R(T)):
                for h in (R(1,8),R(1,4)):
                    r=a/(1-k*u)-d
                    dr=r-(a/(1-k*(u-h))-d)
                    self.assertLess(charge(v,h,B,C,r),h*g*(r+d)**2)
                    self.assertLess(h*g*(r+d)**2,dr)

if __name__=='__main__':unittest.main()
