"""Small closed intervals with integer endpoints on a fixed dyadic grid."""
from fractions import Fraction
from math import isqrt, floor, ceil

BITS = 88
UNIT = 1 << BITS

class I:
    __slots__ = ('lo', 'hi')
    def __init__(self, lo, hi=None):
        self.lo, self.hi = lo, lo if hi is None else hi
        if type(lo) is not int or type(self.hi) is not int or self.hi < lo:
            raise ValueError('bad interval')
    def __repr__(self):
        return f'I({self.lo}, {self.hi})'
    @staticmethod
    def of(r):
        if type(r) is int:
            return I(r << BITS)
        if isinstance(r, Fraction):
            return I(floor(r * UNIT), ceil(r * UNIT))
        if not isinstance(r, I):
            raise TypeError(r)
        return r
    @property
    def lower(self):
        return Fraction(self.lo, UNIT)
    @property
    def upper(self):
        return Fraction(self.hi, UNIT)
    def __neg__(self):
        return I(-self.hi, -self.lo)
    def __add__(self, other):
        y = I.of(other)
        return I(self.lo + y.lo, self.hi + y.hi)
    __radd__ = __add__
    def __sub__(self, other):
        y = I.of(other)
        return I(self.lo - y.hi, self.hi - y.lo)
    def __rsub__(self, other):
        return I.of(other) - self
    def __mul__(self, other):
        if type(other) is int:
            if other >= 0:
                return I(self.lo * other, self.hi * other)
            return I(self.hi * other, self.lo * other)
        y = I.of(other)
        c = self.lo * y.lo, self.lo * y.hi, self.hi * y.lo, self.hi * y.hi
        return I(min(c) >> BITS, -(-max(c) >> BITS))
    __rmul__ = __mul__
    def recip(self):
        if self.lo <= 0:
            raise ValueError('reciprocal requires positive argument')
        return I(UNIT**2 // self.hi, -((-UNIT**2) // self.lo))
    def __truediv__(self, other):
        if type(other) is int and other > 0:
            return I(self.lo // other, -(-self.hi // other))
        return self * I.of(other).recip()
    def __rtruediv__(self, other):
        return self.recip() * other
    def sq(self):
        a,b = self.lo, self.hi
        low = 0 if a <= 0 <= b else min(a*a, b*b)
        return I(low >> BITS, -(-max(a*a, b*b) >> BITS))
    def sqrt(self):
        if self.lo < 0:
            raise ValueError('square root of negative argument')
        l = isqrt(self.lo << BITS)
        r = isqrt(self.hi << BITS)
        return I(l, r + int(r*r != self.hi << BITS))
    def inflate(self, ulps):
        return I(self.lo - ulps, self.hi + ulps)

ONE = I(UNIT)

def exp_i(x, order=7):
    """exp(i*x) for |x| <= 1/2. Taylor remainder via real derivatives."""
    if max(-x.lo, x.hi) > UNIT // 2 or order < 2:
        raise ValueError('range of exp_i')
    # Horner form, cos through degree 2m, sin through degree 2m+1.
    neg = -x.sq()
    c,s = ONE,ONE
    den = 1
    for k in range(2*order, 0, -2):
        c = 1 + c * neg / (k*(k-1))
        s = 1 + s * neg / (k*(k+1))
        den *= k * (k-1)
    # Error <= (1/2)^(2m+1)/(2m+1)! in both components.
    add = 1 + UNIT // ((den * (2*order+1)) << (2*order+1))
    return c.inflate(add), (s*x).inflate(add)

def product(z,w):
    x,y = z
    a,b = w
    return x*a - y*b, x*b + y*a

def conj(z):
    return z[0], -z[1]

def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]

def norm(a):
    return (a[0].sq() + a[1].sq() + a[2].sq()).sqrt()

def cross(a,b):
    x,y,z = a
    u,v,w = b
    return y*w-z*v,z*u-x*w,x*v-y*u
