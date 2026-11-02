#!/usr/bin/env python3
"""Exact multiplication of large Python integers through the system GMP (`libgmp.so.10`, ctypes).

CPython multiplies big integers by Karatsuba: 27 s for two 46.5 Mbit factors (MAG's Full window), where GMP's FFT
takes a fraction of a second. `mul(a, b)` converts through bytes (linear: `int.to_bytes`, `mpz_import`,
`mpz_export`, `int.from_bytes`) above `THRESHOLD` bits and is plain `a * b` below. The result is exact either way;
`selftest()` compares it with `a * b` on random operands of both signs.
"""
import ctypes
import ctypes.util

THRESHOLD = 1 << 18


class _Mpz(ctypes.Structure):
    _fields_ = [("alloc", ctypes.c_int), ("size", ctypes.c_int), ("d", ctypes.c_void_p)]


_lib = ctypes.CDLL(ctypes.util.find_library("gmp") or "libgmp.so.10")
_P = ctypes.POINTER(_Mpz)
_lib.__gmpz_init.argtypes = [_P]
_lib.__gmpz_clear.argtypes = [_P]
_lib.__gmpz_mul.argtypes = [_P, _P, _P]
_lib.__gmpz_import.argtypes = [_P, ctypes.c_size_t, ctypes.c_int, ctypes.c_size_t, ctypes.c_int, ctypes.c_size_t,
                               ctypes.c_void_p]
_lib.__gmpz_export.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_size_t), ctypes.c_int, ctypes.c_size_t,
                               ctypes.c_int, ctypes.c_size_t, _P]
_lib.__gmpz_export.restype = ctypes.c_void_p
_lib.__gmpz_sizeinbase.argtypes = [_P, ctypes.c_int]
_lib.__gmpz_sizeinbase.restype = ctypes.c_size_t


def _load(z, x):
    b = x.to_bytes((x.bit_length() + 7) // 8, "little")
    _lib.__gmpz_import(ctypes.byref(z), len(b), -1, 1, 0, 0, b)


def mul(a, b):
    """`a * b`, exact."""
    if a.bit_length() < THRESHOLD or b.bit_length() < THRESHOLD:
        return a * b
    neg = (a < 0) != (b < 0)
    za, zb, zc = _Mpz(), _Mpz(), _Mpz()
    for z in (za, zb, zc):
        _lib.__gmpz_init(ctypes.byref(z))
    try:
        _load(za, abs(a))
        _load(zb, abs(b))
        _lib.__gmpz_mul(ctypes.byref(zc), ctypes.byref(za), ctypes.byref(zb))
        nbytes = (_lib.__gmpz_sizeinbase(ctypes.byref(zc), 2) + 7) // 8
        buf = ctypes.create_string_buffer(nbytes + 8)
        cnt = ctypes.c_size_t(0)
        _lib.__gmpz_export(buf, ctypes.byref(cnt), -1, 1, 0, 0, ctypes.byref(zc))
        r = int.from_bytes(buf.raw[:cnt.value], "little")
    finally:
        for z in (za, zb, zc):
            _lib.__gmpz_clear(ctypes.byref(z))
    return -r if neg else r


def selftest():
    import random
    rng = random.Random(1)
    for bits in (10, THRESHOLD - 1, THRESHOLD + 7, 3 * THRESHOLD, 4_000_000):
        for sa in (1, -1):
            for sb in (1, -1):
                a, b = sa * rng.getrandbits(bits), sb * rng.getrandbits(bits + 13)
                assert mul(a, b) == a * b, bits
    assert mul(0, 1 << 300000) == 0
    return True


if __name__ == "__main__":
    import time
    print("selftest", selftest())
    a, b = (1 << 46_500_000) - 12345, (1 << 23_250_000) + 977
    t = time.time()
    c = mul(a * 3 + 1, b * 5 + 7)
    print("46.5 Mbit x 23 Mbit: %.2f s" % (time.time() - t))
