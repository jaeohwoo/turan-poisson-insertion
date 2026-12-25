"""Finite diagnostics and a separate dilute-limit integral certificate.

Python 3.10+, standard library. Run without -O.
The general proof is in the note, and the universal numerical certificate
is the separate C++ program. This file does not invoke Lean.
"""
from itertools import combinations
from fractions import Fraction
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def local_test():
    # Use x_e = 4 eta f_e in [0,1/3]. The maximum of a linear form
    # on this entire box is one third of the sum of positive coefficients.
    v = list(range(6))
    pairs = list(combinations(v, 2))
    for mask in range(1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
        active = set(i for e in edges for i in e)
        if not edges:
            continue
        repairs = set.intersection(*(set(e) for e in edges))
        deficit = 2-len(repairs)
        matchings = [(e,f) for e,f in combinations(edges,2)
                     if set(e).isdisjoint(f)]
        lone = len(edges)==1
        wedge = len(edges)==2 and len(active)==3
        triangle = len(edges)==3 and len(active)==3
        large_star = len(repairs)==1 and len(edges)>=3
        # Multiply all coefficients by 'scale' to avoid fractions.
        scale = len(edges) if large_star else 1
        coeff = {}
        for e in pairs:
            a,b = e
            second = (int(all(a in f or b in f for f in edges))
                      -int(a in repairs)-int(b in repairs))
            c = second*scale
            if e in edges:
                if lone or wedge or triangle:
                    c += scale
                elif large_star:
                    c += 3
            coeff[e] = c
        assert sum(max(0,c) for c in coeff.values()) <= 3*scale*deficit
        if wedge or triangle:
            assert all(c == deficit*scale*int(set(e)<=active)
                       for e,c in coeff.items())
        for e,f in matchings:
            cross = {tuple(sorted((i,j))) for i in e for j in f}
            assert deficit == 2
            assert all(c <= scale*int(a in cross) for a,c in coeff.items())
    print("PASS 32768 six-position link graphs, all local weight boxes")


# The following calculation is independent of the universal score.
# Every real is enclosed using integers in units of 1/U.
U = 10**28


def ceildiv(a,b):
    return (a+b-1)//b


def e_minus(x,upper=False):
    assert 0 <= x <= 24*U
    # x is exactly representable at this scale. Use degree 11 or 12
    # after division by 64, then square six times with directed rounding.
    y = x//64 if upper else ceildiv(x,64)
    top = bot = 1
    v = U
    for j in range(1,13 if upper else 12):
        top *= y
        bot *= U*j
        l,h = U*top//bot,ceildiv(U*top,bot)
        if j%2:
            v -= l if upper else h
        else:
            v += h if upper else l
    assert v > 0
    for _ in range(6):
        v = ceildiv(v*v,U) if upper else v*v//U
    return v


def dilute_test():
    n = 5000
    assert U % (2*n**4) == 0
    answer = 0
    for j in range(3*n):
        L,R = j*(U//n),(j+1)*(U//n)
        L2,R2 = L*L//U,R*R//U
        L4,R4 = L2*L2//U,R2*R2//U
        ew = e_minus(ceildiv(7*R2,3))
        # A(r) = 8 exp(-2 r^2) [1-(1+r^2/2)exp(-r^2/2)] / r^4.
        inner = max(0, U-ceildiv((U+R2//2)*e_minus(R2//2,True),U))
        ar = max(ew,8*e_minus(2*R2)*inner//R4)
        rmin = 8*U//9+3*ew//28
        qmin = U-ceildiv(2*U*U,U+isqrt(U*U+2*rmin*L2))
        wmin = 2*U*U//(U+isqrt(U*U+2*R2*U)+1)
        bmin = L4*ar//(4*U)
        denom = U-qmin*qmin//U-wmin*bmin//U
        assert denom > 0
        answer += (R2-L2)*ar//(4*denom)
    assert 9*answer > U
    print("PASS dilute matching lower sum", Fraction(answer,U), "> 1/9")


if __name__ == "__main__":
    local_test()
    dilute_test()

