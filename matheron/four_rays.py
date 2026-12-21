"""Independent rational checks for Proposition 60 and its Lean bounds.

Run python3 matheron/four_rays.py with assertions enabled. The last check
uses the degree-32 polynomial of the appendix. Lean uses degree eight.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, factorial

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

LOW, HIGH = Q("3.141592"), Q("3.141593")
H = Q("1.155")


def atan_sum(x, n):
    return sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(n+1))


def axial(t, height, width, bound):
    """Integrate the nine disk chords as in AxialNumbers.lean."""
    assert t * height < 3*LOW/2

    def p6(z):
        return 1 - z**2/2 + z**4/24 - z**6/720

    assert 0 < Q("3.1416") - HIGH < Q("3.1416") - LOW < Q(".00001")
    prev, total = t - Q("3.1416"), Q(0)
    for j in range(1, 10):
        x, y = Q(196-j*j, 196+j*j), Q(28*j, 196+j*j)
        assert x*x + y*y == 1 and t*x > HIGH/2
        m = Q(196-j*(j-1), 14*(2*j-1))
        z = t*x - Q("3.1416")
        total += m * (p6(prev) + prev**8/40320 - p6(z) + Q(".00002"))
        total = Q(ceil(total * 10000), 10000)
        prev = z
    assert total <= bound
    assert Q("1.570795") < LOW/2
    sine = 1 - (t*x - Q("1.570795"))**2/2
    assert t*width - t*y*sine + total < 0


def scalars():
    # Machin's formula, then the lower vertical comparison.
    assert LOW < 16*atan_sum(Q(1, 5), 5) - 4*atan_sum(Q(1, 239), 2)
    assert HIGH > 16*atan_sum(Q(1, 5), 6) - 4*atan_sum(Q(1, 239), 1)
    t = Q("2.84")
    q = HIGH/(2*t)
    assert (q/2)**2 + Q(".96")**2 < 1 and q*q + Q(".83")**2 < 1
    assert (3+Q(".42")) * (1+Q(".42")**2) > 4
    assert LOW-t - (HIGH-t)**3/6 > Q(".28")
    assert 0 < H*t-HIGH < H*t-LOW < Q(".15")
    assert 2*Q(".7")**2 < 1
    assert Q(".83")+Q(".13")*Q(".7")-1+Q(".58")*Q(".28")-Q(".42")*Q(".15") > 0
    axial(Q("4.15"), 1, H, Q("-1.0855"))
    axial(Q("3.87"), H, 1, Q("-.3603"))

    # Two short chords and the triangle above the square.
    assert 3*H**2 > 4 and 3*Q(".578")**2 > 1
    assert Q(".578")*(H-1)/2 < Q(".045")
    t, u = Q("2.29"), Q(".344")
    assert HIGH/(4*t) < u and 1/u > Q("2.9")
    for j, y in enumerate(("1.41", "1.37", "1.23")):
        assert (j*u)**2 + Q(y)**2 < 2
    assert 3*LOW/2-2*t - (3*HIGH/2-2*t)**3/6 > Q(".12")
    assert Q("1.23")*t + Q(".11")/u + Q(".12")-2*t+LOW/2-Q(".045")*t**2 > 0

    # Endpoints for the tent inequalities at the upper diagonal frequency.
    t, c = Q("3.32"), Q(".65")
    assert Q("4.69")**2 < 2*t*t and 2*HIGH-Q("4.69") < Q("1.6")
    assert 1-Q("1.6")**2/6 > Q(".5")
    assert HIGH/2-2*c < Q(".271") and Q(".271")**3/6 < Q(".01")
    assert LOW/2-Q(".35")*Q("1.6")-Q(".01") > 1
    v = Q(".75")
    assert v-v**3/6 > c and Q(".5")-v**2/48 > Q(".485")
    assert 2*Q(".485")**2 > Q(".47") and 1/(4*Q(".47")) < Q(".54")
    assert Q(".54")*c < 2*t-2*HIGH
    assert -1+(t-LOW)**2/2+c*(2*HIGH-t) < 1


@lru_cache(None)
def cos_upper(x):
    return sum((-1)**j * x**(2*j) / factorial(2*j) for j in range(17))


def upper(lo, hi, a, b):
    if b*hi >= Q("6.28"):
        return 1
    return max(cos_upper(a*lo), cos_upper(b*hi))


def visit(x, X, y, Y, depth):
    if X*X+Y*Y < 1 or (y > 1 and (3+x)*(x*x+y*y) > 4):
        return 1, depth
    axes = upper(x, X, Q("3.14"), Q("4.15")) + upper(y, Y, Q("2.84"), Q("3.87"))
    lo, hi = Q("2.29"), Q("3.32")
    plus = upper(x+y, X+Y, lo, hi)
    minus = upper(max(0, y-X, x-Y), max(Y-x, X-y), lo, hi)
    if 2*axes + plus + minus < 0:
        return 1, depth
    assert depth < 9, (x, X, y, Y)
    a, b = (x+X)/2, (y+Y)/2
    children = [visit(u, U, v, V, depth+1)
                for u, U in [(x, a), (a, X)] for v, V in [(y, b), (b, Y)]]
    return sum(n for n, _ in children), max(k for _, k in children)


if __name__ == "__main__":
    scalars()
    leaves, depth = visit(Q(0), Q(1), Q(0), H, 0)
    assert (leaves, depth) == (388, 9)
    print(f"Scalar bounds verified, {leaves} terminal rectangles at depth <= {depth}")
