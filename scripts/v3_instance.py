"""Numbers and checks for the instance appendix (Appendix F, prop:g-instance) and for the assumption
section (Section 17).

Run with `python3 -I v3_instance.py`; the output is v3_instance.out next
to this file. Standard library only.

Local notation of the appendix: b = bit length of |G| (b >= 24), F = b^2, T = b^4; the conductor has
F bits, the characteristic has T bits; the orientation is read on the 2^(32F)-torsion; the torsion
level of the interpolation is M, the least power of two >= 2^1024 (T+2)^2; the abelian varieties have
dimension 32 and are embedded by the 66th power of a principal symmetric bundle (66^32 coordinates);
the final embedding uses the 132nd power (132^32 coordinates).

Parts:
  A. exact identities for E0: y^2 = x^3 - 35x - 98 in Q(sqrt(-7));
  B. numeric checks over F_{p^2} for a small prime p = 3 mod 4 inert in Q(sqrt(-7)): the explicit
     endomorphism theta, theta^2 - theta + 2 = 0, pi theta = (1 - theta) pi, pi^2 = -p, the halving
     formula, the canonical model and its twist;
  C. the quaternion matrices of the splitting: X^T X = u I, X^T Y = Y X^T, odd entries per row = u mod 4;
  D. inequalities used in the appendix, for every b >= 24 (checked on a range and argued monotone);
  E. the cost counts of the resource lemma, and the cruder cap (2^4096 (T+2))^(10^7 (66^32+1));
  F. the encoding length, and the scale of the parameters of Part II (exact integer arithmetic).
"""
from fractions import Fraction as Fr
import math
import random

random.seed(20261215)
out = []
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s)
    out.append(s)

# ------------------------------------------------------------------ A. exact identities in Q(sqrt -7)
class Q7:
    """a + b*s with s^2 = -7, exact rationals."""
    def __init__(s, a, b=0): s.a = Fr(a); s.b = Fr(b)
    def _c(o): return o if isinstance(o, Q7) else Q7(o)
    def __add__(s, o): o = Q7._c(o); return Q7(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __neg__(s): return Q7(-s.a, -s.b)
    def __sub__(s, o): return s + (-Q7._c(o))
    def __rsub__(s, o): return Q7._c(o) - s
    def __mul__(s, o): o = Q7._c(o); return Q7(s.a*o.a - 7*s.b*o.b, s.a*o.b + s.b*o.a)
    __rmul__ = __mul__
    def __pow__(s, n):
        r = Q7(1)
        for _ in range(n): r = r*s
        return r
    def __eq__(s, o): o = Q7._c(o); return s.a == o.a and s.b == o.b
    def __repr__(s): return f"{s.a}+{s.b}*sqrt(-7)"

say("A. Exact identities in Q(sqrt(-7))")
s7 = Q7(0, 1)
c1 = (s7 - 7)*Q7(Fr(1, 2))          # root (-7+sqrt(-7))/2 of x^3-35x-98
th = (s7 + 1)*Q7(Fr(1, 2))          # vartheta
a2 = 3*c1                           # after x -> x + c1: y^2 = x^3 + a2 x^2 + a4 x
a4 = 3*c1**2 - 35
say("  c1 is a root of x^3-35x-98:", c1**3 - 35*c1 - 98 == 0, "; 7 is a root:", Q7(343 - 245 - 98) == 0)
say("  translated constant term vanishes:", c1**3 - 35*c1 - 98 == 0)
say("  vartheta^2 - vartheta + 2 = 0:", th**2 - th + 2 == 0)
say("  a4 =", a4, "; a2 =", a2)
# image curve of the 2-isogeny: Y^2 = X^3 - 2 a2 X^2 + (a2^2 - 4 a4) X; shift X = X' + 2 c1
A1 = Q7(0); A2c = -2*a2; A4c = a2**2 - 4*a4
# X = X'+u: X^3 + A2 X^2 + A4 X -> X'^3 + (3u + A2) X'^2 + (3u^2 + 2 A2 u + A4) X' + (u^3 + A2 u^2 + A4 u)
u = 2*c1
say("  shift by 2 c1 kills the X'^2 term:", 3*u + A2c == 0)
coef1 = 3*u**2 + 2*A2c*u + A4c
coef0 = u**3 + A2c*u**2 + A4c*u
say("  linear coefficient == 140-15 c1^2 == -35 vartheta^4:", coef1 == 140 - 15*c1**2, coef1 == -35*th**4)
say("  constant coefficient == 280 c1 - 22 c1^3 == -98 vartheta^6:", coef0 == 280*c1 - 22*c1**3, coef0 == -98*th**6)
A, C = Fr(-35), Fr(-98)
say("  j(E0) =", 1728*4*A**3/(4*A**3 + 27*C**2), "; discriminant -16(4A^3+27C^2) =", -16*(4*A**3 + 27*C**2))

# ------------------------------------------------------------------ B. numeric checks over F_{p^2}
def isprime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True
P = next(n for n in range(10**4, 10**5) if isprime(n) and n % 4 == 3 and n % 7 in (3, 5, 6))

class Fp2:
    """F_P[s]/(s^2+7)."""
    def __init__(s, a, b=0): s.a = a % P; s.b = b % P
    def _c(o): return o if isinstance(o, Fp2) else Fp2(o)
    def __add__(s, o): o = Fp2._c(o); return Fp2(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __neg__(s): return Fp2(-s.a, -s.b)
    def __sub__(s, o): o = Fp2._c(o); return Fp2(s.a - o.a, s.b - o.b)
    def __rsub__(s, o): return Fp2._c(o) - s
    def __mul__(s, o): o = Fp2._c(o); return Fp2(s.a*o.a - 7*s.b*o.b, s.a*o.b + s.b*o.a)
    __rmul__ = __mul__
    def __pow__(s, n):
        r, x = Fp2(1), s
        while n:
            if n & 1: r = r*x
            x = x*x; n >>= 1
        return r
    def inv(s):
        nm = (s.a*s.a + 7*s.b*s.b) % P
        ni = pow(nm, P - 2, P)
        return Fp2(s.a*ni, -s.b*ni)
    def __truediv__(s, o): return s*Fp2._c(o).inv()
    def __eq__(s, o): o = Fp2._c(o); return s.a == o.a and s.b == o.b
    def __hash__(s): return hash((s.a, s.b))
    def zero(s): return s.a == 0 and s.b == 0
    def frob(s): return Fp2(s.a, -s.b)          # x -> x^P (P inert)
    def is_square(s): return s.zero() or s**((P*P - 1)//2) == 1
    def sqrt(s):
        if s.zero(): return Fp2(0)
        if not s.is_square(): return None
        q, e = P*P - 1, 0
        while q % 2 == 0: q //= 2; e += 1
        z = Fp2(2, 1)
        while z.is_square(): z = Fp2(random.randrange(P), random.randrange(P))
        m, c, t, r = e, z**q, s**q, s**((q + 1)//2)
        while not t == 1:
            i, t2 = 0, t
            while not t2 == 1: t2 = t2*t2; i += 1
            b = c**(2**(m - i - 1)); m = i; c = b*b; t = t*c; r = r*b
        return r

class Curve:
    """short Weierstrass y^2 = x^3 + A x + C over F_{P^2}; None is the origin."""
    def __init__(s, A, C): s.A = Fp2._c(A); s.C = Fp2._c(C)
    def on(s, Pt): return Pt is None or Pt[1]*Pt[1] == Pt[0]**3 + s.A*Pt[0] + s.C
    def add(s, Pt, Qt):
        if Pt is None: return Qt
        if Qt is None: return Pt
        (x1, y1), (x2, y2) = Pt, Qt
        if x1 == x2:
            if (y1 + y2).zero(): return None
            lam = (3*x1*x1 + s.A)/(2*y1)
        else:
            lam = (y2 - y1)/(x2 - x1)
        x3 = lam*lam - x1 - x2
        return (x3, lam*(x1 - x3) - y1)
    def neg(s, Pt): return None if Pt is None else (Pt[0], -Pt[1])
    def mul(s, n, Pt):
        if n < 0: return s.mul(-n, s.neg(Pt))
        R, X = None, Pt
        while n:
            if n & 1: R = s.add(R, X)
            X = s.add(X, X); n >>= 1
        return R
    def rand(s):
        while True:
            x = Fp2(random.randrange(P), random.randrange(P))
            y = (x**3 + s.A*x + s.C).sqrt()
            if y is not None: return (x, y)

say("")
say("B. Numeric checks over F_{p^2}, p =", P, "(p = 3 mod 4, inert in Q(sqrt(-7)))")
E0 = Curve(-35, -98)
s7k = Fp2(0, 1)
c1k = (s7k - 7)/2
thk = (s7k + 1)/2
a4k = 3*c1k*c1k - 35
def theta(Pt):
    if Pt is None: return None
    x, y = Pt
    d = x - c1k
    if d.zero(): return None                     # the kernel point (c1, 0)
    return ((x + a4k/d)/(thk*thk), y*(1 - a4k/(d*d))/(thk**3))
def frob(Pt): return None if Pt is None else (Pt[0].frob(), Pt[1].frob())
ok_on = ok_add = ok_ch = ok_pi = ok_pi2 = True
for _ in range(40):
    Pt, Qt = E0.rand(), E0.rand()
    tP = theta(Pt)
    ok_on &= E0.on(tP)
    ok_add &= theta(E0.add(Pt, Qt)) == E0.add(theta(Pt), theta(Qt))
    # theta^2 - theta + 2 = 0
    ok_ch &= E0.add(E0.add(theta(tP), E0.neg(tP)), E0.mul(2, Pt)) is None
    # pi theta = (1 - theta) pi
    ok_pi &= frob(tP) == E0.add(frob(Pt), E0.neg(theta(frob(Pt))))
    # pi^2 = [-p]
    ok_pi2 &= frob(frob(Pt)) == E0.mul(-P, Pt)
say("  theta maps E0 to E0:", ok_on, "; additive:", ok_add)
say("  theta^2 - theta + 2 = 0 on points:", ok_ch, "; pi theta = (1-theta) pi:", ok_pi, "; pi^2 = [-p]:", ok_pi2)
say("  (p+1)-torsion is rational (random points killed by p+1):",
    all(E0.mul(P + 1, E0.rand()) is None for _ in range(10)))
# halving formula on E0 (all of E0[2] rational): roots of x^3-35x-98 are 7, c1, conj(c1)
roots = [Fp2(7), c1k, c1k.frob()]
ok_half = True
for _ in range(20):
    Q2 = E0.mul(2, E0.rand())
    if Q2 is None: continue
    x0, y0 = Q2
    found = False
    sq = [(x0 - r).sqrt() for r in roots]
    if any(v is None for v in sq): ok_half = False; continue
    for sg in range(8):
        s = [sq[i] if (sg >> i) & 1 == 0 else -sq[i] for i in range(3)]
        if not (s[0]*s[1]*s[2] == -y0): continue
        sp = s[0]*s[1] + s[0]*s[2] + s[1]*s[2]
        H = (x0 + sp, -y0 - sp*(s[0] + s[1] + s[2]))
        if E0.on(H) and E0.mul(2, H) == Q2: found = True; break
    ok_half &= found
say("  halving formula gives a half of 2Q in all trials:", ok_half)
# canonical model and twist: y^2 = x^3 + 3 c w^2 x + 2 c w^3, c = j/(1728-j), w in {1, 2+sqrt(-7)}
j0 = Fp2(-3375)
cj = j0/(Fp2(1728) - j0)
w2 = Fp2(2, 1)
say("  2+sqrt(-7) is a non-square in F_{p^2}:", not w2.is_square(), "(norm 11; 11 mod p square:", pow(11, (P - 1)//2, P) == 1, ")")
ok_j = True
twist_ok = []
for w in (Fp2(1), w2):
    Ac, Cc = 3*cj*w*w, 2*cj*w**3
    jj = Fp2(1728)*4*Ac**3/(4*Ac**3 + 27*Cc*Cc)
    ok_j &= jj == j0
    Ec = Curve(Ac, Cc)
    twist_ok.append(all(Ec.mul(P + 1, Ec.rand()) is None for _ in range(5)))
say("  both canonical models have j = -3375:", ok_j, "; Frobenius [-p] (p+1 kills points) on model w=1, w=2+sqrt(-7):", twist_ok)

# ------------------------------------------------------------------ C. quaternion matrices
say("")
say("C. Quaternion matrices of the splitting")
def lmat(a, b, c, d):
    # left multiplication by a + b i + c j + d k on (1, i, j, k) coordinates
    return [[a, -b, -c, -d], [b, a, -d, c], [c, d, a, -b], [d, -c, b, a]]
def mm(X, Y): return [[sum(X[i][k]*Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))] for i in range(len(X))]
def tr(X): return [list(r) for r in zip(*X)]
def kron(X, Y): return [[X[i//len(Y)][j//len(Y[0])]*Y[i % len(Y)][j % len(Y[0])] for j in range(len(X[0])*len(Y[0]))] for i in range(len(X)*len(Y))]
def eye(n): return [[int(i == j) for j in range(n)] for i in range(n)]
ok_q = True; ok_odd = True
for _ in range(30):
    q1 = [random.randrange(-50, 51) for _ in range(4)]
    q2 = [random.randrange(-50, 51) for _ in range(4)]
    u1, u2 = sum(x*x for x in q1), sum(x*x for x in q2)
    X1, X2 = lmat(*q1), lmat(*q2)
    X, Y = kron(X1, eye(4)), kron(eye(4), X2)
    ok_q &= mm(tr(X), X) == [[u1*v for v in r] for r in eye(16)]
    ok_q &= mm(Y, tr(Y)) == [[u2*v for v in r] for r in eye(16)]
    ok_q &= mm(tr(X), Y) == mm(Y, tr(X))
    for row in X: ok_odd &= sum(v % 2 for v in row) % 4 == u1 % 4
    for row in tr(Y): ok_odd &= sum(v % 2 for v in row) % 4 == u2 % 4
say("  X^T X = u1 I, Y Y^T = u2 I, X^T Y = Y X^T (16x16):", ok_q)
say("  odd entries per row of X (of Y^T) = u1 (u2) mod 4:", ok_odd)

# ------------------------------------------------------------------ D. inequalities for b >= 24
say("")
say("D. Inequalities of the appendix, for b in [24, 4000] (all sides are monotone in b beyond)")
def Mlev(T):
    m = 1
    while m < 2**1024*(T + 2)**2: m *= 2
    return m
fact32 = math.factorial(32)
ok = {k: True for k in ["M<=2^(32F)", "M^2>2max(2,32T)32!132^32", "M^(1/16)>132^2+1", "d1d2(action)<2^(32F-3)<2^(T-1)",
                        "2^(32F)>8*2^24*2^(8F)", "setup primes < 32T", "setup steps <= T", "8f^2<2^(64F)", "8f^2<p",
                        "Tz range j-1>=12U0 (j=T)"]}
first_tz = None
for b in range(24, 4001):
    F, T = b*b, b**4
    M = Mlev(T)
    lM = M.bit_length() - 1
    ok["M<=2^(32F)"] &= lM <= 32*F
    ok["M^2>2max(2,32T)32!132^32"] &= 2*lM > math.log2(2*max(2, 32*T)) + math.log2(fact32) + 32*math.log2(132)
    ok["M^(1/16)>132^2+1"] &= lM/16 > math.log2(132**2 + 1)
    # action: d1 < 64 f^2, d2 < 64 d1^2 f^2, f < 2^F
    ok["d1d2(action)<2^(32F-3)<2^(T-1)"] &= (6 + 2*F) + (6 + 2*(6 + 2*F) + 2*F) <= 32*F - 3 and 32*F - 3 < T - 1
    ok["2^(32F)>8*2^24*2^(8F)"] &= 32*F > 27 + 8*F
    # setup: product of the primes in (16T, 32T] (lem:dyadic-primes, x = 16T) exceeds p d1 d2 * 8 d1 d2 < 2^(3T+6)
    x = 16*T
    ok["setup primes < 32T"] &= 2*x/3 - (math.sqrt(2*x) + 1)*math.log2(2*x) > 3*T + 6
    ok["setup steps <= T"] &= (T + 4)/math.log2(3) + 1 <= T
    ok["8f^2<2^(64F)"] &= 3 + 2*F < 64*F
    ok["8f^2<p"] &= 3 + 2*F < T - 1
    if first_tz is None and T - 1 >= 12*(65*F + 11) and F - 1 >= 12*(b + 6): first_tz = b
for k, v in ok.items():
    if k != "Tz range j-1>=12U0 (j=T)": say(f"  {k}: {v}")
say("  first b with j-1 >= 12 U0 at both stages (F-1 >= 12(b+6), T-1 >= 12(65F+11)):", first_tz)
say("  prime bound check at b=24: T =", 24**4, "; 32T =", 32*24**4)

# ------------------------------------------------------------------ E. costs
say("")
say("E. Cost counts (log2 of the constant factor, exponent of (T+2)); field operations times bit cost")
N0 = 66**32                  # coordinates of the 66th power
N1 = 132**32                 # coordinates of the 132nd power
a = 32
lg = math.log2
# M <= 2^1025 (T+2)^2
def Mpow(e): return (1025*e, 2*e)          # M^e <= 2^(1025 e) (T+2)^(2e)
def mul(*ts): return (sum(t[0] for t in ts), sum(t[1] for t in ts))
def cst(c): return (lg(c), 0)
def Tp(d, c=1.0): return (lg(c), d)        # c (T+2)^d
# field operation in an extension of degree n < 32T of F_{p^2}: <= 1000 n^2 T^2 <= 2^20 (T+2)^4 bit operations;
# in F_{p^2} itself: <= 1000 T^2.
fop_setup = (lg(1000*32**2), 4)
fop_k = (lg(1000), 2)
# n(l) = (66 l)^32 with l < 32 T  =>  n(l) <= (2112 (T+2))^32
def nl_setup(e): return (32*e*lg(2112), 32*e)
nl_act = lambda e: (32*e*lg(132), 0)       # l = 2
steps_setup = Tp(1)                        # at most T prime steps
steps_act = Tp(0.5, 32)                    # 32 F = 32 sqrt(T) steps
terms = {}
# (1) linear systems for the translation matrices: (a+1) generators per step, unknowns n^2, equations M^64 n^2 / 2,
#     elimination <= equations * unknowns^2
terms["setup: translation systems"] = mul(steps_setup, cst(a + 1), Mpow(64), nl_setup(6), fop_setup)
terms["action: translation systems"] = mul(steps_act, cst(a + 1), Mpow(64), nl_act(6), fop_k)
# (2) monomial bases degree by degree: sum_{j<=l} N0 n(j-1) n(j) M^64 <= l N0 n(l)^2 M^64
terms["setup: monomial bases"] = mul(steps_setup, Tp(1, 32), cst(N0), nl_setup(2), Mpow(64), fop_setup)
terms["action: monomial bases"] = mul(steps_act, cst(2*N0), nl_act(2), Mpow(64), fop_k)
# (3) points along the chain: per step (M^96 combinations + 32 M^64 translates) through <= steps maps,
#     each map <= (l + N0) n(l) <= 2 N0 n(l) operations, plus 32 N0 + 2^13 for the first coordinates
terms["setup: points along the chain"] = mul(steps_setup, steps_setup, cst(2), Mpow(96), cst(2*N0 + 2**13), nl_setup(1), fop_setup)
terms["action: points along the chain"] = mul(steps_act, steps_act, cst(2), Mpow(96), cst(2*N0 + 2**13), nl_act(1), fop_k)
# (4) normalisation and invariant spaces: per step per generator <= (2 log l + 40) n^3
terms["setup: normalisation"] = mul(steps_setup, cst(a + 1), Tp(0, 2*lg(32*331776) + 40), nl_setup(3), fop_setup)
# (5) recovery of the factors (once): ordered pairs M^128, each subgroup M^2 vectors of N1 coordinates, rank <= N1
terms["recovery: factor test"] = mul(Mpow(130), cst(N1**2), fop_k)
# final squaring: N0^2 candidate monomials on M^64 points, rank N1
terms["recovery: final squaring"] = mul(cst(N0**2), Mpow(64), cst(N1), fop_k)
for k, v in terms.items():
    say(f"  {k:34s} <= 2^{v[0]:10.1f} (T+2)^{v[1]:6.1f}")
def total(keys):
    c = max(terms[k][0] for k in keys); d = max(terms[k][1] for k in keys)
    return (c + lg(len(keys)), d)
tS = total([k for k in terms if not k.startswith("action")])
tA = total([k for k in terms if not k.startswith("setup")])
say(f"  Setup (dominant terms, plus a polynomial of degree < 40 for primes, searches, four squares):"
    f" <= 2^{tS[0]:.1f} (T+2)^{tS[1]:.1f}")
say(f"  One action: <= 2^{tA[0]:.1f} (T+2)^{tA[1]:.1f}")
# The lower-order work (prime sampling with AKS tests, extension fields, bases of l-torsion, four squares,
# canonical models) is a polynomial in T of degree below 40 for all sufficiently large T, so twice the maximum
# of the dominant terms covers it.
say("  Stated bound: 2^(1.4e5) (T+2)^330 covers both, with a factor 2 for the lower-order work:",
    tS[0] + 1 < 1.4e5 and tS[1] <= 330 and tA[0] + 1 < 1.4e5 and tA[1] <= 330)
say(f"  in b: (T+2)^330 = (b^4+2)^330, about b^1320; 2^1.4e5 = 10^{1.4e5*math.log10(2):.0f}")
# the cruder cap: all monomials of degree l enumerated, (l+1)^N0 candidates, l <= 2048 T^2 as in the source
capdeg = 10**7*(N0 + 1)
say("")
say("  66^32 =", f"{N0:.4e}", "; 132^32 =", f"{N1:.4e}", "; 32! =", f"{fact32:.4e}")
say("  Cap (2^4096 (T+2))^(10^7 (66^32+1)): degree 10^7(66^32+1) =", f"{capdeg:.4e}",
    "; constant 2^(4096*10^7*(66^32+1)) = 2^", f"{4096*capdeg:.4e}")
# crude count: (a+1) T M^96 (l+1)^(6 N0) field ops with l+1 <= 2^11 (T+2)^2, field op <= 2^32 (T+2)^6
crude = mul(cst(a + 1), Tp(1), Mpow(96), (66*N0, 12*N0), (32, 6))
say(f"  Crude count with all monomials: <= 2^{crude[0]:.4e} (T+2)^{crude[1]:.4e}; below the cap:",
    crude[0] < 4096*capdeg and crude[1] < capdeg)

# ------------------------------------------------------------------ F. encoding length, scale
say("")
say("F. Encoding length and scale")
say("  encoding: j (2T bits) + two points (1 bit + 4T bits each) = 10T + 2 bits")
# Exact integer arithmetic: ceil(log2 x) = (x-1).bit_length() for x >= 1, and the integer
# ceiling of a square root; the earlier float version rounded log2(2^128+2) down to 128.
def clog2(x): return (x - 1).bit_length()
def csqrt(x):
    r = math.isqrt(x)
    return r if r*r == x else r + 1
def sched(lam):
    v = clog2(lam + 2); e = clog2(v); w = max(4, csqrt(e))
    return v, e, w, 2**(e*w) + 8
for lam_exp in (64, 128, 1024):
    for lam in (2**lam_exp - 2, 2**lam_exp):
        v, e, w, B = sched(lam)
        lam_s = f"2^{lam_exp}-2" if lam != 2**lam_exp else f"2^{lam_exp}"
        say(f"  lambda = {lam_s}: v = {v}, e = {e}, w = {w}, b = 2^{e*w}+8, log2 b = {lg(B):.2f}, "
            f"T = b^4 (the bit length of the characteristic) = 2^{math.log2(B**4):.4f}")
say("  fop_k = 1000 T^2 <= 2^10 (T+2)^2 (the cost of an operation in F_{p^2} stated in lem:gi-cost):", 1000 <= 2**10)

with open(__file__.replace(".py", ".out"), "w") as fh:
    fh.write("\n".join(out) + "\n")
