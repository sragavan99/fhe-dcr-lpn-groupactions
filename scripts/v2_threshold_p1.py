#!/usr/bin/env python3
"""Part I: the threshold of rem:galactic, and the constants of lem:prime-counts.

Exact integer arithmetic throughout; floating point is used only to print logarithms.

Run (from any directory):   python3 -I v2_threshold_p1.py > v2_threshold_p1.out

Part A. For a template (alpha, theta, delta') and every integer v = ceil(log(lambda+2)) with
1 <= v <= 2^KMAX, decide whether all ten parameter tests of def:setup-tests (Section 8 of
the paper) pass, with the parameters of def:params. Report the least v_1 at which all ten
pass; every v < v_1 is certified to fail some test.

Method. On a range of v on which n_* = 2^m is constant, every n_r, d_r, tau_r, w_r depends only on
the index of r among the odd primes, while t, K_*, y, T, y', |R| (R is an initial segment of the
odd primes), Gamma, H, B_0, Xi, W_r, g_r, V are non-decreasing in v. The left side of test (7),
S(v) = sum_r g_r * ceil(log(3 d_r (r-1) / g_r)), need not be monotone (the ceiling falls when g_r
grows), so on [a, b] inside such a range we use
   S_min = sum_{r in R(a)} g_r(a) * ceil(log(3 d_r (r-1) / g_r(b)))   <= S(v),
   S_max = sum_{r in R(b)} g_r(b) * ceil(log(3 d_r (r-1) / g_r^lo))  >= S(v),
where g_r^lo is g_r computed with the Xi of a (a lower bound for g_r(v) whenever r is in R(v)).
Test (7) fails on all of [a, b] if S_min > b. All ten tests pass on all of [a, b] if every
left side taken at b and every right side taken at a satisfy them (S_max <= a for test (7)).
Otherwise [a, b] is bisected, down to single integers, which are decided exactly.
Test (3): its CRT part is decided by the prime-product bound of lem:dyadic-primes (sufficient);
its small-prime part exactly. Test (9) uses J <= 2^S (lem:admissible), so
ceil(log(J + K_*^2 + 2)) <= max(S, ceil(log(K_*^2 + 2))) + 1; a point where this does not decide
test (9) raises an error (none occurs).

Part B. The numerical inequalities in the proof of lem:prime-counts (Appendix A).
"""
import sys
from fractions import Fraction
from math import isqrt, log2

sys.setrecursionlimit(10000)

# ---------------------------------------------------------------- integer helpers

def clog2(x):
    """ceil(log2(x)) for an integer x >= 1."""
    assert x >= 1
    return (x - 1).bit_length()


def ceildiv(a, b):
    return -((-a) // b)


def clog2_ratio(a, b):
    """ceil(log2(a/b)) for integers a >= b >= 1 (2^k >= a/b iff 2^k >= ceil(a/b))."""
    assert a >= b >= 1
    return clog2(ceildiv(a, b))


def iroot_floor(x, k):
    """floor(x^(1/k)) for integers x >= 0, k >= 1 (Newton's method)."""
    if x < 2 or k == 1:
        return x
    y = 1 << ((x.bit_length() + k - 1) // k)  # y >= root
    while True:
        z = ((k - 1) * y + x // y ** (k - 1)) // k
        if z >= y:
            break
        y = z
    while y ** k > x:
        y -= 1
    while (y + 1) ** k <= x:
        y += 1
    return y


def iroot_ceil(x, k):
    y = iroot_floor(x, k)
    return y if y ** k == x else y + 1


def ceil_pow(v, e):
    """ceil(v^e) for an integer v >= 1 and a rational e = p/q >= 0."""
    return iroot_ceil(v ** e.numerator, e.denominator)


def ceil_sqrt_frac(a, b):
    """least integer x >= 0 with x^2 >= a/b, for integers a >= 0, b >= 1."""
    x = isqrt(a // b)
    while b * x * x < a:
        x += 1
    while x > 0 and b * (x - 1) * (x - 1) >= a:
        x -= 1
    return x


def L2(x):
    """log2 of a positive integer, for printing only."""
    b = x.bit_length()
    return log2(x) if b < 1000 else b - 1000 + log2(x >> (b - 1000))

# ---------------------------------------------------------------- odd primes

def odd_primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(3, n + 1) if s[i]]


ODD = odd_primes_upto(200000)
PROD = []          # PROD[k] = product of the first k+1 odd primes, extended lazily
def prod_first(k):
    """product of the first k odd primes (k >= 0)."""
    while len(PROD) < k:
        PROD.append((PROD[-1] if PROD else 1) * ODD[len(PROD)])
    return PROD[k - 1] if k else 1


def first_k_exceeding(T):
    """least k with (product of the first k odd primes) > T."""
    k = 1
    while prod_first(k) <= T:
        k += 1
        assert k < len(ODD), 'prime table too short'
    return k


def count_odd_primes_below(x):
    """number of odd primes < x (x <= 200000 is enough here; beyond it, the table length)."""
    lo, hi = 0, len(ODD)
    while lo < hi:
        mid = (lo + hi) // 2
        if ODD[mid] < x:
            lo = mid + 1
        else:
            hi = mid
    return lo

# ---------------------------------------------------------------- parameters (def:params)

class Template:
    def __init__(self, name, alpha, theta, dp):
        self.name, self.alpha, self.theta, self.dp = name, Fraction(alpha), Fraction(theta), Fraction(dp)


def nstar(v, tm):
    """n_* = 2^{ceil(log(2 ceil(v^alpha)))}."""
    return 1 << clog2(2 * ceil_pow(v, tm.alpha))


def tau_exp(n, r, dp):
    """the integer e with tau = 2^e the least power of two >= (r/(r-1)) n^(-dp), dp = p/q.
    2^e >= r/((r-1) n^{p/q})  iff  2^{eq} (r-1)^q n^p >= r^q."""
    p, q = dp.numerator, dp.denominator
    lhs0 = (r - 1) ** q * n ** p
    rhs = r ** q

    def ok(e):
        return (lhs0 << (e * q)) >= rhs if e >= 0 else lhs0 >= (rhs << (-e * q))
    # start near the answer (bit lengths give log2(rhs/lhs0) within 1), then step to the exact value
    e = -((-(rhs.bit_length() - lhs0.bit_length())) // q) - 2
    while not ok(e):
        e += 1
    while ok(e - 1):
        e -= 1
    return e


def wcap(d, r, e):
    """w_r = ceil(2 d tau (1 - 1/r)) with tau = 2^e."""
    num = 2 * d * (r - 1)
    return ceildiv(num << e, r) if e >= 0 else ceildiv(num, r << (-e))


def base(v, tm):
    """Parameters that do not depend on the individual small primes."""
    P = {'v': v}
    t = ceil_pow(v, tm.theta)
    P['t'] = t
    Ks = (1 << 14) * t * t
    P['Ks'] = Ks
    y = 1 << clog2(4096 * t * t)
    P['y'] = y
    T = 4 * t * (2 * y - 2)
    P['T'] = T
    yp = 1 << clog2(128 * (64 + clog2(T + 2)) ** 2)
    P['yp'] = yp
    k_need = first_k_exceeding(T)
    k_cap = count_odd_primes_below(2 * yp)
    P['nR'] = min(k_need, k_cap)
    P['R_ok'] = k_need <= k_cap            # product of R exceeds T
    P['k_need'] = k_need
    P['k_cap'] = k_cap
    P['ns'] = nstar(v, tm)
    fa = clog2(64 * (t + 1))
    Lam = 16 * t * t + 1
    Gamma = 9 * fa ** 3 + 1
    H = 1201 * t * Lam ** 3 * Gamma
    P['Gamma'], P['H'], P['B0'] = Gamma, H, 16 * (Ks + 4)
    P['ell'] = clog2((1 << 14) * H * Ks * P['nR'])      # ceil(log Xi)
    return P


def per_prime(i, ns, ell, tm):
    """(r, d_r, tau exponent, w_r, W_r, g_r) for the i-th odd prime (i from 0)."""
    r = ODD[i]
    n = ns + i
    d = 4 * n + 1
    e = tau_exp(n, r, tm.dp)
    w = wcap(d, r, e)
    W = (r - 1) // 2 + r * ceil_sqrt_frac(7 * w * ell, 20)
    g = min(4 * W, w, d)
    return r, d, e, w, W, g


def S_exact(P, tm):
    """left side of test (7) at one v, and V."""
    S = 0
    V = 0
    taumax = None
    for i in range(P['nR']):
        r, d, e, w, W, g = per_prime(i, P['ns'], P['ell'], tm)
        S += g * clog2_ratio(3 * d * (r - 1), g)
        V += d * (r - 1)
        taumax = e if taumax is None else max(taumax, e)
    return S, V, taumax


def crt_ok(P):
    """Sufficient check for the CRT part of test (3): by lem:dyadic-primes the primes in [y,2y)
    have log-product >= 2y/3 - (sqrt(2y)+1) log(2y); require it to exceed 4t(4t+ceil(log(K_*+1)))."""
    y, t, Ks = P['y'], P['t'], P['Ks']
    if y < 4:
        return False
    m1 = (2 * y).bit_length() - 1              # log2(2y), exact: y is a power of two
    s = iroot_ceil(2 * y, 2)                   # >= sqrt(2y)
    need = 4 * t * (4 * t + clog2(Ks + 1))
    return 2 * y - 3 * (s + 1) * m1 > 3 * need


def tests_at(v, tm):
    """Decide all ten tests at one v. Returns (list of failing tests, info)."""
    P = base(v, tm)
    S, V, emax = S_exact(P, tm)
    t, Ks = P['t'], P['Ks']
    fail = []
    if t < 64:
        fail.append(1)
    if not Ks.bit_length() <= t - 1:          # K_* < 2^{t-1}
        fail.append(2)
    if not (P['R_ok'] and crt_ok(P)):
        fail.append(3)
    if not P['nR'] < P['ns']:
        fail.append(4)
    if not 4 * t <= 2 * P['ns'] + 1:          # the smallest n_r is n_*
        fail.append(5)
    if not emax <= -4:                         # tau_r < 1/8 iff tau_r <= 1/16 (powers of two)
        fail.append(6)
    if not S <= v:
        fail.append(7)
    if not (8 * Ks).bit_length() <= 4 * t - 4:  # K_*/N_*^2 < 1/8
        fail.append(8)
    # test (9)
    left9_base = (P['Gamma'] + 1) * clog2(P['B0'] + 1) + 6
    if 7 not in fail:
        jb = max(S, clog2(Ks * Ks + 2)) + 1    # >= ceil(log(J + K_*^2 + 2)) as J <= 2^S
        ok9 = Ks.bit_length() <= 2 * t - 2 and left9_base + jb <= 2 * t - 2
        if not ok9:
            # J is not computed; this would need a finer bound
            if not Ks.bit_length() <= 2 * t - 2 or left9_base > 2 * t - 2:
                fail.append(9)
            else:
                raise RuntimeError('test (9) undecided at v=%d' % v)
    else:
        if not (Ks.bit_length() <= 2 * t - 2 and left9_base <= 2 * t - 2):
            fail.append(9)
        # otherwise test (9) is not needed: test (7) already fails
    if not (3 * P['H'] * Ks * V * 4096).bit_length() <= t * t:   # 3 H K_* V 2^{-t^2} < 1/4096
        fail.append(10)
    P['S'], P['V'], P['emax'] = S, V, emax
    return fail, P

# ---------------------------------------------------------------- interval classification

def interval_bounds(a, b, tm):
    """S_min, S_max on [a, b] (n_* constant there), and the parameters at both ends."""
    Pa, Pb = base(a, tm), base(b, tm)
    assert Pa['ns'] == Pb['ns']
    ns = Pa['ns']
    Smin = 0
    Smax = 0
    Vb = 0
    emax = None
    for i in range(Pb['nR']):
        r, d, e, w, Wb, gb = per_prime(i, ns, Pb['ell'], tm)
        _, _, _, _, Wl, gl = per_prime(i, ns, Pa['ell'], tm)   # Xi of a: lower bound for g_r(v)
        C = 3 * d * (r - 1)
        if i < Pa['nR']:
            Smin += gl * clog2_ratio(C, gb)
        Smax += gb * clog2_ratio(C, gl)
        Vb += d * (r - 1)
        emax = e if emax is None else max(emax, e)
    return Smin, Smax, Vb, emax, Pa, Pb


def classify(a, b, tm, out):
    """Append (a, b, 'pass'|'fail', reason) pieces covering [a, b]; n_* constant on [a, b]."""
    ta, tb = ceil_pow(a, tm.theta), ceil_pow(b, tm.theta)
    if tb < 64:
        out.append((a, b, 'fail', 'test (1)'))
        return
    if ta < 64:
        lo, hi = a, b                       # least v in [a,b] with t >= 64
        while lo < hi:
            mid = (lo + hi) // 2
            if ceil_pow(mid, tm.theta) >= 64:
                hi = mid
            else:
                lo = mid + 1
        out.append((a, lo - 1, 'fail', 'test (1)'))
        classify(lo, b, tm, out)
        return
    if a == b:
        fail, P = tests_at(a, tm)
        out.append((a, a, 'fail' if fail else 'pass', 'tests %s' % fail if fail else 'all ten'))
        return
    Smin, Smax, Vb, emax, Pa, Pb = interval_bounds(a, b, tm)
    if Smin > b:
        out.append((a, b, 'fail', 'test (7)'))
        return
    t_a, t_b = Pa['t'], Pb['t']
    Ks_b = Pb['Ks']
    allpass = (
        Smax <= a                                                    # (7)
        and t_a >= 64                                                # (1)
        and Ks_b.bit_length() <= t_a - 1                                  # (2)
        and Pb['k_need'] <= Pa['k_cap'] and crt_ok_interval(Pa, Pb)  # (3)
        and Pb['nR'] < Pb['ns']                                      # (4)
        and 4 * t_b <= 2 * Pb['ns'] + 1                              # (5)
        and emax <= -4                                               # (6)
        and (8 * Ks_b).bit_length() <= 4 * t_a - 4                   # (8)
        and Ks_b.bit_length() <= 2 * t_a - 2                              # (9), with J <= 2^S <= 2^Smax
        and (Pb['Gamma'] + 1) * clog2(Pb['B0'] + 1) + 6 + max(Smax, clog2(Ks_b * Ks_b + 2)) + 1 <= 2 * t_a - 2
        and (3 * Pb['H'] * Ks_b * Vb * 4096).bit_length() <= t_a * t_a  # (10)
    )
    if allpass:
        out.append((a, b, 'pass', 'all ten'))
        return
    mid = (a + b) // 2
    classify(a, mid, tm, out)
    classify(mid + 1, b, tm, out)


def crt_ok_interval(Pa, Pb):
    """CRT part of test (3) on [a,b]: the log-product bound at y(a) (non-decreasing in y for
    y >= 2^24, the only values used) against the requirement at t(b)."""
    y, t, Ks = Pa['y'], Pb['t'], Pb['Ks']
    m1 = (2 * y).bit_length() - 1
    s = iroot_ceil(2 * y, 2)
    need = 4 * t * (4 * t + clog2(Ks + 1))
    return y >= 64 and 2 * y - 3 * (s + 1) * m1 > 3 * need


def ranges(kmax, tm):
    """The maximal ranges of v in [1, 2^kmax] on which n_* is constant.
    n_* = 2^{1 + ceil(alpha log v)}; with alpha = p/q, ceil(alpha log v) = c on
    floor(2^{(c-1)q/p}) < v <= floor(2^{cq/p})."""
    p, q = tm.alpha.numerator, tm.alpha.denominator
    vmax = 1 << kmax
    lo = 1
    c = 0
    while lo <= vmax:
        hi = iroot_floor(1 << (c * q), p)      # largest v with v^p <= 2^{cq}
        if hi >= lo:
            yield lo, min(hi, vmax)
            lo = hi + 1
        c += 1


def merge(pieces):
    merged = []
    for a, b, s, why in pieces:
        if merged and merged[-1][2] == s and merged[-1][1] + 1 == a:
            A, B, S0, W0 = merged[-1]
            merged[-1] = (A, b, s, W0 if W0 == why else W0 + '; ' + why)
        else:
            merged.append((a, b, s, why))
    return merged


def part_a(tm, kmax):
    print('=' * 78)
    print('Part A. Template (alpha, theta, delta\') = (%s, %s, %s); every integer v <= 2^%d'
          % (tm.alpha, tm.theta, tm.dp, kmax))
    # sanity: n_* is constant on each range
    pieces = []
    for lo, hi in ranges(kmax, tm):
        assert nstar(lo, tm) == nstar(hi, tm)
        if lo > 1:
            assert nstar(lo - 1, tm) != nstar(lo, tm)
        classify(lo, hi, tm, pieces)
    merged = merge(pieces)
    first_pass = next((m for m in merged if m[2] == 'pass'), None)
    if first_pass is None:
        print('  no v <= 2^%d at which all ten tests pass' % kmax)
        return None
    v1 = first_pass[0]
    # every piece before the first pass fails
    assert all(m[2] == 'fail' for m in merged if m[1] < v1)
    print('  every v < v_1 fails some setup test; all ten tests pass at v_1 = %d' % v1 if v1 < 10 ** 6 else
          '  every v < v_1 fails some setup test; all ten tests pass at v_1')
    print('  log2(v_1) = %.6f' % L2(v1))
    print('  reasons for failure below v_1: %s'
          % sorted(set(w for m in merged if m[1] < v1 for w in m[3].split('; '))))
    fail, P = tests_at(v1, tm)
    assert not fail
    print('  at v_1: log2 t = %.4f, log2 n_* = %.4f, |R| = %d, largest r = %d, '
          'log2(test (7) left side) = %.6f against log2 v_1 = %.6f'
          % (L2(P['t']), L2(P['ns']), P['nR'], ODD[P['nR'] - 1], L2(P['S']), L2(v1)))
    fail, P = tests_at(v1 - 1, tm)
    print('  at v_1 - 1: failing tests %s; left side of test (7) minus v = %d' % (fail, P['S'] - (v1 - 1)))
    # structure above v_1 up to 2^kmax
    after = [m for m in merged if m[0] >= v1]
    print('  pieces from v_1 to 2^%d (log2 of their ends), alternately pass and fail:' % kmax)
    for a, b, s, why in after:
        print('    [%.6f, %.6f]  %s  (%s)' % (L2(a), L2(b), s, why if len(why) < 60 else why[:57] + '...'))
    last_fail = max((m[1] for m in after if m[2] == 'fail'), default=None)
    if last_fail is not None:
        print('  last failing v up to 2^%d: log2 = %.6f' % (kmax, L2(last_fail)))
    else:
        print('  all ten tests pass at every v from v_1 to 2^%d' % kmax)
    return v1

# ---------------------------------------------------------------- Part B

def part_b():
    print('=' * 78)
    print('Part B. Inequalities in the proof of lem:prime-counts (Appendix A), t >= 64.')
    # (b): y in [4096 t^2, 8192 t^2); log(2y) < 14 + 2 log t <= t/2; ceil(log(K_*+1)) <= 16 + 2 log t <= t/2.
    for t in (64, 65, 100, 1000, 10 ** 6):
        assert 14 + 2 * log2(t) <= t / 2 and 16 + 2 * log2(t) <= t / 2
    # monotone in t beyond 64: derivative of 2 log t is 2/(t ln 2) < 1/2.
    t = 64
    y = 1 << clog2(4096 * t * t)
    Ks = (1 << 14) * t * t
    print('  t=64: y = 2^%d, ceil(log(K_*+1)) = %d <= t/2 = 32: %s'
          % (clog2(y), clog2(Ks + 1), clog2(Ks + 1) <= 32))
    print('  t=64: log2(2y) = %d <= t/2: %s' % ((2 * y).bit_length() - 1, (2 * y).bit_length() - 1 <= 32))
    # (2/3)4096 t^2 - (128t+1)(t/2) > 18 t^2 for t >= 64:  2730.67 - 64 - 1/(2t) > 18
    print('  (8192/3) - 64 - 1/128 = %.4f > 18' % (8192 / 3 - 64 - 1 / 128))
    # (c): T = 4t(2y-2) is non-decreasing in t, and T(64) = 2^33 - 512 > 2^32; so log T > 32.
    T64 = 4 * 64 * (2 * (1 << clog2(4096 * 64 * 64)) - 2)
    assert T64 == (1 << 33) - 512 and T64 > (1 << 32)
    print('  T at t=64: T = 2^33 - 512, log2 T = %.6f > 32: %s' % (log2(T64), T64 > (1 << 32)))
    # T < 2^16 t^3: T = 4t(2y-2) < 8 t y < 8 t * 8192 t^2.
    # x = ceil(32 log T), z = 2x >= 64 log T > 2048: (sqrt z + 1) log z <= z/4 at z = 2048,
    # and (sqrt z + 1) log z / z is decreasing for z >= e^2.
    z = 2048
    lhs = (z ** 0.5 + 1) * log2(z)
    print('  z=2048: (sqrt z + 1) log z = %.3f <= z/4 = %.1f: %s' % (lhs, z / 4, lhs <= z / 4))
    # exact version at z = 2048: log2 z = 11, sqrt(2048) < 45.26 (45.26^2 = 2048.47), so
    # (sqrt z + 1) log z < 46.26 * 11 = 508.86 <= 512.
    assert Fraction(4526, 100) ** 2 > 2048 and Fraction(4626, 100) * 11 <= 512
    # and then 2x/3 - 2x/4 = 2x/12 >= 64 log T / 12 > log T.
    # every r in R is at most 2x < 64 log T + 2 < 65 log T (log T > 2); 65 log T < 65 (16 + 3 log t) < 2^t.
    for t in (64, 100):
        assert 65 * (16 + 3 * log2(t)) < 2 ** t
    print('  65(16 + 3 log t) at t=64: %.1f < 2^64' % (65 * (16 + 3 * 6)))
    # 2x < 64 log T + 2 < 128 log^2 T <= y'
    print('  64 log T + 2 < 128 (64 + log T)^2 at log T = 33: %s' % (64 * 33 + 2 < 128 * (64 + 33) ** 2))


if __name__ == '__main__':
    part_b()
    TEMPLATES = [
        Template('exhibit', Fraction(9, 2), 4, Fraction(3, 5)),
        Template('(4,4,3/5)', 4, 4, Fraction(3, 5)),
        Template('(17/5,17/5,3/5)', Fraction(17, 5), Fraction(17, 5), Fraction(3, 5)),
    ]
    KMAX = {'exhibit': 420, '(4,4,3/5)': 200, '(17/5,17/5,3/5)': 120}
    which = sys.argv[1:] or [tm.name for tm in TEMPLATES]
    for tm in TEMPLATES:
        if tm.name in which:
            part_a(tm, KMAX[tm.name])
