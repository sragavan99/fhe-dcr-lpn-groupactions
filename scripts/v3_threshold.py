"""Part II: the threshold of rem:g-galactic and Appendix H, and the action's cost.

Run with `python3 -I v3_threshold.py`; its standard output is v3_threshold.out.

Parameters (def:g-params, Section 12 of the paper), at lambda >= 0:
  v = ceil(log2(lambda+2)),  e = ceil(log2 v),  b = 2^(e*max(4, ceil(sqrt e))) + 8,
  j = ceil(log2(b+1)),
  r = least integer with Q = (product of the first r primes) >= 2^14 b,  varpi_r = the r-th prime,
  U = least power of two >= 4096 sqrt(r),
  c = 201,  W = 2 c r log2 U,  E = W + ceil(log2(c U + 1)) + 20,
  kappa_i = E + 1 + g_{i-1} j,  g_i = g_{i-1} + 2 varpi_r kappa_i  (g_0 = 0, 1 <= i <= cU),  g = g_{cU},
  J = sum_{i <= min(b, g)} binom(b, i).
Closed form (lem:g-sizes(b)): j g = (E+1)(z^(cU) - 1) with z = 1 + 2 varpi_r j.

The explicit conditions of lem:g-params(c):
  (C1) log2 J <= v;  (C2) b - 1 >= 14 + log2 J;  (C3) 2^(-b^2) sum_k varpi_k <= 0.001  (holds for b >= 24,
  lem:g-sizes(c), i.e. from v = 2 on; also v >= 2 is needed by lem:g-phase).
All parameters except v depend on lambda only through e, so we scan e (the block of v with ceil(log2 v) = e
is 2^(e-1) < v <= 2^e).

Bounds used for log2 J:
  upper: log2 J <= j g  (lem:g-sizes(b));
  lower: J >= binom(b, g) >= (b/g)^g when g <= b, so log2 J >= g log2(b/g).
(C1) holds for every v of block e if  log2(j g) <= e - 1  (then log2 J <= j g <= 2^(e-1) < v);
(C1) fails for every v of block e if  log2(g log2(b/g)) > e  (then log2 J > 2^e >= v).
(C2) holds for block e if 14 + j g <= b - 1 (compared in log2).

Primes: exact (sieve) while the target 2^14 b is below the product of the primes up to SIEVE_MAX;
beyond, the estimate theta(x) ~ x (so varpi_r ~ (14 + log2 b) ln 2) and pi(x) ~ x/(ln x - 1),.
The script reports whether U, the only quantity in which the estimate could matter
at the threshold (it is a power of two), changes when r is moved by +-10 percent there.

Tail beyond the scan: with only the bounds of lem:g-sizes(a), (b)
(r <= 14 + j, varpi_r <= 32 r^2, U < 8192 sqrt(r)) and no estimate of primes, log2(j g) is at most an explicit
function f(e), increasing in e. The script finds the least e with f(e) <= e - 1 (about 6.3e35) and proves
f(e) <= e - 1 for every larger e: on a geometric grid a_0 < a_1 < ... up to 1e200 it checks f(a_{i+1}) <= a_i - 1,
which covers [a_i, a_{i+1}] since f is increasing; beyond 1e200 a crude closed-form majorant does it.

The action's cost: the paper quotes lem:gi-cost (Appendix F), at most
2^(1.4e5) (b^4+2)^330 bit operations for all sufficiently large b. A cruder count, also in the
paper: (2^4096 (T+2))^(10^7 (m^a + 1)) with a = 32, m = 2(a+1) = 66, T = b^4 the bit length
of the characteristic; degree 10^7(66^32+1) in T+2, constant factor 2^(4096 * 10^7 (66^32+1)).
"""

import math
import sys

C_VOTES = 201
SIEVE_MAX = 4_000_000


def sieve(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


PRIMES = sieve(SIEVE_MAX)
LOG2_PREFIX = []
_acc = 0.0
for _p in PRIMES:
    _acc += math.log2(_p)
    LOG2_PREFIX.append(_acc)


def ceil_sqrt(e):
    """ceil(sqrt(e)) for an integer e >= 0, exactly."""
    s = math.isqrt(e)
    return s if s * s == e else s + 1


def params(e, r_scale=1.0):
    """Parameters of def:g-params on block e (all v with ceil(log2 v) = e), in log2 where large."""
    k = e * max(4, ceil_sqrt(e))          # b = 2^k + 8
    if k <= 60:
        b = 2 ** k + 8
        log2b = math.log2(b)
        j = b.bit_length()                 # ceil(log2(b+1)) is the bit length of b
    else:
        b = None
        log2b = float(k)                   # log2(2^k + 8) = k up to 2^-k
        j = k + 1                          # 2^k < 2^k + 9 <= 2^(k+1)
    log2target = 14 + log2b
    exact = log2target <= LOG2_PREFIX[-1] and r_scale == 1.0
    if exact:
        lo, hi = 0, len(LOG2_PREFIX) - 1
        while lo < hi:
            mid = (lo + hi) // 2
            if LOG2_PREFIX[mid] >= log2target:
                hi = mid
            else:
                lo = mid + 1
        r = lo + 1
        pr = PRIMES[lo]
        sum_p = sum(PRIMES[:r])
    else:
        pr = log2target * math.log(2)      # theta(varpi_r) ~ ln(2^14 b)
        r = r_scale * pr / (math.log(pr) - 1.0)
        sum_p = r * pr / 2
    # U = least power of two >= 4096 sqrt(r)
    U = 1
    while U < 4096 * math.sqrt(r):
        U *= 2
    log2U = U.bit_length() - 1
    W = 2 * C_VOTES * r * log2U
    E = W + math.ceil(math.log2(C_VOTES * U + 1)) + 20
    z = 1 + 2 * pr * j
    cU = C_VOTES * U
    # j g = (E+1)(z^cU - 1);  log2(z^cU - 1) = cU log2 z up to < 1 bit
    log2_jg = math.log2(E + 1) + cU * math.log2(z)
    log2_g = log2_jg - math.log2(j)
    # lower bound on log2 log2 J: log2(g log2(b/g)), valid when g <= b
    if log2_g < log2b:
        log2_lower = log2_g + math.log2(log2b - log2_g)
    else:                                  # g >= b: J = 2^b, so log2 log2 J = log2 b
        log2_lower = log2b
    return dict(e=e, k=k, b=b, log2b=log2b, j=j, r=r, pr=pr, sum_p=sum_p, U=U, log2U=log2U, W=W, E=E,
                z=z, cU=cU, log2_jg=log2_jg, log2_g=log2_g, log2_lower=log2_lower, exact=exact)


def c1_holds_block(s):
    return s['log2_jg'] <= s['e'] - 1


def c1_fails_block(s):
    return s['log2_lower'] > s['e']


def c2_holds_block(s):
    # 14 + j g <= b - 1, compared in log2 (j g >= 2^20 always here, so 14 is negligible but kept)
    lhs = s['log2_jg'] + math.log2(1 + 14 / 2 ** min(s['log2_jg'], 1000))
    rhs = s['log2b'] + (math.log2(1 - 1 / 2 ** s['log2b']) if s['log2b'] < 1000 else 0.0)
    return lhs <= rhs


def first_e(pred, start=1):
    """Least e >= start with pred(params(e)), by doubling and bisection (assumes monotone from there)."""
    if pred(params(start)):
        return start
    lo, hi = start, 2 * start
    while not pred(params(hi)):
        lo, hi = hi, 2 * hi
        if hi > 10 ** 90:
            raise SystemExit('no threshold below 1e90')
    while hi - lo > 1 and (hi - lo) > hi // 10 ** 9:
        mid = (lo + hi) // 2
        if pred(params(mid)):
            hi = mid
        else:
            lo = mid
    return hi


def explicit_bound(e):
    """Upper bound on log2(j g) on block e from lem:g-sizes(a), (b) alone (no estimate of primes); increasing in e."""
    k = e * max(4, ceil_sqrt(e))
    j = k + 1
    r = 14 + j                                  # r <= 14 + j
    pr = 32 * r * r                             # varpi_r <= 32 r^2
    U = 8192 * math.sqrt(r)                     # U < 8192 sqrt(r)
    W = 2 * C_VOTES * r * math.log2(U)
    E = W + math.log2(C_VOTES * U + 1) + 1 + 20
    z = 1 + 2 * pr * j
    return math.log2(E + 1) + C_VOTES * U * math.log2(z)


def scan_changes(pred, e_lo, e_hi, steps=200000):
    """Blocks e in [e_lo, e_hi] where pred changes value: fine logarithmic scan, then bisection.
    Returns a list of (least e of the new run, new value)."""
    def refine(a, b):
        target = pred(params(b))
        while b - a > 1 and b - a > b // 10 ** 9:
            mid = (a + b) // 2
            if pred(params(mid)) == target:
                b = mid
            else:
                a = mid
        return b
    lo, hi = math.log(e_lo), math.log(e_hi)
    prev_e, prev_h, changes = None, None, []
    for i in range(steps + 1):
        e = int(math.exp(lo + (hi - lo) * i / steps))
        h = pred(params(e))
        if prev_h is not None and h != prev_h:
            changes.append((refine(prev_e, e), h))
        prev_e, prev_h = e, h
    return changes


def main():
    print('Part II, third version: parameters of def:g-params and the threshold of lem:g-params(c).')
    print()
    print('Small blocks (exact primes): e, k = log2(b-8), j, r, varpi_r, U, W, E, log2(j g), log2 v range')
    for e in [0, 1, 2, 3, 4, 5, 6, 8, 10, 16, 32, 64, 100, 1000]:
        s = params(e)
        print(f"  e={e:<5} k={s['k']:<7} j={s['j']:<7} r={s['r']:<6} varpi_r={s['pr']:<7} U={s['U']:<7} "
              f"W={s['W']:<9.4g} E={s['E']:<9.4g} log2(jg)={s['log2_jg']:<11.5g} v in (2^{max(e-1,0)}, 2^{e}]  "
              f"exact={s['exact']}")
    print()
    # (C3) from b >= 24: e = 1 gives k = 4, b = 24.
    s1 = params(1)
    print(f"(C3) needs b >= 24: at e = 1 (v = 2), b = {s1['b']}; table bound 2^-(b^2) sum varpi = "
          f"{2.0 ** (-s1['b'] ** 2) * s1['sum_p']:.3g}")
    ch2 = scan_changes(c2_holds_block, 10 ** 6, 10 ** 31)
    print("(C2) b - 1 >= 14 + j g (sufficient for 2^(b-1) >= 2^14 J), changes on blocks e in [1e6, 1e31]:")
    for e, h in ch2:
        t = params(e)
        print(f"       from e = {e:.6g}: (C2) {'holds' if h else 'fails'}; log2(j g) = {t['log2_jg']:.6g}, "
              f"log2 b = {t['log2b']:.6g}, exact primes: {t['exact']}")
    print(f"     (C2) fails on every block below the first change (checked at e = 1e6: "
          f"{not c2_holds_block(params(10 ** 6))}), so it holds for good from e ~ {ch2[-1][0]:.4g}")
    e1 = first_e(c1_holds_block)
    s = params(e1)
    print(f"(C1) log2 J <= v holds for every v of block e (sufficient: log2(j g) <= e - 1) from e = {e1:.6g}")
    print(f"     there: k = log2(b-8) = {s['k']:.6g}, j = {s['j']:.6g}, r ~ {s['r']:.6g}, varpi_r ~ {s['pr']:.6g}, "
          f"U = 2^{s['log2U']}, W ~ {s['W']:.6g}, log2(j g) = {s['log2_jg']:.10g}, exact primes: {s['exact']}")
    e1f = first_e(lambda t: not c1_fails_block(t))
    sf = params(e1f - 1)
    ch_below = scan_changes(c1_fails_block, 1, e1 - 1)
    print(f"     scan of blocks 1 <= e < e1: (C1) fails for every v of the block at e = 1: {c1_fails_block(params(1))}; "
          f"changes found: {[(f'{e:.10g}', h) for e, h in ch_below]} (only at the threshold itself, "
          f"to the bisection's relative precision 1e-9)")
    print(f"     (C1) fails for every v of block e (log2(g log2(b/g)) > e) for e up to {e1f - 1:.10g}: "
          f"there log2 of the lower bound on log2 J = {sf['log2_lower']:.10g}")
    print(f"     so the threshold block is e ~ {e1:.4g}, i.e. v ~ 2^{e1:.4g}, lambda ~ 2^(2^{e1:.4g}); "
          f"to two digits: 2^(2^({e1 / 1e29:.1f}e29))")
    # sensitivity of U to the prime estimate at the threshold
    for sc in (0.9, 1.1):
        t = params(e1, r_scale=sc)
        print(f"     with r scaled by {sc}: U = 2^{t['log2U']} (unchanged: {t['log2U'] == s['log2U']}), "
              f"log2(j g) = {t['log2_jg']:.6g}")
    # (C1) is not monotone in e: each time U doubles, log2(j g) doubles. Scan blocks from e1/10 to
    # e1 * 10^12 on a fine logarithmic grid, then refine every change of (C1) by bisection.
    changes = scan_changes(c1_holds_block, e1 // 10, e1 * 10 ** 12)
    print('     changes of (C1) on blocks e in [e1/10, e1*1e12] (fine scan, then bisection):')
    for e, h in changes:
        t = params(e)
        print(f"       from e = {e:.6g} ({e / e1:.4f} e1): (C1) {'holds' if h else 'fails'}; U = 2^{t['log2U']}, "
              f"log2(j g)/e = {t['log2_jg'] / e:.4f}")
    e_final = changes[-1][0] if changes and changes[-1][1] else e1
    print(f"     (C1) holds on every block from e ~ {e_final:.4g} on (beyond the scan, log2(j g)/e keeps "
          f"decreasing: at e1*1e12 it is {params(int(e1 * 10 ** 12))['log2_jg'] / int(e1 * 10 ** 12):.2e})")
    print(f"     so: the conditions begin at lambda ~ 2^(2^({e1 / 1e29:.1f}e29)) and hold for good from "
          f"lambda ~ 2^(2^({e_final / 1e30:.1f}e30))")
    print()
    print('Order of the conditions: (C3) from v = 2, (C2) from the block above, (C1) last.')
    print()
    # the tail beyond the scan, from the explicit bounds of lem:g-sizes(a), (b) alone
    eT = first_e(lambda t: explicit_bound(t['e']) <= t['e'] - 1, start=10 ** 30)
    # The bound is computed in floating point (relative precision about 1e-16), so the interval check starts at
    # a_0 = eT (1 + 1e-9), where the relative margin (about 2.5e-10) is far above that precision.
    a0 = eT + eT // 10 ** 9
    a_i, steps = a0, 0
    while a_i < 10 ** 200:
        margin = 1 - explicit_bound(a_i) / (a_i - 1)
        if margin <= 1e-12:
            raise SystemExit('explicit tail check failed at e = %.6g' % a_i)
        step = max(1, int(a_i * min(0.5, margin)))       # integer step; halved until f(a_i + step) <= a_i - 1
        while explicit_bound(a_i + step) > a_i - 1:
            step //= 2
            if step == 0:
                raise SystemExit('explicit tail check stuck at e = %.6g' % a_i)
        a_i, steps = a_i + step, steps + 1
    # beyond 1e200 (floats would overflow): for e >= 16, k <= e(sqrt e + 1) <= 2 e^1.5, j <= 2 e^1.5 + 1, r <= 14 + j
    # <= 3 e^1.5; U < 8192 sqrt(3) e^0.75; varpi_r <= 32 r^2 <= 288 e^3; z = 1 + 2 varpi_r j <= 1729 e^4.5;
    # W = 2c r log2 U <= 1206 e^1.5 (13.8 + 0.75 log2 e) and E + 1 <= 2W, so
    # log2(j g) <= log2(E+1) + cU log2 z <= 1.5 log2 e + 11.3 + log2(13.8 + 0.75 log2 e)
    #             + 201 * 8192 * sqrt(3) * e^0.75 * (10.8 + 4.5 log2 e) =: M(e).
    # M(e)/e is a constant times e^(-1/4) times a power of log e plus smaller terms; it decreases for e >= 1e200.
    l2 = 200 * math.log2(10)
    M_over_e = ((1.5 * l2 + 11.3 + math.log2(13.8 + 0.75 * l2)) / 10.0 ** 200
                + 201 * 8192 * math.sqrt(3) * 10.0 ** (-50) * (10.8 + 4.5 * l2))
    print(f"Tail: with lem:g-sizes(a), (b) alone, f(e) <= e - 1 first holds at e = {eT:.6g}; it is proved for every "
          f"e >= {a0:.10g} = eT(1+1e-9) on {steps} intervals up to 1e200 (f increasing), and beyond by the majorant, "
          f"M(1e200)/1e200 = {M_over_e:.2e}")
    print()
    # the action's cost
    print("Action cost quoted in the paper (lem:gi-cost): at most 2^(1.4e5) (b^4+2)^330 bit operations, b large.")
    a, m = 32, 66
    deg = 10 ** 7 * (m ** a + 1)
    const_exp = 4096 * deg
    print(f"A cruder count: degree 10^7(66^32+1) = {deg:.6e} in b^4+2 (b^4 the characteristic's bit length);")
    print(f"     constant factor 2^(4096 * degree) = 2^({const_exp:.6e})")
    print(f"     i.e. degree about {deg / 10 ** 65:.1f}e65 and constant about 2^({const_exp / 10 ** 68:.1f}e68)")


if __name__ == '__main__':
    main()
