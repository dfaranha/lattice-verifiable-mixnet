#!/usr/bin/env python3
"""
Parameters for distributed decryption with flooding noise analysed with adaptive
hints [HKMNS26], in place of the 2^40 noise drowning of the paper (BGVSEC,
BOUND_D in include/common.h).

The scheme is the repository's BGV over R_q = Z_q[X]/(X^N + 1), N = 4096, p = 2:

    pk        b = a s + p e                       (s, e) <- D_{sigma_s}, from the dealer
    encrypt   u = a r + p e1, v = b r + p e2 + m  (r, e1, e2) <- D_{sigma_r}, ||.|| <= R1
    re-enc    c + Enc(0; r', e1', e2')            the same distribution
    share     t_j = s_j u + p E_j                 E_j <- D_{sigma_f}, ||E_j||_inf <= B_E

With all trustees but one corrupt, the honest share gives, after dividing by p,

    (v - sum_j t_j - m) / p = <(e, -s), (r, e1)> + e2 - sum_j E_j,

a noisy linear hint on the key (s, e) with coefficient (r, -e1) and noise E_j,
and also one on the randomness (r, e1) with coefficient (e, -s). The shares are
uniform and come from a dealer, so the honest share is s minus known values:
only conditions (2), on the key, and (3), on the randomness of each ciphertext,
of [HKMNS26, App. C] arise; (4), the virtual share, is for short shares.

What sets q is not B_E but the slack of Pi_BND, the relaxed proof that bounds
each E_j (src/pibnd.cpp, -DPIBND_DEC). It extracts E_j with
||E_j||_2 <= 2 sqrt(2N) sigma-hat, and sigma-hat has to cover ||S'C'|| for the
last row, which for the honest prover's Gaussian E_j is at most
sigma_f sqrt(N NTI TAU) times a chi-square tail factor (the challenges are bits,
so S'C' sums at most TAU of the E_j per column, with no ring multiplication).
Decryption is then correct, whatever the trustees do, when

    p (K R + R + PARTIES * 2 sqrt(2N) sigma-hat) + p / 2 < q / 2.

Usage:  python3 scripts/flooding_params.py [--voters 200000] [--reenc l2|linf|bnd]
The lattice estimator is looked up in $LATTICE_ESTIMATOR, then in
../karuta-voting/third_party/lattice-estimator; results are cached in
scripts/flooding_cache.json.
"""

import argparse
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
for cand in (os.environ.get("LATTICE_ESTIMATOR", ""),
             os.path.join(HERE, "..", "..", "karuta-voting", "third_party", "lattice-estimator")):
    if cand and os.path.isdir(cand):
        sys.path.insert(0, cand)
        break
try:
    from estimator import LWE, ND
    ESTIMATOR = True
except Exception:
    ESTIMATOR = False

N = 4096                    # ring degree
P = 2                       # plaintext modulus
NR = 3                      # ring elements of randomness per encryption: r, e1, e2
E_QUARTER = math.exp(0.25)  # ||D_sigma^m||_2 <= e^{1/4} sigma sqrt(m), the rejection bound
TREJ = 1.058                # ||(s, e)||_2 <= TREJ sqrt(2N) sigma_s, the key's rejection bound
KEY_SPLITS = (2, 4, 8, 16, 32, 64, 128, 256, 512)


def log2(x):
    return math.log2(float(x))


def is_prime(n):
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % sp == 0:
            return n == sp
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_modulus(qmin):
    """Smallest prime q >= qmin with q = 1 mod 2^15, for the negacyclic NTT of
    degree 4N = 16384 that poly_big needs, and 5 a non-residue, for AEX_NR."""
    step = 1 << 15
    q = (int(math.ceil(qmin)) - 1 + step - 1) // step * step + 1
    while not (is_prime(q) and pow(5, (q - 1) // 2, q) == q - 1):
        q += step
    return q


def smoothing_Z(eps):
    """eta_eps(Z^N) <= sqrt(ln(2N(1 + 1/eps)) / pi)."""
    return math.sqrt(math.log(2 * N * (1 + 1 / eps)) / math.pi)


def tail(eps, count):
    """All N count coefficients of D_sigma samples are below this times sigma,
    except with probability eps [HKMNS26, Lem. 2]."""
    return math.sqrt(2 * math.log(2 * N * count / eps))


def chi_tail(dim, eps):
    """Smallest t >= 1 with (t e^{(1 - t^2)/2})^dim <= eps: a Gaussian vector of
    dimension dim and width sigma has norm at most t sigma sqrt(dim)."""
    lo, hi = 1.0, 10.0
    for _ in range(200):
        t = (lo + hi) / 2
        if dim * (math.log(t) + (1 - t * t) / 2) <= math.log(eps):
            hi = t
        else:
            lo = t
    return hi


def ahmlwe_sigma(sigma_x, sigma_y, B, Q):
    """[HKMNS26, Thm. 1]: sigma^-2 = 2 (sigma_x^-2 + 2 B Q sigma_y^-2)."""
    return (2 * (sigma_x ** -2 + 2 * B * Q * sigma_y ** -2)) ** -0.5


def smallest(f, target, lo, hi):
    """Smallest x in [lo, hi] with f(x) >= target, f increasing."""
    for _ in range(200):
        mid = math.sqrt(lo * hi)
        if f(mid) >= target:
            hi = mid
        else:
            lo = mid
    return hi


CACHE_FILE = os.path.join(HERE, "flooding_cache.json")
try:
    with open(CACHE_FILE) as fh:
        CACHE = json.load(fh)
except Exception:
    CACHE = {}


def estimate(n, q, sigma, m, secret=None):
    """RLWE as LWE of dimension n, core-SVP (LWE.estimate.rough).
    Returns (attack, bits, beta)."""
    key = "lwe|n=%d|q=%d|s=%.6f|m=%d|%s" % (n, q, sigma, m, secret or "gauss")
    if key in CACHE:
        return CACHE[key]
    if not ESTIMATOR:
        return None
    Xs = ND.Uniform(-1, 1) if secret == "ternary" else ND.DiscreteGaussian(sigma)
    Xe = ND.Uniform(-1, 1) if secret == "ternary" else ND.DiscreteGaussian(sigma)
    res = LWE.estimate.rough(LWE.Parameters(n=n, q=q, Xs=Xs, Xe=Xe, m=m), quiet=True)
    best = min(((k, log2(v["rop"]), int(v.get("beta", 0))) for k, v in res.items()),
               key=lambda t: t[1])
    CACHE[key] = best
    with open(CACHE_FILE, "w") as fh:
        json.dump(CACHE, fh, indent=1, sort_keys=True)
    return best


def scheme(a, ks):
    n, V = a.parties, a.voters
    Q = n * V                                   # hints: every trustee, every ballot
    eps = 2.0 ** -a.lam / (4 * Q + 4)           # statistical loss of (2) and (3)
    eta = smoothing_Z(eps)
    sig_t = eta / math.sqrt(math.pi)
    sig_s = ks * sig_t
    sig_r = math.sqrt(2) * sig_t
    K = TREJ * math.sqrt(2 * N) * sig_s
    B2 = 1 + N * K ** 2
    eps_t = 2.0 ** -a.lam / (n * V + a.mixers * V + V)
    for _ in range(100):
        R1 = E_QUARTER * sig_r * math.sqrt(NR * N)
        T = math.ceil(tail(eps_t, NR) * sig_r)  # l_inf bound of one encryption's randomness
        D = math.ceil(math.log(2 * T + 1, 3))   # balanced-ternary digits that cover it
        Tp = (3 ** D - 1) // 2                  # what Pi_SMALL proves on the digits
        if a.reenc == "l2":                     # every re-encryption proven to l2 <= R1
            R = (1 + a.mixers) * R1
        elif a.reenc == "bnd":                  # relaxed Pi_BND on (rho, e1, e2): what it extracts;
            # R is also the hints' coefficient norm (B1), so this costs 21 bits of q
            hat = 0.954 * T * N * math.sqrt(NR * a.nti * a.tau / 2)
            R = R1 + a.mixers * 2 * math.sqrt(2 * N) * hat * math.sqrt(NR)
        else:                                   # Pi_SMALL proves only l_inf <= Tp
            R = R1 + a.mixers * Tp * math.sqrt(NR * N)
        B1 = N * R ** 2
        sig_f = smallest(lambda x: ahmlwe_sigma(sig_s, x, B1, Q), sig_t, 1.0, 2.0 ** 200)  # (2)
        new = smallest(lambda x: ahmlwe_sigma(x, sig_f, B2, n), sig_t, sig_t, 1e9)          # (3)
        if abs(new - sig_r) <= 1e-12 * sig_r:
            break
        sig_r = new
    B_E = math.ceil(tail(2.0 ** -a.lam / (n * V), 1) * sig_f)
    # Pi_BND on the E_j: sigma-hat covers ||S'C'|| of the last row for the
    # honest prover, each column summing at most TAU of the E_j.
    sc = sig_f * math.sqrt(a.tau) * chi_tail(N * a.nti, 2.0 ** -a.lam) * math.sqrt(N * a.nti)
    sig_hat = a.c_rej * sc
    slack = 2 * math.sqrt(2 * N) * sig_hat      # extracted ||E_j||_2
    err = P * (K * R + R + n * slack) + P / 2
    q = next_modulus(2 * err + 1)
    return dict(ks=ks, Q=Q, eps=eps, eta=eta, sig_t=sig_t, sig_s=sig_s, sig_r=sig_r,
                sig_f=sig_f, R1=R1, T=T, D=D, Tp=Tp, R=R, B1=B1, K=K, B2=B2, B_E=B_E, sc=sc,
                sig_hat=sig_hat, slack=slack, err=err, q=q, logq=log2(q),
                sig2=ahmlwe_sigma(sig_s, sig_f, B1, Q), sig3=ahmlwe_sigma(sig_r, sig_f, B2, n))


def reps(lam, err_bits):
    return math.ceil(lam / err_bits)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--voters", type=int, default=200000)
    ap.add_argument("--parties", type=int, default=4)
    ap.add_argument("--mixers", type=int, default=4)
    ap.add_argument("--lam", type=int, default=128)
    ap.add_argument("--tau", type=int, default=1000, help="statements in one Pi_BND (MSGS)")
    ap.add_argument("--nti", type=int, default=130, help="Pi_BND challenge columns")
    ap.add_argument("--c-rej", type=float, default=1.0,
                    help="sigma-hat / ||S'C'|| (1 with the halfspace test; 0.954 at M = sqrt 3)")
    ap.add_argument("--reenc", choices=("l2", "linf", "bnd"), default="linf",
                    help="what the proof of re-encryption bounds")
    a = ap.parse_args()

    # sigma_s hardly moves q past a point, and a wider key only costs; take the
    # narrowest within 0.01 bit of the best.
    cands = [scheme(a, ks) for ks in KEY_SPLITS]
    best = min(c["logq"] for c in cands)
    o = next(c for c in cands if c["logq"] <= best + 0.01)
    q = o["q"]
    w = print
    w("BGV, N = %d, p = %d, %d trustees (dealer), %d mixers, V_max = %d, re-encryption %s"
      % (N, P, a.parties, a.mixers, a.voters, "l2 <= R1" if a.reenc == "l2" else "l_inf, ternary digits"))
    w("hints       Q = %d, eps = 2^%.1f, eta = %.4f, sigma_t = %.4f" % (o["Q"], log2(o["eps"]), o["eta"], o["sig_t"]))
    w("widths      sigma_s = %.3f (%d sigma_t)  sigma_r = %.4f" % (o["sig_s"], o["ks"], o["sig_r"]))
    w("flooding    sigma_f = %.6g (2^%.2f)  B_E = %d (2^%.2f)" % (o["sig_f"], log2(o["sig_f"]), o["B_E"], log2(o["B_E"])))
    w("bounds      R1 = %.1f  T = %d (%d ternary digits, proven %d)  R = %.1f  K = %.1f"
      % (o["R1"], o["T"], o["D"], o["Tp"], o["R"], o["K"]))
    w("Pi_BND      ||S'C'|| <= 2^%.2f  sigma-hat = 2^%.2f  slack 2 sqrt(2N) sigma-hat = 2^%.2f"
      % (log2(o["sc"]), log2(o["sig_hat"]), log2(o["slack"])))
    w("            (drowning today: sigma-hat = 2^%.2f, slack 2^%.2f)"
      % (log2(0.954 * 11260098580054016 * N * math.sqrt(a.nti * a.tau / 2)),
         log2(2 * math.sqrt(2 * N) * 0.954 * 11260098580054016 * N * math.sqrt(a.nti * a.tau / 2))))
    w("correctness p (K R + R + %d slack) + p/2 = 2^%.2f < q/2" % (a.parties, log2(o["err"])))
    w("modulus     q = %d = 2^%.3f, q = 1 mod 2^15, 5 a non-residue%s"
      % (q, o["logq"], "" if q < 2 ** 62 else "  ** NOT below 2^62 **"))
    w("soundness   shuffle pass V/q = 2^%.1f -> SHUFFLE_REPS %d;  Pi_LIN, rho 1/q -> %d;  AEx 18 TAU/q^2 = 2^%.1f"
      % (log2(a.voters / q), reps(a.lam, log2(q / a.voters)), reps(a.lam, log2(q)),
         log2(18 * a.tau) - 2 * log2(q)))
    w("")
    w("security (core-SVP)%s:" % ("" if ESTIMATOR else ", cached only (no estimator)"))
    est = [("(2) key after Q hints", N, o["sig2"], N, None),
           ("(3) randomness after its hints", N, o["sig3"], 2 * N, None),
           ("public key", N, o["sig_s"], N, None),
           ("fresh ciphertext", N, o["sig_r"], 2 * N, None),
           ("BDLOP hiding (ternary, rank 1)", N, 1, 3 * N, "ternary")]
    for name, n, s, m, sec in est:
        e = estimate(n, q, s, m, sec)
        w("  %-32s %s" % (name, "n/a" if e is None else "%.1f (%s, beta = %d)" % (e[1], e[0], e[2])))


if __name__ == "__main__":
    main()
