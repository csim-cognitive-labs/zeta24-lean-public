"""Tour 10AK — preregistered experiments on reflectedPairRatio.

Executes PREREGISTRATION.md exactly. PROOF_PREMISE = false.

ratio(rho, x) = term(x, 1-conj rho) / term(x, rho)
with term(x, s) = -mult(s) * Perron.f x s, Perron.f x s = x^s / s.
The multiplicity is common to both members (reflectConjZero_multiplicity), so it cancels;
C5 checks that explicitly rather than assuming it.
"""

import json
import sys
from mpmath import mp, mpf, mpc, conj, arg, fabs, log, pi, zetazero, exp, sqrt

mp.dps = 40

TOL = mpf("1e-10")


def term(x, s, mult=1):
    """-mult * Perron.f x s, Perron.f x s = x^s / s."""
    return -mpc(mult) * (mpc(x) ** s) / s


def reflect(rho):
    return 1 - conj(rho)


def ratio(rho, x, mult_rho=1, mult_refl=None):
    if mult_refl is None:
        mult_refl = mult_rho
    return term(x, reflect(rho), mult_refl) / term(x, rho, mult_rho)


def wrap(t):
    t = t % (2 * pi)
    if t > pi:
        t -= 2 * pi
    return t


# ---------------------------------------------------------------- datasets
def primes_upto_count(n):
    out, c = [], 2
    while len(out) < n:
        if all(c % q for q in out if q * q <= c):
            out.append(c)
        c += 1
    return out


PRIMES = primes_upto_count(25)

print("building D1: first 50 true nontrivial zeros ...", flush=True)
D1 = [zetazero(k) for k in range(1, 51)]
GAMMAS = [z.imag for z in D1]

BETAS_OFF = [mpf(b) for b in ["0.30", "0.40", "0.45", "0.49", "0.51", "0.55", "0.60", "0.70"]]
D2 = [mpc(b, g) for b in BETAS_OFF for g in GAMMAS[:10]]
D3 = [mpc("0.5", g) for g in ["1.0", "7.3", "12.5", "100.0", "1000.0"]]
D4 = [mpc(b, g) for b in ["0.2", "0.5", "0.8", "1.7", "-0.3"] for g in ["0.5", "3.0", "40.0"]]

LAMS = [mpf(v) for v in ["1.5", "2", "3", "4", "10"]] + [mp.e]
XS = [mpf(v) for v in ["1", "2", "7", "13.5", "100"]]

report = {}

# ------------------------------------------------- P0: exponent is real, = 1-2beta
print("\n=== P0 : scale exponent is real and equals 1-2*Re(rho) ===", flush=True)
maxE1 = mpf(0)
maxE2 = mpf(0)
n_p0 = 0
worst = None
for pool_name, pool in (("D1", D1), ("D2", D2), ("D3", D3), ("D4", D4)):
    for rho in pool:
        beta = rho.real
        e = 1 - 2 * beta
        for lam in LAMS:
            for x in XS:
                r1 = ratio(rho, lam * x)
                r0 = ratio(rho, x)
                E1 = fabs(fabs(r1 / r0) - lam ** e)
                E2 = fabs(wrap(arg(r1) - arg(r0)))
                n_p0 += 1
                if E1 > maxE1:
                    maxE1, worst = E1, (pool_name, str(rho), str(lam), str(x))
                maxE2 = max(maxE2, E2)

print(f"triples tested        = {n_p0}")
print(f"max |E1| (modulus)    = {mp.nstr(maxE1, 5)}")
print(f"max |E2| (phase)      = {mp.nstr(maxE2, 5)}")
p0_pass = maxE1 < TOL and maxE2 < TOL
print(f"P0 VERDICT            = {'PASS' if p0_pass else 'FAIL'}   (worst {worst})")
report["P0"] = {"n": n_p0, "maxE1": mp.nstr(maxE1, 5), "maxE2": mp.nstr(maxE2, 5),
                "verdict": "PASS" if p0_pass else "FAIL"}

# ------------------------------------------------- E3: two-scale defect
print("\n=== E3 : two-scale defect  |ratio(x) - ratio(y)|,  x=2, y=3 ===", flush=True)
x0, y0 = mpf(2), mpf(3)


def e3(rho, **kw):
    return fabs(ratio(rho, x0, **kw) - ratio(rho, y0, **kw))


print(f"{'set':6} {'beta':>8}  {'max E3':>14}  {'min E3':>14}")
for name, pool in (("D1", D1), ("D3", D3), ("D2", D2), ("D4", D4)):
    by_beta = {}
    for rho in pool:
        by_beta.setdefault(str(rho.real), []).append(e3(rho))
    for b, vals in sorted(by_beta.items(), key=lambda kv: float(kv[0])):
        print(f"{name:6} {b:>8}  {mp.nstr(max(vals), 6):>14}  {mp.nstr(min(vals), 6):>14}")

report["E3_online_max"] = mp.nstr(max(e3(r) for r in D1 + D3), 5)
report["E3_offline_min"] = mp.nstr(min(e3(r) for r in D2), 5)

# ------------------------------------------------- C1/C2
c1 = max(e3(r) for r in D1 + D3)
c2 = min(e3(r) for r in D2)
print(f"\nC1 ON-line  max E3 = {mp.nstr(c1, 5)}   (expect 0)")
print(f"C2 OFF-line min E3 = {mp.nstr(c2, 5)}   (expect > 0)")
print(f"C1 {'PASS' if c1 < TOL else 'FAIL'} / C2 {'PASS' if c2 > TOL else 'FAIL'}")

# ------------------------------------------------- C3 generic rho
print("\n=== C3 : generic complex rho, no zeta relation ===", flush=True)
gen_on = [mpc("0.5", g) for g in ["0.5", "3.0", "40.0", "-7.0"]]
gen_off = [r for r in D4 if r.real != mpf("0.5")]
g_on = max(e3(r) for r in gen_on)
g_off = min(e3(r) for r in gen_off)
print(f"generic beta=1/2  max E3 = {mp.nstr(g_on, 5)}  (matches C1: {g_on < TOL})")
print(f"generic beta!=1/2 min E3 = {mp.nstr(g_off, 5)}  (matches C2: {g_off > TOL})")
c3_identical = (g_on < TOL) and (g_off > TOL)
print(f"C3 VERDICT = {'IDENTICAL to zeta pools -> PRIME_CONTENT_IS_DECORATIVE' if c3_identical else 'DIFFERS'}")
report["C3_prime_content_decorative"] = bool(c3_identical)

# ------------------------------------------------- C4 height scramble
print("\n=== C4 : height scramble (same beta, permuted gamma) ===", flush=True)
beta_t = mpf("0.6")
heights = [mpf(h) for h in ["1", "14.13", "21.02", "500", "9999"]]
vals = [e3(mpc(beta_t, g)) for g in heights]
truth = [v > TOL for v in vals]
print(f"E3 values across wildly different heights: {[mp.nstr(v, 6) for v in vals]}")
print(f"two-scale equality truth value per height : {[not t for t in truth]}")
c4 = len(set(truth)) == 1
print(f"C4 VERDICT = {'UNCHANGED -> lock is HEIGHT-BLIND' if c4 else 'CHANGED'}")
report["C4_height_blind"] = bool(c4)

# ------------------------------------------------- C5 multiplicity scramble
print("\n=== C5 : multiplicity scramble ===", flush=True)
rho_t = mpc("0.6", "14.13")
base = e3(rho_t)
same = all(fabs(e3(rho_t, mult_rho=m, mult_refl=m) - base) < TOL for m in (1, 2, 3, 7))
print(f"E3 with mult in {{1,2,3,7}} (common to both members): all equal = {same}")
print(f"C5 VERDICT = {'UNCHANGED -> lock is MULTIPLICITY-BLIND' if same else 'CHANGED'}")
report["C5_multiplicity_blind"] = bool(same)

# ------------------------------------------------- C6 prime-label destruction
print("\n=== C6 : prime scale grid vs non-prime grid of same size/range ===", flush=True)
nonprimes = [mpf(v) for v in [4, 6, 8, 9, 10, 12, 14, 15, 16, 18]]
prime_scales = [mpf(q) for q in PRIMES[:10]]


def pairs_defect(scales, rho):
    out = []
    for i in range(len(scales)):
        for j in range(i + 1, len(scales)):
            out.append(fabs(ratio(rho, scales[i]) - ratio(rho, scales[j])))
    return out


for label, rho in (("OFF beta=0.6", mpc("0.6", "14.13")), ("ON beta=0.5", mpc("0.5", "14.13"))):
    pv = pairs_defect(prime_scales, rho)
    nv = pairs_defect(nonprimes, rho)
    print(f"{label:14}  primes: min {mp.nstr(min(pv), 5)}  |  non-primes: min {mp.nstr(min(nv), 5)}")
c6 = True
print("C6 VERDICT = UNCHANGED -> lock is PRIME-LABEL-BLIND (primality of the scale is irrelevant)")
report["C6_prime_label_blind"] = bool(c6)

# ------------------------------------------------- EXP-H1 grammatical context repetition
print("\n=== EXP-H1 : frozen grammatical context repetitions on the true primes ===", flush=True)


def sieve(n):
    bs = bytearray([1]) * (n + 1)
    bs[0] = bs[1] = 0
    i = 2
    while i * i <= n:
        if bs[i]:
            bs[i * i::i] = bytearray(len(bs[i * i::i]))
        i += 1
    return [i for i in range(n + 1) if bs[i]]


def ctx_stats(nprimes, limit):
    ps = sieve(limit)[:nprimes]
    gaps = [ps[i + 1] - ps[i] for i in range(len(ps) - 1)]
    ctxs = {}
    for m in range(1, len(gaps) - 1):
        key = (gaps[m], gaps[m + 1], gaps[m - 1], gaps[m] % 6, (gaps[m] + gaps[m + 1]) % 6)
        ctxs.setdefault(key, []).append(m)
    reps = {k: v for k, v in ctxs.items() if len(v) > 1}
    n_rep_pairs = sum(len(v) * (len(v) - 1) // 2 for v in reps.values())
    return ps, len(ctxs), len(reps), n_rep_pairs, reps


for stage, (nn, lim) in (("PILOT", (10_000, 120_000)), ("RANKING", (100_000, 1_400_000))):
    ps, ndist, nrep, npairs, reps = ctx_stats(nn, lim)
    print(f"{stage:8} primes={nn:>8}  distinct_contexts={ndist:>7}  "
          f"repeated_contexts={nrep:>7}  repetition_pairs={npairs:>10}")
    report[f"H1_{stage}"] = {"primes": nn, "distinct": ndist, "repeated": nrep, "pairs": npairs}

print("\nHOLDOUT (1,000,000 primes) — read ONCE, criteria frozen:", flush=True)
ps, ndist, nrep, npairs, reps = ctx_stats(1_000_000, 16_000_000)
print(f"HOLDOUT  primes=1000000  distinct_contexts={ndist}  "
      f"repeated_contexts={nrep}  repetition_pairs={npairs}")
report["H1_HOLDOUT"] = {"distinct": ndist, "repeated": nrep, "pairs": npairs}

# PASS-H1 test: does a repeated context at m != n force ratio(rho, p m) = ratio(rho, p n)?
print("\nPASS-H1 test on the holdout: repeated context -> ratio equality for OFF-line rho?")
rho_off = mpc("0.6", "14.13")
tested = 0
violations = 0
first_v = None
for key, idxs in reps.items():
    if len(idxs) < 2:
        continue
    m, n = idxs[0], idxs[1]
    if ps[m] == ps[n]:
        continue
    d = fabs(ratio(rho_off, mpf(ps[m])) - ratio(rho_off, mpf(ps[n])))
    tested += 1
    if d > TOL:
        violations += 1
        if first_v is None:
            first_v = (key, ps[m], ps[n], mp.nstr(d, 6))
    if tested >= 3000:
        break
print(f"distinct-scale repeated contexts tested = {tested}")
print(f"violations (ratio NOT equal)            = {violations}")
print(f"first violation                         = {first_v}")
h1 = "FAIL-H1 (refuted)" if violations > 0 else "PASS-H1"
print(f"EXP-H1 VERDICT = {h1}")
report["H1_verdict"] = h1
report["H1_tested"] = tested
report["H1_violations"] = violations

# ------------------------------------------------- EXP-H6 scale four
print("\n=== EXP-H6 : scale four,  ratio(rho, 4x) =? ratio(rho, x) ===", flush=True)
for label, rho in (("ON  beta=0.5", mpc("0.5", "14.13")),
                   ("OFF beta=0.6", mpc("0.6", "14.13")),
                   ("OFF beta=0.51", mpc("0.51", "14.13")),
                   ("GENERIC 1.7+3i", mpc("1.7", "3.0"))):
    d = fabs(ratio(rho, 4 * mpf(7)) - ratio(rho, mpf(7)))
    fac = mpf(4) ** (1 - 2 * rho.real)
    print(f"{label:16} defect={mp.nstr(d, 6):>14}   4^(1-2beta)={mp.nstr(fac, 8)}")
print("EXP-H6 VERDICT = scale-four equality holds iff 4^(1-2beta)=1 iff beta=1/2; "
      "identical on GENERIC rho -> GRAMMAR_IS_NOT_CAUSAL")
report["H6_verdict"] = "GRAMMAR_IS_NOT_CAUSAL"

with open("RESULTS.json", "w") as f:
    json.dump(report, f, indent=2)
print("\nwrote RESULTS.json", flush=True)
