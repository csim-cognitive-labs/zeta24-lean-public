#!/usr/bin/env python3
"""Attaque 1/6 Zeta24 Tours (Charles, 2026-12-16) : caps individuels +
sélection des porteurs + phases/signes des contacts, pour borner la somme
des autres Tours au même raccord.

Route : Tours = contacts/écarts sur l'axe algébrique/réel, pas spectrale.
Contact d'une Tour de hauteur gamma au raccord (a,p,b), p premier :
  c(gamma) = 2 Re J(1/2 + i gamma),
  J(rho) = [corde de x^rho en p] / (rho (rho-1))
         = int_a^b tent(t) t^{rho-2} dt        (identité tent, vérifiée)
donc c(gamma) = 2 Re int tent(t) t^{-3/2} e^{i gamma log t} dt,
cap individuel uniforme en gamma : |c| <= 2 int tent(t) t^{-3/2} dt.

Tests :
 H1 caps + m_i dans [0,1] + signes bornent la somme au même raccord
    mieux que l'intervalle [somme négative, somme positive] ?
 H2 annulation typique si sélection indépendante de la phase ?
 H3 diversité de phases multi-raccords (même sélection globale)
    épingle-t-elle la somme cible ? contrôle mélangé (shuffle).
 H4 les caps de contact décroissent-ils avec gamma (enroulement) ?
Aucun push, aucune claim RH. Sortie : results.json à côté du script.
"""
import json, math, pathlib
import numpy as np
from scipy.integrate import quad
from scipy.optimize import linprog

HERE = pathlib.Path(__file__).resolve().parent
N = 200
TOTAL_VAR = 0.046201

# --- hauteurs des 200 premières Tours (cache local, sinon mpmath) ---
cache = HERE / "gammas200.json"
if cache.exists():
    gam = np.array(json.loads(cache.read_text()), float)
else:
    import mpmath as mp
    mp.mp.dps = 15
    gam = np.array([float(mp.im(mp.zetazero(n))) for n in range(1, N + 1)])
    cache.write_text(json.dumps([float(x) for x in gam]))
assert len(gam) == N
w = 2.0 / (0.25 + gam ** 2)          # poids porteur / variance
tail_var = TOTAL_VAR - float(w.sum())


def contacts(a, p, b):
    rho = 0.5 + 1j * gam
    chord = ((b - p) * a ** rho + (p - a) * b ** rho) / (b - a) - p ** rho
    return 2.0 * np.real(chord / (rho * (rho - 1)))


def tent_cap(a, p, b):
    tent = lambda t: ((t - a) * (b - p) / (b - a) if t <= p
                      else (p - a) * (b - t) / (b - a))
    val, _ = quad(lambda t: tent(t) * t ** -1.5, a, b, points=[p])
    return 2.0 * val


def tent_contact_check(a, p, b, idx):
    """Vérifie c(gamma) = 2 Re int tent(t) t^{-3/2} e^{i gamma log t} dt."""
    tent = lambda t: ((t - a) * (b - p) / (b - a) if t <= p
                      else (p - a) * (b - t) / (b - a))
    g = float(gam[idx])
    re, _ = quad(lambda t: tent(t) * t ** -1.5 * math.cos(g * math.log(t)),
                 a, b, points=[p], limit=200)
    return 2.0 * re


def lp_range(c, Aeq=None, beq=None, Aub=None, bub=None, bounds=(0.0, 1.0)):
    kw = dict(A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq,
              bounds=[bounds] * N, method="highs")
    r_max = linprog(-c, **kw)
    r_min = linprog(c, **kw)
    return [float(r_min.fun), float(-r_max.fun)]


# --- défaut exact D et base (repris des audits locaux) ---
def primes_upto(n):
    s = bytearray(b"\x01") * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** .5) + 1):
        if s[i]:
            s[i * i::i] = b"\x00" * len(s[i * i::i])
    return [i for i, v in enumerate(s) if v]


PR = primes_upto(20000)
PS = set(PR)


def Lambda(nu):
    if nu in PS:
        return math.log(nu)
    n = nu
    for q in PR:
        if q * q > n:
            break
        if n % q == 0:
            while n % q == 0:
                n //= q
            return math.log(q) if n == 1 else 0.0
    return 0.0


def chord_f(f, a, p, b):
    return ((b - p) * f(a) + (p - a) * f(b)) / (b - a) - f(p)


def defect_base(a, p, b):
    factor = (p - a) * (b - p) / (b - a)
    D = factor * sum(Lambda(nu) * (((nu - a) / (p - a)) if nu <= p
                                   else ((b - nu) / (b - p))) / nu
                     for nu in range(a + 1, b))
    main = lambda x: x * (math.log(x) - 1 - 0.5772156649015329) \
        + math.log(2 * math.pi)
    triv = lambda x: sum(x ** (-2 * k) / (2 * k * (2 * k + 1))
                         for k in range(1, 50))
    base = chord_f(main, a, p, b) - chord_f(triv, a, p, b)
    return D, base


MAIN = [(97, 101, 103), (541, 547, 557), (1009, 1013, 1019),
        (4999, 5003, 5009)]

raccords = []
for tr in MAIN:
    a, p, b = tr
    c = contacts(a, p, b)
    cap = tent_cap(a, p, b)
    D, base = defect_base(a, p, b)
    residual = base - float(c.sum()) - D
    bins = {}
    for lo, hi in [(0, 50), (50, 100), (100, 200), (200, 400)]:
        m = (gam >= lo) & (gam < hi)
        bins[f"{lo}-{hi}"] = dict(n=int(m.sum()),
                                  mean_abs=float(np.abs(c[m]).mean()),
                                  max_abs=float(np.abs(c[m]).max()))
    raccords.append(dict(
        triple=list(tr), log_width=math.log(b / a),
        sum_m1=float(c.sum()), sum_abs=float(np.abs(c).sum()),
        pos_sum=float(c[c > 0].sum()), neg_sum=float(c[c < 0].sum()),
        rms_others=float(np.sqrt((c ** 2).sum())),
        cancel_ratio=float(abs(c.sum()) / np.abs(c).sum()),
        n_positive=int((c > 0).sum()),
        monotone_abs_violations=int((np.abs(c[1:]) > np.abs(c[:-1])).sum()),
        tent_cap=cap, max_abs=float(np.abs(c).max()),
        max_over_cap=float(np.abs(c).max() / cap),
        bound_200cap_over_sum_abs=float(200 * cap / np.abs(c).sum()),
        max_abs_over_w=float(np.max(np.abs(c) / w)),
        gamma_at_max_abs_over_w=float(gam[np.argmax(np.abs(c) / w)]),
        bins=bins,
        D=D, base=base, residual_m1=float(residual),
        residual_over_rms=float(abs(residual) / np.sqrt((c ** 2).sum())),
        # LP sélection au même raccord
        lp_m01=lp_range(c),
        lp_m0_1p1_budget_eq=lp_range(c, Aeq=w[None, :], beq=[w.sum()],
                                     bounds=(0.0, 1.1)),
        lp_m0_2_budget_eq=lp_range(c, Aeq=w[None, :], beq=[w.sum()],
                                   bounds=(0.0, 2.0)),
        lp_extra_budget_tail=lp_range(c, Aub=w[None, :], bub=[tail_var]),
        lp_m_0p9_1p1=lp_range(c, bounds=(0.9, 1.1)),
    ))

# identité tent : contrôle numérique sur un raccord, 3 Tours
tent_check = []
for idx in [0, 49, 199]:
    a, p, b = MAIN[1]
    tent_check.append(dict(idx=idx, gamma=float(gam[idx]),
                           contact=float(contacts(a, p, b)[idx]),
                           tent_integral=tent_contact_check(a, p, b, idx)))

# --- scan de raccords premiers 50..10000 : annulation et phases ---
triples = [(PR[i - 1], PR[i], PR[i + 1]) for i in range(1, len(PR) - 1)
           if 50 <= PR[i] <= 10000]
C = np.array([contacts(*t) for t in triples])
ps = np.array([t[1] for t in triples], float)
sums, sabs = C.sum(1), np.abs(C).sum(1)
pos = np.where(C > 0, C, 0).sum(1)
rms = np.sqrt((C ** 2).sum(1))


def quant(x):
    return dict(median=float(np.median(x)), q10=float(np.quantile(x, .1)),
                q90=float(np.quantile(x, .9)))


scan = dict(n_raccords=len(triples),
            cancel_ratio=quant(np.abs(sums) / sabs),
            pos_over_sum_abs=quant(pos / sabs),
            sum_abs_over_rms=quant(sabs / rms),
            abs_sum_over_rms=quant(np.abs(sums) / rms),
            pos_over_rms=quant(pos / rms),
            n_positive_frac=quant((C > 0).mean(1)))

rng = np.random.default_rng(20261216)
decorr = []
for lo, hi in [(0.005, 0.02), (0.02, 0.05), (0.05, 0.15),
               (0.15, 0.5), (0.5, 2.0)]:
    vals = []
    for _ in range(4000):
        i, j = rng.integers(0, len(ps), 2)
        if lo <= abs(math.log(ps[i] / ps[j])) < hi:
            vals.append(float(C[i] @ C[j] /
                              math.sqrt((C[i] @ C[i]) * (C[j] @ C[j]))))
    if vals:
        decorr.append(dict(dlogp=[lo, hi], n=len(vals),
                           mean_corr=float(np.mean(vals)),
                           mean_abs_corr=float(np.mean(np.abs(vals)))))

# sélection aléatoire indépendante de la phase (typique, pas pire cas)
typical = []
for tr in MAIN:
    c = contacts(*tr)
    for keep in [0.9, 0.5]:
        sims = np.array([float((rng.binomial(1, keep, N) * c).sum())
                         for _ in range(4000)])
        typical.append(dict(triple=list(tr), keep=keep,
                            mean=float(sims.mean()), sd=float(sims.std()),
                            sd_over_rms=float(sims.std() /
                                              np.sqrt((c ** 2).sum())),
                            pos_sum=float(c[c > 0].sum()),
                            pos_over_sd=float(c[c > 0].sum() / sims.std())))

# --- multi-raccords : même sélection globale m dans [0,1],
#     sommes auxiliaires contraintes à la baseline (tolérance en RMS) ---
def multi_raccord(target_p, Ks, tol_frac=0.0, shuffle=False, seed=0):
    ti = int(np.argmin(np.abs(ps - target_p)))
    c0 = C[ti]
    cand = [i for i in range(len(ps))
            if abs(math.log(ps[i] / ps[ti])) > 0.05]
    order = sorted(cand, key=lambda i: math.log(ps[i]))
    aux_all = [order[int(round(x))]
               for x in np.linspace(0, len(order) - 1, 200)]
    rng2 = np.random.default_rng(seed)
    out = []
    for K in Ks:
        if K == 0:
            out.append(dict(K=0, lo=float(c0[c0 < 0].sum()),
                            hi=float(c0[c0 > 0].sum())))
            continue
        idx = ([aux_all[int(round(x))]
                for x in np.linspace(0, len(aux_all) - 1, K)]
               if K > 1 else [aux_all[len(aux_all) // 2]])
        A = C[idx].copy()
        if shuffle:
            for r in range(K):
                rng2.shuffle(A[r])
        row_rms = np.sqrt((A ** 2).sum(1))
        An = A / row_rms[:, None]          # normalisation numérique
        beq = An.sum(1)
        if tol_frac == 0.0:
            lo, hi = lp_range(c0, Aeq=An, beq=beq)
        else:
            tol = tol_frac * row_rms / row_rms   # = tol_frac, unités An
            Aub = np.vstack([An, -An])
            bub = np.concatenate([beq + tol, -beq + tol])
            lo, hi = lp_range(c0, Aub=Aub, bub=bub)
        out.append(dict(K=K, lo=lo, hi=hi, width=hi - lo))
    return dict(target=float(ps[ti]), baseline=float(c0.sum()), rows=out)


multi = []
for tp in [101, 547, 1013, 5003]:
    multi.append(dict(
        exact=multi_raccord(tp, [0, 5, 20, 50, 80, 100]),
        tol_0p1rms=multi_raccord(tp, [20, 50, 100], tol_frac=0.1),
        tol_0p5rms=multi_raccord(tp, [20, 50, 100], tol_frac=0.5),
        shuffle_exact=multi_raccord(tp, [20, 50, 100], shuffle=True),
    ))

out = dict(total_var=TOTAL_VAR, tail_var_beyond200=tail_var,
           sum_w_200=float(w.sum()), raccords=raccords,
           tent_check=tent_check, scan=scan, decorrelation=decorr,
           typical_random_selection=typical, multi_raccord=multi)
(HERE / "results.json").write_text(json.dumps(out, indent=1))
print(json.dumps(out, indent=1))
