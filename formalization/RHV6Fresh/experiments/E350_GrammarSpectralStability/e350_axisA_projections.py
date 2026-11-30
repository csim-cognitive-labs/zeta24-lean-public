#!/usr/bin/env python3
"""E350 — AXE A (PRODUCTEUR, premiers seuls) : extraction spectrale de (T, β) par projections sur fenêtres logarithmiques
translatées. Aucun zéro publié, aucun comptage, aucune coupure, aucune bande ; (T, β) libres ; aucune amplitude libre
(l'amplitude d'un mode du canal lissé est fixée par (T, β)).

Signal : g(u) = R(e^u) e^{−u/2}, R = reste lissé compilé, exact pour tout x > 1. Deux quadratures de P_T(U, L) = ∫ g e^{−iTu} du :
  « dense » (grille Δu = 10⁻³, trapèzes) et « événements premiers » (extrémités des écarts seulement, trapèzes en u).
Horizon = N écarts premiers consécutifs (borne supérieure hi = log p_{N+1}) ; borne inférieure lo = log 50 (principal) ou log 2,5.
Estimateur (par horizon, par fenêtre, par quadrature) :
  1. balayage |P_T(lo, hi)| sur T ∈ [10, 60] au pas 0,005 (jamais sous-échantillonné), pic global → raffinement parabolique ;
  2. β̂_trans = 1/2 + (1/H) log |P_T(U+H, L)|/|P_T(U, L)| (identité exacte d'un mode isolé), L = H = (hi − lo)/2 ;
     β̂_env = 1/2 + pente de log|P_T| sur huit fenêtres glissantes de longueur (hi − lo)/2 ;
  3. soustraction du mode retrouvé (amplitude fixée par (T̂, β̂_env)), itération K = 8, réduction du coût journalisée ;
  4. horizons 128, 500, 1000, 2000, 5000, 10000, 20000 ; fenêtres rectangulaire, de Hann, de Tukey ;
  5. lignes de base : β̂_trans avec L = H = K demi-tours du mode, pour tout U (marge contre K) ;
  6. fenêtres disjointes de même longueur (stabilité, axe E) ; 7. témoin ζ(s−δ)ζ(s+δ), δ = 0,1, même pipeline.
"""
import os, sys, math, json, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import e350_common as C

HERE = os.path.dirname(os.path.abspath(__file__))
T0 = time.time()
HORIZONS = [int(v) for v in os.environ.get("E350_HORIZONS", "128,500,1000,2000,5000,10000,20000").split(",")]
K = int(os.environ.get("E350_K", "8"))
TMIN, TMAX, TSTEP = 10.0, 60.0, 0.005
Tgrid = np.arange(TMIN, TMAX + TSTEP / 2, TSTEP)
LOG = []


def say(s):
    LOG.append(s); print(s, flush=True)


CH = C.Channels(max(HORIZONS))
say(f"crible jusqu'à {CH.pmax} ({time.time() - T0:.1f}s)")


def signal(channel, ngaps, quad, lo):
    P, u, du, R, g = CH.samples(channel, ngaps)
    hi = float(u[-1])
    if quad == "dense":
        ud, gd = C.dense(CH, channel, lo, hi, 1e-3); return ud, gd, lo, hi
    m = u >= lo
    return u[m], g[m], lo, hi


def extract(channel, ngaps, taper="rect", quad="dense", lo=math.log(50), Kmodes=K, tag=""):
    u, g, lo, hi = signal(channel, ngaps, quad, lo)
    if hi - lo < 1.0:
        return None
    L = (hi - lo) / 2; H = L
    resid = g.copy(); modes = []
    for k in range(Kmodes):
        spec = np.abs(C.projection_scan(resid, u, Tgrid, lo, hi, taper))
        i = int(np.argmax(spec)); T = C.refine_peak(resid, u, float(Tgrid[i]), lo, hi, taper)
        b_tr, P0, P1 = C.beta_from_translation(resid, u, T, lo, L, H, taper)
        b_env = C.beta_from_envelope_fit(resid, u, T, lo, hi, taper)
        b_use = min(max(b_env if not math.isnan(b_env) else b_tr, 0.02), 0.98)
        m = C.mode_normalized(T, b_use, u)
        red = 1 - float(np.sum((resid - m) ** 2)) / float(np.sum(resid ** 2))
        contrast = float(spec[i] / np.median(spec))
        modes.append(dict(T=T, beta_trans=b_tr, beta_env=b_env, beta_used=b_use, peak=float(spec[i]), contrast=contrast, cost_reduction=red))
        say(f"  [{tag}] mode {k + 1}: T̂={T:.4f} β̂_trans={b_tr:.4f} β̂_env={b_env:.4f} contraste={contrast:.1f} réduction={red:.4f} ({time.time() - T0:.0f}s)")
        resid = resid - m
    return dict(channel=channel, ngaps=ngaps, taper=taper, quad=quad, lo=lo, hi=hi, L=L, H=H, modes=modes)


OUT = {"horizons": [], "variants": [], "baselines": [], "disjoint": [], "witness": None}
for ng in HORIZONS:
    say(f"=== zêta, {ng} écarts, dense, hann, lo=log 50")
    r = extract("zeta", ng, "hann", "dense", math.log(50), K, f"ζ {ng}")
    if r: OUT["horizons"].append(r)
for ng in [5000, max(HORIZONS)]:
    for quad in ["dense", "primes"]:
        for tp in ["rect", "hann", "tukey"]:
            for lo in [math.log(2.5), math.log(50)]:
                if quad == "dense" and tp == "hann" and lo > 3: continue
                say(f"=== zêta, {ng} écarts, {quad}, {tp}, lo={lo:.2f}")
                r = extract("zeta", ng, tp, quad, lo, 5, f"ζ {ng} {quad} {tp} lo={lo:.1f}")
                if r: OUT["variants"].append(r)
ref = OUT["horizons"][-1]; u, g, lo, hi = signal("zeta", ref["ngaps"], "dense", math.log(50))
for m in ref["modes"][:5]:
    T = m["T"]; rows = []
    for Kh in [1, 2, 4, 8, 16, 32, 64, 128, 256]:
        L = Kh * math.pi / T
        if 2 * L > hi - lo: break
        vals = []; U = lo
        while U + 2 * L <= hi:
            b, _, _ = C.beta_from_translation(g, u, T, U, L, L, "hann")
            if not math.isnan(b): vals.append(b)
            U += L / 2
        if len(vals) >= 2:
            vals = np.array(vals)
            rows.append(dict(K=Kh, n=len(vals), median=float(np.median(vals)), margin_median=float(np.median(np.abs(vals - 0.5))),
                             iqr=float(np.quantile(vals, 0.75) - np.quantile(vals, 0.25)), max_abs=float(np.max(np.abs(vals - 0.5)))))
    OUT["baselines"].append(dict(T=T, rows=rows))
    say(f"  ligne de base T̂={T:.3f}: " + " ; ".join(f"K={r['K']} marge {r['margin_median']:.3f} IQR {r['iqr']:.3f}" for r in rows))
for m in ref["modes"][:3]:
    T = m["T"]; rows = []
    for Lw in [1.0, 2.0, 3.0]:
        U = lo
        while U + 2 * Lw <= hi:
            b, _, _ = C.beta_from_translation(g, u, T, U, Lw, Lw, "hann"); rows.append(dict(L=Lw, U=U, beta=b)); U += 2 * Lw
    OUT["disjoint"].append(dict(T=T, rows=rows))
    for Lw in [1.0, 2.0, 3.0]:
        say(f"  disjoint T̂={T:.3f} L=H={Lw}: " + ", ".join(f"{r['beta']:.3f}" for r in rows if r["L"] == Lw))
say("=== témoin δ = 0,1, 20000 écarts, dense, hann")
OUT["witness"] = extract("witness", max(HORIZONS), "hann", "dense", math.log(50), 6, "W")
OUT["elapsed_s"] = time.time() - T0
json.dump(OUT, open(os.path.join(HERE, "data", "e350_axisA_results.json"), "w"), indent=1)
open(os.path.join(HERE, "data", "e350_axisA_log.md"), "w").write("\n".join(LOG) + "\n")
say(f"terminé en {time.time() - T0:.0f}s")
