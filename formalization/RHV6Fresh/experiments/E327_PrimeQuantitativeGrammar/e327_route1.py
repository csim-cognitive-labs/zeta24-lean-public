"""E327 ROUTE 1 - prédiction causale (sans fuite) des sommes de fenêtre futures R_{a,a+m}.
Information strictement avant l'indice a (gaps g_{a-1}, g_{a-2}, ... ; g_a est FUTUR).
Premiers seuls. Cible/variables normalisées par log p_a (normalisation explicite) ; erreurs rapportées en unités brutes."""
import sys, time, json
import numpy as np
from e327_common import *

NMAX = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**9
FIT_LO, FIT_HI = 2e5, 1e7          # échelles d'ajustement (p_a)
TEST_LO = 1e8                      # échelles de test (p_a >= 1e8), disjointes de l'ajustement
MS = [1, 12, 24, 36, 1000, 10000, 100000, 1000000]
H, D = 100, 200                    # lags pour F_AR / F_cls
t0 = time.time()
p = get_primes(NMAX); S = Seq(p); n = S.n
L_all = S.logp[:-1]
u = S.r / L_all
ci = cls_index(S.cls); ci3 = np.minimum(ci, 2).astype(np.int64)
PR = S.prefix_r()
cc = [np.concatenate([[0], np.cumsum(ci == c, dtype=np.int32)]) for c in range(3)]
P = S.p
def aidx(x): return int(np.searchsorted(P[:n], x, 'left'))
a_fit0, a_fit1, a_test0 = aidx(FIT_LO), aidx(FIT_HI), aidx(TEST_LO)

# ---------- statistiques L4 (ajustement uniquement) ----------
uf = u[a_fit0:a_fit1]; cf = ci3[a_fit0:a_fit1]
mu = np.zeros((3, D + 1)); be = np.zeros((3, D + 1)); m0 = np.zeros(3)
Cpool = np.zeros(D + 1); mupool = np.zeros(D + 1); bepool = np.zeros(D + 1)
um = uf.mean(); uv = uf.var(); mp0 = um
Kab = np.zeros((3, 3, 51))  # K_ab(h) centrée, h<=50 (statistique rapportée)
for c in range(3):
    mk = cf == c
    m0[c] = uf[mk].mean()
for d in range(1, D + 1):
    x0, x1, c0 = uf[:-d], uf[d:], cf[:-d]
    Cpool[d] = np.mean((x0 - um) * (x1 - um))
    bepool[d] = Cpool[d] / uv; mupool[d] = um
    for c in range(3):
        mk = c0 == c
        mu[c, d] = x1[mk].mean()
        v = x0[mk].var()
        be[c, d] = np.mean((x0[mk] - m0[c]) * (x1[mk] - mu[c, d])) / v
    if d <= 50:
        c1 = cf[d:]
        for a in range(3):
            for b in range(3):
                mm = (c0 == a) & (c1 == b)
                Kab[a, b, d] = np.sum((x0 - um)[mm] * (x1 - um)[mm]) / len(x0)

def Wtables(mw):
    """poids cumulés sur j<mw, d=k+j<=D."""
    Wmu = np.zeros((3, H + 1)); Wbe = np.zeros((3, H + 1)); Wmp = np.zeros(H + 1); Wbp = np.zeros(H + 1)
    cm = np.cumsum(np.concatenate([np.zeros((3, 1)), mu[:, 1:]], 1), 1)
    cb = np.cumsum(np.concatenate([np.zeros((3, 1)), be[:, 1:]], 1), 1)
    cmp_ = np.cumsum(mupool); cbp = np.cumsum(bepool)
    for k in range(1, H + 1):
        hi = min(k + mw - 1, D)
        if hi < k: continue
        Wmu[:, k] = cm[:, hi] - cm[:, k - 1]; Wbe[:, k] = cb[:, hi] - cb[:, k - 1]
        Wmp[k] = cmp_[hi] - cmp_[k - 1]; Wbp[k] = cbp[hi] - cbp[k - 1]
    return Wmu, Wbe, Wmp, Wbp

def features(A, mw, need):
    """dictionnaire de blocs de variables pour les indices de départ A (tous < A: strictement passé)."""
    L = L_all[A]; f = {"L": L}
    for K in range(1, 7):
        w = np.zeros(len(A), np.int64)
        for k in range(1, K + 1): w += ci3[A - k] * 3 ** (k - 1)
        f[f"w{K}"] = w
    if "cont" in need:
        cnt = [(cc[c][A] - cc[c][A - 36]) / 36.0 for c in range(3)]
        f["cnt"] = np.stack(cnt + [cnt[1] - cnt[2]], 1)               # fréquences + (#AB-#BA)/36
        cols = [u[A - k] for k in range(1, 13)]                          # gaps passés exacts (g/L - 1)
        cols.append(L - 14.0)                                             # log p_a (centré)
        for w in (12, 36, 100, 1000, 10000):
            cols.append((PR[A] - PR[A - w]) / (L * np.sqrt(w)))           # résidus passés par fenêtre
        cols.append(PR[A] / np.sqrt(P[A].astype(float)))                  # R_{0,a}/sqrt(p_a)
        f["c3"] = np.stack(cols, 1)
    if "F" in need:
        Wmu, Wbe, Wmp, Wbp = Wtables(mw)
        Fc = np.zeros(len(A)); Fp = np.zeros(len(A))
        for k in range(1, H + 1):
            c = ci3[A - k]; x = u[A - k]
            Fc += Wmu[c, k] + Wbe[c, k] * (x - m0[c])
            Fp += Wmp[k] + Wbp[k] * (x - mp0)
        f["F"] = np.stack([Fc, Fp], 1)
    return f

def ols(X, y, lam=1e-6):
    mu_, sd = X.mean(0), X.std(0) + 1e-12
    Z = (X - mu_) / sd
    A_ = Z.T @ Z + lam * len(y) * np.eye(Z.shape[1])
    b = np.linalg.solve(A_, Z.T @ (y - y.mean()))
    return (mu_, sd, b, y.mean())
def pred_ols(model, X):
    mu_, sd, b, y0 = model; return ((X - mu_) / sd) @ b + y0

LEVELS = ["L1_K1", "L1_K2", "L1_K3", "L2", "L3", "L4"]
nparams = {"L1_K1": 3, "L1_K2": 9, "L1_K3": 27, "L2": 733, "L3": 733 + 19, "L4": 733 + 21}

def fit_levels(mw):
    stride = max(1, mw // 10)
    A = np.arange(a_fit0, a_fit1 - mw, stride)
    f = features(A, mw, {"cont", "F"})
    y = (PR[A + mw] - PR[A]) / f["L"]
    neff = (a_fit1 - a_fit0) / mw
    mdl = {"mu0": y.mean(), "neff": neff, "nrows": len(A)}
    for K in (1, 2, 3):
        nc = 3 ** K; s = np.bincount(f[f"w{K}"], y, nc); c = np.bincount(f[f"w{K}"], None, nc)
        mdl[f"tab{K}"] = np.where(c > 0, s / np.maximum(c, 1), y.mean())
    nc = 729; s = np.bincount(f["w6"], y, nc); c = np.bincount(f["w6"], None, nc)
    mdl["tab6"] = np.where(c > 0, s / np.maximum(c, 1), y.mean())
    res2 = y - mdl["tab6"][f["w6"]]
    mdl["m2"] = ols(f["cnt"], res2)
    res2b = res2 - pred_ols(mdl["m2"], f["cnt"])
    X3 = f["c3"]; mdl["m3"] = ols(np.hstack([f["cnt"], X3]), res2)
    X4 = np.hstack([f["cnt"], X3, f["F"]]); mdl["m4"] = ols(X4, res2)
    return mdl

def predict_level(mdl, lev, f):
    if lev == "naive": return np.full(len(f["L"]), mdl["mu0"])
    if lev.startswith("L1_K"): K = int(lev[-1]); return mdl[f"tab{K}"][f[f"w{K}"]]
    base = mdl["tab6"][f["w6"]]
    if lev == "L2": return base + pred_ols(mdl["m2"], f["cnt"])
    if lev == "L3": return base + pred_ols(mdl["m3"], np.hstack([f["cnt"], f["c3"]]))
    if lev == "L4": return base + pred_ols(mdl["m4"], np.hstack([f["cnt"], f["c3"], f["F"]]))

# bins d'évaluation (demi-décades)
edges = [2e5, 1e6, 3.16e6, 1e7, 1e8, 2.154e8, 4.642e8, 1e9]
edges = [e for e in edges if e <= NMAX * 1.0001]
if edges[-1] < NMAX * 0.99 and NMAX > 1e8: edges.append(float(NMAX))
roles = []
for lo in edges[:-1]:
    roles.append("fit(in-sample)" if lo < FIT_HI else ("intermediaire(non utilise)" if lo < TEST_LO else "test(hors-echelle)"))

results = {"meta": {"NMAX": NMAX, "n_primes": int(len(p)), "fit_range": [FIT_LO, FIT_HI], "test_lo": TEST_LO, "H": H, "D": D,
                    "precision": "RMSE arrondis 4 décimales, rapports 4 décimales",
                    "normalisation": "cible y/log p_a ; variables passées normalisées par log p_a (ou sqrt(w)·log p_a, sqrt(p_a)) ; erreurs rapportées BRUTES (unités de R)",
                    "L4_stats_fit_only": {"C_pool_h1_5": rnd(Cpool[1:6], 5).copy() if False else rnd(Cpool[1:6], 5), "var_u_fit": rnd(uv, 5)}},
           "windows": {}}
KabOut = {f"{a}{b}": rnd(Kab[a, b, 1:6], 6) for a in range(3) for b in range(3)}
results["meta"]["L4_Kab_centered_fit_h1_5_classes_idx(0,2,4)"] = KabOut

rng = np.random.default_rng(327)
for mw in MS:
    tm = time.time()
    entry = {"m": mw}
    if mw == 1000000:
        entry["statut"] = "non faisable : fenêtre d'ajustement < 1e7 contient 6,5e5 premiers < 1e6 (aucune fenêtre disjointe d'ajustement)"
        # naive seulement : moyenne nulle -> erreur de la prédiction constante 0 en test (information, pas de modèle)
    mdl = fit_levels(mw) if mw < 1000000 else None
    entry["neff_fit"] = None if mdl is None else rnd(mdl["neff"], 1)
    bins = []
    for bi in range(len(edges) - 1):
        a0, a1 = aidx(edges[bi]), aidx(edges[bi + 1])
        if a1 - a0 < 3 * mw: continue
        stride = max(mw, (a1 - a0) // 100000)
        A = np.arange(a0 + 12000 if a0 < 12000 else a0, a1 - mw, stride)
        if len(A) < 5: continue
        y_raw = PR[A + mw] - PR[A]
        rec = {"bin": [edges[bi], edges[bi + 1]], "role": roles[bi], "n_windows": int(len(A)),
               "mean_p": float(P[A].mean()), "rmse_zero_pred": float(np.sqrt(np.mean(y_raw ** 2))),
               "std_y": float(y_raw.std()), "mean_y": float(y_raw.mean())}
        if mdl is not None:
            f = features(A, mw, {"cont", "F"})
            for lev in ["naive"] + LEVELS:
                if lev != "naive" and mdl["neff"] < 20 * nparams[lev]:
                    rec[lev] = None; continue
                yh = predict_level(mdl, lev, f) * f["L"]
                e = y_raw - yh
                rec[lev] = {"rmse": float(np.sqrt(np.mean(e ** 2))), "bias": float(e.mean()), "sse": float(np.sum(e ** 2))}
        bins.append(rec)
    entry["bins"] = bins
    # agrégats test et exposants
    summ = {}
    levs = ["naive"] + LEVELS
    test = [b for b in bins if b["role"].startswith("test")]
    allout = [b for b in bins if not b["role"].startswith("fit")]
    for lev in levs:
        if mdl is None or not test or any(b.get(lev) is None for b in test): summ[lev] = None; continue
        nt = sum(b["n_windows"] for b in test)
        rm = np.sqrt(sum(b[lev]["sse"] for b in test) / nt)
        rn = np.sqrt(sum(b["naive"]["sse"] for b in test) / nt)
        xs = np.log([b["mean_p"] for b in test]); ys = np.log([b[lev]["rmse"] for b in test])
        expo = float(np.polyfit(xs, ys, 1)[0]) if len(test) >= 2 else None
        xs2 = np.log([b["mean_p"] for b in bins]); ys2 = np.log([b[lev]["rmse"] for b in bins if b.get(lev)]) if all(b.get(lev) for b in bins) else None
        expo_all = float(np.polyfit(xs2, ys2, 1)[0]) if ys2 is not None and len(bins) >= 2 else None
        summ[lev] = {"rmse_test": rm, "ratio_to_naive": rm / rn, "exponent_test": expo, "exponent_all_bins": expo_all}
    entry["summary_test"] = summ
    results["windows"][str(mw)] = entry
    print(f"[R1] m={mw} fait {time.time()-tm:.1f}s (total {time.time()-t0:.0f}s)", flush=True)

json.dump(rnd(results, 4), open(os.path.join(HERE, "results_route1.json"), "w"), indent=1)
print("route 1 terminée", time.time() - t0)
