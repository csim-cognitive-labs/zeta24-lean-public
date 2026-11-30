"""E327 ROUTE 2 - analyse structurelle exacte rétrospective (tous les gaps observés), premiers seuls + suites synthétiques de comparaison."""
import sys, time, json, math
import numpy as np
from e327_common import *
from e327_controls import *

NMAX = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**9
NCTRL = int(float(sys.argv[2])) if len(sys.argv) > 2 else 10**8
MBLK = [12, 24, 36, 100, 1000, 10000]
QS = [0.01, 0.05, 0.5, 0.95, 0.99]
CAP_C, CAP_K, HC, HK = 20_000_000, 4_000_000, 200, 50
t0 = time.time()
checks = []   # (nom, passe, détail)
def chk(name, ok, detail): checks.append({"check": name, "pass": bool(ok), "detail": detail}); print(("PASS " if ok else "FAIL ") + name, detail, flush=True)

def prefixes(S):
    r = S.r; out = {}
    for nm, v in (("r", r), ("q", r * r), ("pp", np.maximum(r, 0)), ("nn", np.maximum(-r, 0)),
                  ("pp2", np.maximum(r, 0) ** 2), ("nn2", np.maximum(-r, 0) ** 2)):
        a = np.zeros(len(r) + 1); np.cumsum(v, out=a[1:]); out[nm] = a
    return out

def E_of(S, PR, i):  # E_m = R_{0,m}+2-log p_m
    return PR[i] + 2.0 - S.logp[i]

def block_stats(PRE, a, b, m, rm2, var_r):
    nb = (b - a) // m
    if nb < 4: return None
    idx = a + m * np.arange(nb + 1)
    d = lambda k: PRE[k][idx[1:]] - PRE[k][idx[:-1]]
    Sb, Q, Pp, Nn, P2, N2 = d("r"), d("q"), d("pp"), d("nn"), d("pp2"), d("nn2")
    cross = Sb ** 2 - Q
    pos = (Pp ** 2 - P2) + (Nn ** 2 - N2)   # = 2 * somme des produits r_i r_j > 0 (i<j)
    neg = -2.0 * Pp * Nn            # = 2 * somme des produits r_i r_j < 0 (i<j)
    err = np.max(np.abs(pos + neg - cross)) / max(1e-300, np.mean(Q))
    # fenêtres consécutives
    R2 = PRE["r"][idx[2:]] - PRE["r"][idx[:-2]]
    prod = Sb[:-1] * Sb[1:]
    err2 = np.max(np.abs(R2 ** 2 - (Sb[:-1] ** 2 + Sb[1:] ** 2 + 2 * prod))) / max(1e-300, np.mean(R2 ** 2))
    cs = np.corrcoef(Sb[:-1], Sb[1:])[0, 1]
    VR = Sb.var() / (m * var_r)
    return {"nb": int(nb), "mean_S2_over_m_E_r2": float(np.mean(Sb ** 2) / (m * rm2)), "VR_centered": float(VR),
            "share_cross": float(cross.sum() / (Sb ** 2).sum()),
            "cross_mean": float(cross.mean()), "cross_pos_mean_blocks": float(np.maximum(cross, 0).mean()),
            "cross_neg_mean_blocks": float(np.minimum(cross, 0).mean()), "frac_blocks_cross_pos": float((cross > 0).mean()),
            "cross_q": [float(x) for x in np.quantile(cross, QS)],
            "pairs_pos_mean": float(pos.mean()), "pairs_neg_mean": float(neg.mean()),
            "consec_prod_mean": float(prod.mean()), "consec_frac_pos": float((prod > 0).mean()),
            "consec_corr": float(cs), "consec_prod_over_S2": float(prod.mean() / np.mean(Sb ** 2)),
            "absS_q": [float(x) for x in np.quantile(np.abs(Sb), [0.5, 0.95, 0.99])],
            "err_pos_neg_identity": float(err), "err_consecutive_identity": float(err2)}

def estats(S, PR, a, b):
    i = np.arange(a, b, max(1, (b - a) // 2_000_000))
    E = E_of(S, PR, i); x = S.p[i].astype(float)
    ab = np.abs(E) / np.sqrt(x); ab2 = ab / np.log(x) ** 2
    return {"rms_E": float(np.sqrt(np.mean(E ** 2))), "mean_E_over_sqrtx": float(np.mean(E / np.sqrt(x))),
            "absE_sqrt_q": [float(v) for v in np.quantile(ab, [0.5, 0.99])], "absE_sqrt_max": float(ab.max()),
            "absE_sqrt_log2_max": float(ab2.max()), "absE_sqrt_log2_q99": float(np.quantile(ab2, 0.99)),
            "mean_x": float(x.mean())}

def rstats(r, logp):
    x = r; mu = x.mean(); sd = x.std()
    return {"mean": float(mu), "std": float(sd), "skew": float(np.mean(((x - mu) / sd) ** 3)),
            "kurt": float(np.mean(((x - mu) / sd) ** 4)), "q": [float(v) for v in np.quantile(x[:: max(1, len(x) // 2_000_000)], QS)],
            "std_over_logp": float(np.std(x / logp))}

def autoc(x, H):
    x = x - x.mean(); v = float(np.dot(x, x) / len(x))
    return v, [float(np.dot(x[:-h], x[h:]) / (len(x) - h)) for h in range(1, H + 1)]

def kab(x, cl, H, mode):
    """K_ab(h)=1/(N-h) sum r_j r_{j+h}[c_j=a][c_{j+h}=b]. mode: raw | dec (centré décade) | cls (centré par classe)."""
    xs = x.copy()
    if mode == "dec": xs = x - x.mean()
    ys = []
    for c in range(3):
        mk = (cl == c)
        if mode == "cls": ys.append(np.where(mk, x - x[mk].mean(), 0.0))
        else: ys.append(np.where(mk, xs, 0.0))
    out = np.zeros((3, 3, H))
    for h in range(1, H + 1):
        for a in range(3):
            for b in range(3):
                out[a, b, h - 1] = np.dot(ys[a][:-h], ys[b][h:]) / (len(x) - h)
    return out

def modes_block(S, a, b, ci, PRc, M):
    """incréments de S_d sur blocs de M indices ; corrélations T,B,O."""
    nb = (b - a) // M; idx = a + M * np.arange(nb + 1)
    dS = [PRc[c][idx[1:]] - PRc[c][idx[:-1]] for c in range(3)]
    T = dS[0] + dS[1] + dS[2]; B = 2 * dS[0] - dS[1] - dS[2]; O = dS[1] - dS[2]
    en = T ** 2 / 3 + B ** 2 / 6 + O ** 2 / 2
    return {"nb": int(nb), "corr_TB": float(np.corrcoef(T, B)[0, 1]), "corr_TO": float(np.corrcoef(T, O)[0, 1]),
            "corr_BO": float(np.corrcoef(B, O)[0, 1]), "share_T": float(np.sum(T ** 2 / 3) / en.sum()),
            "share_B": float(np.sum(B ** 2 / 6) / en.sum()), "share_O": float(np.sum(O ** 2 / 2) / en.sum()),
            "std_T": float(T.std()), "std_B": float(B.std()), "std_O": float(O.std()),
            "identity_maxerr": float(np.max(np.abs(en - (dS[0] ** 2 + dS[1] ** 2 + dS[2] ** 2))) / max(1e-300, en.mean()))}

def analyze(S, label, full, rng):
    """cœur commun (réel et synthétiques)."""
    PRE = prefixes(S); PR = PRE["r"]
    ci = cls_index(S.cls)
    PRc = []
    for c in range(3):
        a = np.zeros(S.n + 1); np.cumsum(np.where(ci == c, S.r, 0.0), out=a[1:]); PRc.append(a)
    out = {"label": label, "n_primes": int(len(S.p)), "pmax": int(S.p[-1]), "decades": {}}
    Ed = {}
    for k, (a, b) in S.decade_slices(3).items():
        a = max(a, 1)
        x = S.r[a:b]; lp = S.logp[a:b]; rm2 = float(np.mean(x ** 2)); var_r = float(x.var())
        dec = {"index": [a, b], "n": int(b - a), "r": rstats(x, lp), "E": estats(S, PR, a, b), "blocks": {}, "modes": {}}
        for m in MBLK:
            bs = block_stats(PRE, a, b, m, rm2, var_r)
            if bs: dec["blocks"][str(m)] = bs
        # corrélation (somme normalisée)
        xc = x[:CAP_K]; v, C = autoc(xc, HC)
        dec["C0"] = v; dec["C_sum_1_200_over_C0"] = float(np.sum(C) / v); dec["C_h1_10"] = [c / v for c in C[:10]]
        for M in (1000, 100000):
            if (b - a) // M >= 20:
                dec["modes"][str(M)] = modes_block(S, a, b, ci, PRc, M)
        if full:
            xc2 = x[:CAP_C]; v2, C2 = autoc(xc2, HC); dec["C0_cap"] = v2; dec["C_norm_h1_200"] = [c / v2 for c in C2]
            xk = x[:CAP_K]; cl = ci[a:b][:CAP_K]
            ok_pairs = None
            for mode in ("raw", "dec", "cls"):
                K = kab(xk, cl, HK, mode)
                dec[f"K_{mode}_h1_10"] = {f"{2*a_}{2*b_}": [float(v_) for v_ in K[a_, b_, :10]] for a_ in range(3) for b_ in range(3)}
                dec[f"K_{mode}_sum_h1_50"] = {f"{2*a_}{2*b_}": float(K[a_, b_].sum()) for a_ in range(3) for b_ in range(3)}
                if mode == "dec":
                    _, Cd = autoc(xk, HK)
                    diff = max(abs(K[:, :, h].sum() - Cd[h]) for h in range(HK))
                    ok_pairs = diff / max(1e-300, v)
                    dec["K_dec_sum_vs_C_maxrelerr"] = float(ok_pairs)
            # F1 : fréquences d'occurrence
            cl_all = ci[a:b]
            f1 = {"classes": [float(np.mean(cl_all == c)) for c in range(3)]}
            for L in (2, 3, 4):
                w = np.zeros(len(cl_all) - L + 1, np.int64)
                for k_ in range(L): w += np.minimum(cl_all[k_:len(cl_all) - L + 1 + k_], 2).astype(np.int64) * 3 ** (L - 1 - k_)
                cnt = np.bincount(w, minlength=3 ** L) / len(w); f1[f"words{L}"] = [float(v_) for v_ in cnt]
            g = S.g[a:b]; hist = np.bincount(np.minimum(g, 60))[:61] / len(g); f1["gap_hist_0_60"] = [float(v_) for v_ in hist]
            f1["gap_mean"] = float(g.mean()); f1["gap_over_logp_mean"] = float(np.mean(g / lp))
            dec["F1"] = f1
            # amplitude : transport (sous-échantillon normalisé log p)
            sub = (x / lp)[:: max(1, len(x) // 400000)]; Ed[k] = np.sort(sub)
            dec["r_over_logp_quantiles"] = [float(v_) for v_ in np.quantile(sub, [0.001, 0.01, 0.1, 0.5, 0.9, 0.99, 0.999])]
        out["decades"][str(k)] = dec
    # exposant de croissance de rms(E)
    ks = [k for k in out["decades"]]
    if len(ks) >= 2:
        xs = np.log([out["decades"][k]["E"]["mean_x"] for k in ks]); ys = np.log([out["decades"][k]["E"]["rms_E"] for k in ks])
        out["rmsE_growth_exponent"] = float(np.polyfit(xs, ys, 1)[0])
    if full:
        kk = sorted(Ed)
        ksd = {}
        for k1, k2 in zip(kk[:-1], kk[1:]):
            allv = np.concatenate([Ed[k1], Ed[k2]]); c1 = np.searchsorted(Ed[k1], allv, 'right') / len(Ed[k1]); c2 = np.searchsorted(Ed[k2], allv, 'right') / len(Ed[k2])
            ksd[f"{k1}->{k2}"] = float(np.max(np.abs(c1 - c2)))
        out["KS_r_over_logp_consecutive_decades"] = ksd
        # identités globales
        res = {}
        for mm in [10**3, 10**4, 10**5, 10**6, S.n - 1]:
            if mm >= S.n: continue
            lhs = float(PR[mm])
            rhs = float(S.p[mm]) - 2.0 - (math.fsum(S.logp[:mm]) if mm <= 10**6 else float(np.sum(S.logp[:mm])))
            res[str(mm)] = abs(lhs - rhs) / float(S.p[mm])
        out["identity_R_relerr"] = res
        # modes, valeurs cumulées
        cum = {}
        for mm in [10**3, 10**4, 10**5, 10**6, 10**7, S.n - 1]:
            if mm >= S.n: continue
            s = [float(PRc[c][mm]) for c in range(3)]
            T = sum(s); B = 2 * s[0] - s[1] - s[2]; O = s[1] - s[2]
            lhs = s[0] ** 2 + s[1] ** 2 + s[2] ** 2; rhs = T ** 2 / 3 + B ** 2 / 6 + O ** 2 / 2
            cum[str(mm)] = {"S0": s[0], "S2": s[1], "S4": s[2], "T": T, "B": B, "O": O, "relerr": abs(lhs - rhs) / max(lhs, 1e-300),
                            "share_T": T ** 2 / 3 / rhs, "share_B": B ** 2 / 6 / rhs, "share_O": O ** 2 / 2 / rhs}
        out["modes_cumulative"] = cum
        # E vs p-theta
        thc = np.cumsum(S.logp)
        ii = np.linspace(10, S.n - 1, 2000).astype(np.int64)
        Ed_ = E_of(S, PR, ii) - (S.p[ii] - thc[ii])
        out["E_identity_maxabs"] = float(np.abs(Ed_).max()); out["E_identity_max_over_sqrtp"] = float(np.max(np.abs(Ed_) / np.sqrt(S.p[ii])))
        del thc
    return out

# ===================== PARTIE F2 / F3 : spectre de E(x)=x-theta(x) en u=log x =====================
def spectrum(S, du=0.002, u_lo=math.log(1e3)):
    thc = np.cumsum(S.logp)
    umax = math.log(float(S.p[-1]) * 0.999999)
    u = np.arange(u_lo, umax, du); x = np.exp(u)
    idx = np.searchsorted(S.p, x, 'right') - 1
    E = x - thc[idx]
    z = E / np.sqrt(x)
    return u, z, du

def peaks_of(u, z, du, lo, hi, nfind=8, minsep=1.0, pad=1 << 17):
    sel = (u >= lo) & (u <= hi); uu, zz = u[sel], z[sel] - z[sel].mean()
    w = np.hanning(len(zz)); F = np.fft.rfft(zz * w, pad); P = np.abs(F) ** 2
    om = 2 * np.pi * np.fft.rfftfreq(pad, du)
    m = (om > 2.0) & (om < 120)
    Pm, om_m = P[m], om[m]
    loc = np.flatnonzero((Pm[1:-1] > Pm[:-2]) & (Pm[1:-1] >= Pm[2:])) + 1
    order = loc[np.argsort(-Pm[loc])]
    picked = []
    for i in order:
        if all(abs(om_m[i] - om_m[j]) > minsep for j in picked): picked.append(i)
        if len(picked) == nfind: break
    tot = Pm.sum()
    return [{"omega": float(om_m[i]), "power_share": float(Pm[i] / tot)} for i in picked], float(zz.std())

def phases(u, z, du, oms, width=math.log(10)):
    res = []
    u0 = u[0]
    k = 0
    while u0 + (k + 1) * width <= u[-1] + 1e-9:
        lo = u0 + k * width; sel = (u >= lo) & (u < lo + width)
        uu, zz = u[sel], z[sel]
        cols = [np.ones(len(uu))]
        for w_ in oms: cols += [np.cos(w_ * uu), np.sin(w_ * uu)]
        Xd = np.stack(cols, 1); coef, *_ = np.linalg.lstsq(Xd, zz, rcond=None)
        row = {"u_range": [float(lo), float(lo + width)], "x_range_log10": [float(lo / math.log(10)), float((lo + width) / math.log(10))], "peaks": []}
        for j, w_ in enumerate(oms):
            a_, b_ = coef[1 + 2 * j], coef[2 + 2 * j]
            row["peaks"].append({"omega": float(w_), "amp": float(np.hypot(a_, b_)), "phase": float(np.arctan2(b_, a_))})  # a cos + b sin = A cos(wu - phi)
        res.append(row); k += 1
    return res

def circ_std(ph):
    R = np.abs(np.mean(np.exp(1j * np.array(ph)))); return float(np.sqrt(-2 * np.log(max(R, 1e-12))))

# ===================== PROGRAMME =====================
rng = np.random.default_rng(3270)
P = get_primes(NMAX); S = Seq(P)
results = {"meta": {"NMAX": NMAX, "NCTRL": NCTRL, "n_primes": int(S.n + 1), "caps": {"C_cap": CAP_C, "K_cap": CAP_K, "HC": HC, "HK": HK},
                    "precision": "valeurs brutes dans le JSON ; README arrondi à 3-4 chiffres significatifs ; identités PASS si erreur relative < 1e-9 (sauf mention)",
                    "centrage": "r centré par la moyenne de la décade (mode dec) ou de la classe (mode cls) ; K raw = non centré"}}
real = analyze(S, "premiers réels", True, rng)
results["real"] = real
print(f"[R2] réel analysé {time.time()-t0:.0f}s", flush=True)

# --- vérifications d'identités ---
idr = real["identity_R_relerr"]; chk("identité R_{0,m}=p_m-2-sum log p_n", max(idr.values()) < 1e-12, {k: float(f"{v:.2e}") for k, v in idr.items()})
chk("E_m = p_m - theta(p_m) (R+2-log p_m)", real["E_identity_max_over_sqrtp"] < 1e-6, f"max|diff|/sqrt(p)={real['E_identity_max_over_sqrtp']:.2e}")
cum = real["modes_cumulative"]; chk("énergie des modes S0²+S2²+S4²=T²/3+B²/6+O²/2 (cumulé)", max(v["relerr"] for v in cum.values()) < 1e-9, {k: float(f"{v['relerr']:.1e}") for k, v in cum.items()})
mb = [v["identity_maxerr"] for d in real["decades"].values() for v in d["modes"].values()]; chk("énergie des modes (incréments par bloc)", max(mb) < 1e-9, f"max={max(mb):.1e}")
e1 = [b["err_pos_neg_identity"] for d in real["decades"].values() for b in d["blocks"].values()]; chk("identité termes croisés (S²-Σr² = pos+neg)", max(e1) < 1e-6, f"max err rel={max(e1):.1e}")
e2 = [b["err_consecutive_identity"] for d in real["decades"].values() for b in d["blocks"].values()]; chk("identité fenêtres consécutives R_ac²=R_ab²+R_bc²+2R_abR_bc", max(e2) < 1e-6, f"max err rel={max(e2):.1e}")
e3 = [d["K_dec_sum_vs_C_maxrelerr"] for d in real["decades"].values()]; chk("cohérence Σ_ab K_ab(h)=C(h)", max(e3) < 1e-9, f"max={max(e3):.1e}")
chk("somme des fréquences de classes=1", all(abs(sum(d["F1"]["classes"]) - 1) < 1e-9 for d in real["decades"].values()), "ok")

# --- F2/F3 ---
u, z, du = spectrum(S)
sp = {"du": du, "u_range": [float(u[0]), float(u[-1])], "N_points": int(len(u))}
pk_all, sdz = peaks_of(u, z, du, u[0], u[-1])
sp["full_range"] = {"peaks": pk_all, "std_z": sdz, "resolution_2pi_over_width": float(2 * np.pi / (u[-1] - u[0]))}
sub = {}
for lo10, hi10 in [(3, 6), (4, 7), (5, 8), (6, 9)]:
    if hi10 > math.log10(float(S.p[-1])) + 1e-9: continue
    pk, sd_ = peaks_of(u, z, du, lo10 * math.log(10), hi10 * math.log(10)); sub[f"1e{lo10}-1e{hi10}"] = {"peaks": pk, "std_z": sd_}
sp["subranges"] = sub
sel_pk = []
for p_ in pk_all:
    if all(abs(p_["omega"] - q) > 2.0 for q in sel_pk): sel_pk.append(p_["omega"])
sel_pk = sel_pk[:6]
ph = phases(u, z, du, sel_pk)
sp["phase_peaks_omegas"] = sel_pk; sp["phases_per_decade"] = ph
sp["phase_circ_std_per_peak"] = [circ_std([r_["peaks"][j]["phase"] for r_ in ph[1:]]) for j in range(len(sel_pk))]  # décade 1e3-1e4 exclue
sp["amp_cv_per_peak"] = [float(np.std([r_["peaks"][j]["amp"] for r_ in ph[1:]]) / np.mean([r_["peaks"][j]["amp"] for r_ in ph[1:]])) for j in range(len(sel_pk))]
results["F2_F3"] = sp
print(f"[R2] spectre {time.time()-t0:.0f}s ; pics {[round(q['omega'],2) for q in pk_all]}", flush=True)
del u, z

# --- contrôles (≤ NCTRL) ---
Pc = P[P <= NCTRL]; Sc = Seq(Pc)
ctrl = {}
t1 = time.time()
ctrl["reel_<=NCTRL"] = analyze(Sc, "premiers réels ≤ NCTRL", False, rng)
ctrl["a_permutation_residus_classe_x_decade"] = analyze(ctrl_a(Sc, rng), "(a) résidus permutés par classe et décade, positions non recalculées", False, rng)
ctrl["b_glob_permutation_gaps_par_classe"] = analyze(ctrl_b(Sc, rng, None), "(b) gaps permutés par classe (global), positions recalculées", False, rng)
ctrl["b_loc_permutation_gaps_par_classe_tranches_1e6"] = analyze(ctrl_b(Sc, rng, 10**6), "(b') gaps permutés par classe dans des tranches de 1e6 indices (variante locale ajoutée), positions recalculées", False, rng)
for blk in (10, 1000, 100000):
    ctrl[f"c_blocs_{blk}"] = analyze(ctrl_c(Sc, rng, blk), f"(c) blocs de {blk} gaps permutés (tranches ~2e6 gaps), positions recalculées", False, rng)
ctrl["d_cramer_litteral_1_sur_log"] = analyze(ctrl_cramer(NCTRL, rng, False, odd_factor=1.0), "(d0) Cramér littéral: impairs, prob 1/log n (densité moitié, dégénéré)", False, rng)
ctrl["d_cramer"] = analyze(ctrl_cramer(NCTRL, rng, False, odd_factor=2.0), "(d) Cramér: impairs, prob 2/log n (densité 1/log n)", False, rng)
ctrl["d_cramer_mod6"] = analyze(ctrl_cramer(NCTRL, rng, True), "(d') Cramér contraint mod 6", False, rng)
results["controls"] = ctrl
print(f"[R2] contrôles {time.time()-t1:.0f}s ; total {time.time()-t0:.0f}s", flush=True)

# --- vérifications d'identités sur les synthétiques + cohérence interne ---
for nm, c in ctrl.items():
    e1 = [b["err_pos_neg_identity"] for d in c["decades"].values() for b in d["blocks"].values()]
    e2 = [b["err_consecutive_identity"] for d in c["decades"].values() for b in d["blocks"].values()]
    em = [v["identity_maxerr"] for d in c["decades"].values() for v in d["modes"].values()]
    chk(f"identités croisés/consécutifs/modes sur {nm}", max(e1 + e2 + em) < 1e-6, f"max={max(e1+e2+em):.1e}")
# cohérence interne : le réel ≤NCTRL du contrôle égale le réel de la route principale (mêmes décades pleines)
for k in ("5", "6"):
    if k in ctrl["reel_<=NCTRL"]["decades"] and k in real["decades"]:
        a_ = ctrl["reel_<=NCTRL"]["decades"][k]["blocks"]["1000"]["VR_centered"]; b_ = real["decades"][k]["blocks"]["1000"]["VR_centered"]
        chk(f"cohérence réel≤NCTRL vs réel (décade 1e{k}, VR m=1000)", abs(a_ - b_) < 1e-9, f"{a_:.6f} vs {b_:.6f}")
results["checks"] = checks
results["n_pass"] = sum(c["pass"] for c in checks); results["n_fail"] = sum(not c["pass"] for c in checks)
json.dump(results, open(os.path.join(HERE, "results_route2.json"), "w"))
print("route 2 terminée", time.time() - t0, "PASS", results["n_pass"], "FAIL", results["n_fail"])
