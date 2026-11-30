#!/usr/bin/env python3
"""E350 — AXES B et C (PRODUCTEUR, premiers seuls) : grammaire première, fenêtres, loi de stabilité, croisement.

Entrées : premiers (crible), canal lissé exact, fréquences (T̂, β̂) EXTRAITES DES SEULS PREMIERS par l'axe A
(data/e350_axisA_results.json, horizon 20000). Aucun zéro publié n'est lu ici.

Grammaire (définitions exactes, premiers > 3) :
  état s_k = p_k mod 6 ∈ {5 (A), 1 (B)} ; écart g_k = p_{k+1} − p_k = 6a + c, magnitude a, classe c ∈ {0, 2, 4} ;
  transition τ_{s_k s_{k+1}} ∈ {τ55, τ51, τ15, τ11} ; classe ⟺ transition (c = 0 ⟺ τ55/τ11, c = 2 ⟺ τ51, c = 4 ⟺ τ15) ;
  pattern = mot de classes de longueur 2 ou 3 ; méta-pattern = retour du même mot ;
  fenêtre W = [p_{n0}, p_{n0+m}] de m écarts ; retour d'état ⟺ Σ g ≡ 0 (mod 6) ⟺ #τ15 = #τ51 (verrou de canal, identité).
Canaux : commun Λ(n) (zêta) ; différentiel Λ(n)χ₃(n) (E048/E052/E056) ; lissé R ; contributions locales D(W) = ΔR(W).
Section CONTREFACTUELLE (B5), séparée et étiquetée : canal R − c₁(T̂₁, 1/2) + c₁(T̂₁, 1/2 ± δ) et paire miroir ; jamais
réinjectée dans la chaîne de découverte.
"""
import os, sys, math, json, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import e350_common as C

HERE = os.path.dirname(os.path.abspath(__file__))
T0 = time.time()
NG = int(os.environ.get("E350_NG", "20000"))
rng = np.random.default_rng(350)
LOG = []


def say(s):
    LOG.append(s); print(s, flush=True)


A = json.load(open(os.path.join(HERE, "data", "e350_axisA_results.json")))
hor = [h for h in A["horizons"] if h["ngaps"] == NG][0]
MODES = [(m["T"], m["beta_used"]) for m in hor["modes"][:5]]
T1, B1 = MODES[0]
say(f"fréquences extraites des seuls premiers (axe A, {NG} écarts) : " + ", ".join(f"({T:.4f}, {b:.4f})" for T, b in MODES))

CH = C.Channels(NG)
P, u, dug, R, g = CH.samples("zeta", NG)
primes = CH.primes[: NG + 1].astype(np.int64)          # p_1 … p_{NG+1} ; échantillon k ↔ p_{k+2} (P[k] = primes[k+1])
# ---------------------------------------------------------------- grammaire
start = int(np.searchsorted(primes, 53))              # premiers ≥ 53 (u ≥ log 50, même borne basse que l'axe A)
pp = primes[start:]
gaps = np.diff(pp); cls = gaps % 6; mag = gaps // 6; state = pp % 6
tau = np.where((state[:-1] == 5) & (state[1:] == 5), 0, np.where((state[:-1] == 5) & (state[1:] == 1), 1,
      np.where((state[:-1] == 1) & (state[1:] == 5), 2, 3)))        # 0:τ55 1:τ51 2:τ15 3:τ11
TAU = ["t55", "t51", "t15", "t11"]
assert np.all((cls == 2) == (tau == 1)) and np.all((cls == 4) == (tau == 2)) and np.all((cls == 0) == ((tau == 0) | (tau == 3)))
say(f"classe ⟺ transition vérifiée sur {len(gaps)} écarts ; fractions τ55 τ51 τ15 τ11 = " + ", ".join(f"{np.mean(tau == i):.3f}" for i in range(4)))
# indices u des extrémités des écarts (p_{k} avec k ≥ start) dans le tableau d'échantillons : P[j] = primes[j+1] ⟹ primes[i] = P[i-1]
uu = np.log(pp.astype(np.float64)); gg = g[start - 1:]; Rr = R[start - 1:]
assert np.allclose(uu, u[start - 1:])
# signal dense (quadrature honnête, cf. axe A : la quadrature aux seuls événements premiers aliase) sur l'horizon
LO = math.log(50.0)
UD, GD = C.dense(CH, "zeta", LO, float(uu[-1]), 1e-3)

# ---------------------------------------------------------------- outils
def proj(T, i0, i1, taper="hann", sig=None):
    sig = GD if sig is None else sig
    return C.projection(sig, UD, T, uu[i0], uu[i1], taper)


def beta_pair(T, i0, i1, sig=None):
    """β̂ par translation (fenêtre de Hann, grille dense) : fenêtre [i0, i1] et la fenêtre suivante de même longueur en u."""
    sig = GD if sig is None else sig
    L = uu[i1] - uu[i0]; U = uu[i0]
    if U < LO or U + 2 * L > UD[-1] or L < 0.05: return float("nan")
    b, _, _ = C.beta_from_translation(sig, UD, T, U, L, L, "hann")
    return b


def window_props(i0, i1):
    t = tau[i0:i1]; c = cls[i0:i1]
    return dict(m=int(i1 - i0), n15=int((t == 2).sum()), n51=int((t == 1).sum()), n11=int((t == 3).sum()), n55=int((t == 0).sum()),
                ret=bool(state[i0] == state[i1]), sum_gap_mod6=int(gaps[i0:i1].sum() % 6), mean_mag=float(mag[i0:i1].mean()),
                Lu=float(uu[i1] - uu[i0]), D=float(Rr[i1] - Rr[i0]))


OUT = {"modes": MODES, "properties": [], "families": {}, "B4": {}, "B5": {}, "B6": {}, "C": {}}

# ---------------------------------------------------------------- B2 : propriétés de la grammaire, statut et effet spectral
# verrou de canal |#τ15 − #τ51| ≤ 1 sur toute fenêtre (identité compilée) ; retour ⟺ Σ g ≡ 0 mod 6
viol = 0; ret_eq = 0; nW = 0
for m in [12, 24, 36, 64, 128]:
    for i0 in range(0, len(tau) - m, m):
        w = window_props(i0, i0 + m); nW += 1
        viol += abs(w["n15"] - w["n51"]) > 1
        ret_eq += (w["ret"] == (w["sum_gap_mod6"] == 0)) and (w["ret"] == (w["n15"] == w["n51"]))
say(f"verrou |#τ15 − #τ51| ≤ 1 : {nW - viol}/{nW} fenêtres ; retour ⟺ Σg ≡ 0 (6) ⟺ #τ15 = #τ51 : {ret_eq}/{nW}")
# effet spectral de chaque étiquette : projection à T̂₁ des mesures Σ_{événements de type τ} log p · δ_p contre la mesure complète
def proj_measure(mask, T):
    idx = np.nonzero(mask)[0]
    return complex(np.sum(np.log(pp[1:][idx]) * pp[1:][idx] ** -0.5 * np.exp(-1j * T * uu[1:][idx])))
full = proj_measure(np.ones(len(tau), bool), T1)
lab = {TAU[i]: proj_measure(tau == i, T1) for i in range(4)}
say("projection à T̂₁ de la mesure Λ(p)p^{-1/2}δ_p restreinte à chaque transition (part du total complexe) : "
    + ", ".join(f"{k}: {abs(v) / abs(full):.3f} (phase {np.angle(v / full):+.2f})" for k, v in lab.items()))
# canal différentiel χ₃ : projection de Λ(n)χ₃(n) n^{-1/2} à T̂₁ et à T̂₂ contre le canal commun ; balayage des pics du différentiel
chi = np.where(pp % 3 == 1, 1, np.where(pp % 3 == 2, -1, 0))
def scan_measure(weights, Tg):
    return np.array([abs(np.sum(weights * np.exp(-1j * T * uu))) for T in Tg])
Tg = np.arange(5, 40, 0.01)
wc = np.log(pp) * pp ** -0.5; wd = wc * chi
sc = scan_measure(wc - 0, Tg); sd = scan_measure(wd, Tg)
# retrait du fond (dérive lente) : différence avec une moyenne glissante large
def peaks(s, Tg, k=6):
    sm = s - np.convolve(s, np.ones(400) / 400, mode="same")
    idx = [i for i in range(2, len(s) - 2) if sm[i] > sm[i - 1] and sm[i] > sm[i + 1] and sm[i] > sm[i - 2] and sm[i] > sm[i + 2]]
    idx = sorted(idx, key=lambda i: -sm[i])[:k]
    return sorted((float(Tg[i]), float(sm[i])) for i in idx)
OUT["properties"].append(dict(common_channel_peaks=peaks(sc, Tg), differential_channel_peaks=peaks(sd, Tg),
                              common_at_T1=float(abs(np.sum(wc * np.exp(-1j * T1 * uu)))), diff_at_T1=float(abs(np.sum(wd * np.exp(-1j * T1 * uu)))),
                              label_projection_shares={k: [abs(v) / abs(full), float(np.angle(v / full))] for k, v in lab.items()},
                              lock_windows=[nW - viol, nW], return_equiv=[ret_eq, nW], tau_fractions=[float(np.mean(tau == i)) for i in range(4)]))
say(f"pics du canal commun Λ(p)p^-1/2 : {OUT['properties'][0]['common_channel_peaks']}")
say(f"pics du canal différentiel Λ(p)χ₃(p)p^-1/2 : {OUT['properties'][0]['differential_channel_peaks']}")

# ---------------------------------------------------------------- B3 : familles de fenêtres et identification de β
def family_eval(name, wins, T=T1):
    bs = []; props = []
    for i0, i1 in wins:
        b = beta_pair(T, i0, i1)
        if not math.isnan(b): bs.append(b); props.append(window_props(i0, i1))
    bs = np.array(bs)
    if len(bs) == 0: return None
    r = dict(name=name, n=int(len(bs)), median=float(np.median(bs)), margin_median=float(np.median(np.abs(bs - 0.5))),
             iqr=float(np.quantile(bs, 0.75) - np.quantile(bs, 0.25)), Lu_median=float(np.median([p["Lu"] for p in props])),
             m_median=float(np.median([p["m"] for p in props])), ret_fraction=float(np.mean([p["ret"] for p in props])))
    OUT["families"][name] = r
    say(f"  {name:46s} n={r['n']:4d} m~{r['m_median']:6.0f} Lu~{r['Lu_median']:.3f} β̂ méd {r['median']:.4f} marge méd {r['margin_median']:.4f} IQR {r['iqr']:.4f}")
    return r


N = len(tau)
def idx_at(u0):
    return int(np.searchsorted(uu, u0))
def consecutive(L, step=None):
    """fenêtres consécutives (ou glissantes au pas `step`) de longueur ≈ L en u, bornes = premiers."""
    wins = []; U = uu[0]
    while True:
        i0 = idx_at(U); j = idx_at(U + L)
        if j >= N or i0 >= N: break
        wins.append((i0, j)); U = uu[j] if step is None else U + step
    return wins
say("=== B3 : fenêtres arithmétiques à nombre d'écarts fixé, depuis u = log 50 (une fenêtre par m ; Lu dépend de m ET de la position)")
for m in [12, 24, 36, 64, 128, 256, 512, 1024, 2048, 5000, 10000]:
    if m < N - 1:
        family_eval(f"arith m={m} depuis 50", [(0, m)])
say("=== B3 : fenêtres de m écarts à trois positions (p ≈ 10², 10³, 10⁴) : la longueur en u s'effondre avec la position")
for m in [128, 1024, 5000]:
    for x0 in [100, 1000, 10000]:
        i0 = idx_at(math.log(x0))
        if i0 + m < N: family_eval(f"arith m={m} depuis {x0}", [(i0, i0 + m)])
say("=== B3 : à longueur en u APPARIÉE, fenêtres grammaticalement complètes (retour d'état aux deux bornes) contre non-retour")
for L in [0.222, 0.445, 0.912, 1.778, 2.0]:
    ret_w = []; non_w = []
    for i0, j in consecutive(L, step=L / 4):
        # fin ajustée au premier retour d'état ≥ j, et au premier non-retour ≥ j (même début, longueur ≈ L)
        jr = j
        while jr < N and state[jr] != state[i0]: jr += 1
        jn = j
        while jn < N and state[jn] == state[i0]: jn += 1
        if jr < N: ret_w.append((i0, jr))
        if jn < N: non_w.append((i0, jn))
    family_eval(f"retour d'état, L≈{L}", ret_w); family_eval(f"non-retour, L≈{L}", non_w)
say("=== B3 : cycles de pattern (mot de 2 classes répété en fin), L ≈ 0,445 et 1,778")
for L in [0.445, 1.778]:
    pat_w = []
    for i0, j in consecutive(L, step=L / 4):
        while j < N - 1 and not (cls[j] == cls[i0] and cls[j + 1] == cls[i0 + 1]): j += 1
        if j < N - 1: pat_w.append((i0, j))
    family_eval(f"cycle de pattern (mot 2), L≈{L}", pat_w)
say("=== B3 : fenêtres spectrales (longueur en u fixée par les modes), consécutives")
SPEC = [("un demi-tour", math.pi / T1), ("un tour", 2 * math.pi / T1), ("4 demi-tours", 4 * math.pi / T1), ("8 demi-tours", 8 * math.pi / T1),
        ("16 demi-tours", 16 * math.pi / T1), ("battement 1–2", 2 * math.pi / abs(MODES[1][0] - T1)), ("battement 1–3", 2 * math.pi / abs(MODES[2][0] - T1)),
        ("2 battements 1–2", 4 * math.pi / abs(MODES[1][0] - T1)), ("4 battements 1–2", 8 * math.pi / abs(MODES[1][0] - T1))]
for name, L in SPEC:
    family_eval(f"spectrale {name} (L={L:.3f})", consecutive(L))
say("=== B3 : fenêtres spectrales GLISSANTES (pas L/4) : mêmes longueurs, plus d'échantillons")
for name, L in SPEC:
    family_eval(f"spectrale glissante {name} (L={L:.3f})", consecutive(L, step=L / 4))
say("=== B3 : fenêtres hybrides")
phi1 = np.angle((B1 + 1j * T1) * (B1 + 1 + 1j * T1)) + math.pi
kmin = math.ceil((uu[0] * T1 - phi1) / math.pi); kmax = math.floor((uu[-1] * T1 - phi1) / math.pi)
contact_u = (phi1 + np.arange(kmin, kmax + 1) * math.pi) / T1
ci = np.array([idx_at(c) for c in contact_u]); ci = ci[(ci > 0) & (ci < N)]
family_eval("de contact à contact (un demi-tour, bornes = premiers aux contacts)", [(ci[i], ci[i + 1]) for i in range(len(ci) - 1)])
family_eval("de contact à contact, 8 contacts", [(ci[i], ci[i + 8]) for i in range(0, len(ci) - 8, 2)])
family_eval("de contact à contact, 8 contacts ET retour d'état", [(ci[i], ci[i + 8]) for i in range(0, len(ci) - 8, 2) if state[ci[i]] == state[ci[i + 8]]])
family_eval("de contact à contact, 8 contacts, non-retour", [(ci[i], ci[i + 8]) for i in range(0, len(ci) - 8, 2) if state[ci[i]] != state[ci[i + 8]]])
# équilibre ∫ g du ≈ 0 (grille dense), longueur ≥ 0,445, fin au premier zéro de l'intégrale cumulée après L
cum = np.concatenate([[0], np.cumsum(GD[:-1] * np.diff(UD))])
bal = []
for i0, j in consecutive(0.445, step=0.445 / 4):
    k0 = int(np.searchsorted(UD, uu[i0])); k = int(np.searchsorted(UD, uu[j])); c0 = cum[k0]
    seg = cum[k:k + 2000] - c0
    if len(seg) < 2: break
    kk = k + int(np.argmin(np.abs(seg))); jj = idx_at(UD[min(kk, len(UD) - 1)])
    if jj < N and jj > i0: bal.append((i0, jj))
family_eval("équilibre ∫g du ≈ 0 (L ≥ 0,445)", bal)
Lb = 2 * math.pi / abs(MODES[1][0] - T1); Lc = 2 * math.pi / abs(MODES[2][0] - T1)
best = min(((abs(a * Lb - b * Lc), a * Lb) for a in range(1, 6) for b in range(1, 6)))[1]
family_eval(f"commun des battements 1–2 et 1–3 (L={best:.3f})", consecutive(best))
family_eval(f"commun des battements, glissante (L={best:.3f})", consecutive(best, step=best / 4))
say("=== B3 : risque de sélection a posteriori — permutation de l'étiquette retour/non-retour à longueur appariée (L ≈ 0,912, glissantes)")
def margins(wins):
    v = [beta_pair(T1, i0, i1) for i0, i1 in wins]; return np.array([abs(b - 0.5) for b in v if not math.isnan(b)])
PERM = {}
for L in [0.445, 0.912, 1.778]:
    ws = consecutive(L, step=L / 8)
    ret_m = margins([w for w in ws if state[w[0]] == state[w[1]]]); non_m = margins([w for w in ws if state[w[0]] != state[w[1]]])
    obs = float(np.median(ret_m) - np.median(non_m)); allm = np.concatenate([ret_m, non_m]); perm = []
    for _ in range(2000):
        rng.shuffle(allm); perm.append(np.median(allm[:len(ret_m)]) - np.median(allm[len(ret_m):]))
    pval = float(np.mean(np.abs(perm) >= abs(obs)))
    PERM[str(L)] = dict(obs_diff=obs, p=pval, n_ret=int(len(ret_m)), n_non=int(len(non_m)), margin_ret=float(np.median(ret_m)), margin_non=float(np.median(non_m)))
    say(f"  L≈{L}: retour n={len(ret_m)} marge méd {np.median(ret_m):.4f} ; non-retour n={len(non_m)} marge méd {np.median(non_m):.4f} ; Δ {obs:+.4f}, p = {pval:.3f}")
OUT["families"]["permutation_return_vs_non"] = PERM
rand_w = consecutive(1.0, step=0.1)   # fenêtres de longueur 1 (utilisées en B5)

# ---------------------------------------------------------------- B4 : loi exacte de compensation sur les fenêtres
say("=== B4 : D(W) = ΔR(W) contre Σ modes extraits et contre la grammaire")
m = 64; wins = [(i0, i0 + m) for i0 in range(0, N - m, m)]
rows = []
for i0, i1 in wins:
    w = window_props(i0, i1)
    dm = [C.mode_smoothed(T, b, uu[i1]) - C.mode_smoothed(T, b, uu[i0]) for T, b in MODES]
    w.update(d_modes=dm, d_sum=float(sum(dm)), complement=float(w["D"] - sum(dm)))
    rows.append(w)
D = np.array([r["D"] for r in rows]); S = np.array([r["d_sum"] for r in rows]); Cm = np.array([r["complement"] for r in rows])
X = np.array([[r["n15"], r["n51"], r["n11"], r["n55"], r["mean_mag"]] for r in rows], float)
def r2(y, X):
    Xa = np.column_stack([X, np.ones(len(y))]); coef, *_ = np.linalg.lstsq(Xa, y, rcond=None)
    return float(1 - np.sum((y - Xa @ coef) ** 2) / np.sum((y - y.mean()) ** 2))
OUT["B4"] = dict(m=m, n=len(rows), var_D=float(D.var()), var_sum5=float(S.var()), var_complement=float(Cm.var()),
                 r2_D_on_grammar=r2(D, X), r2_D_on_modes=r2(D, np.array([r["d_modes"] for r in rows])),
                 r2_complement_on_grammar=r2(Cm, X), r2_D_on_modes_and_grammar=r2(D, np.column_stack([np.array([r["d_modes"] for r in rows]), X])),
                 signed_sum_return=float(np.sum([r["D"] for r in rows if r["ret"]])), signed_sum_nonreturn=float(np.sum([r["D"] for r in rows if not r["ret"]])),
                 n_return=int(sum(r["ret"] for r in rows)))
say(f"  m=64, {len(rows)} fenêtres : var D {D.var():.3e}, var Σ5 modes {S.var():.3e}, var complément {Cm.var():.3e} ; "
    f"R² D~grammaire {OUT['B4']['r2_D_on_grammar']:.3f}, D~5 modes {OUT['B4']['r2_D_on_modes']:.3f}, complément~grammaire {OUT['B4']['r2_complement_on_grammar']:.3f}")
# identité de télescopage : Σ_W D(W) = R(fin) − R(début) ; invariance par changement de fenêtre
say(f"  télescopage Σ D(W) − (R(fin) − R(début)) = {abs(D.sum() - (Rr[wins[-1][1]] - Rr[wins[0][0]])):.2e} (identité)")

# ---------------------------------------------------------------- B5 : stabilité sous perturbation radiale (CANAL CONTREFACTUEL SÉPARÉ)
say("=== B5 (contrefactuel, séparé) : canal R − c₁(T̂₁,1/2) + c₁(T̂₁,1/2+δ) et paire miroir")
B5 = {}
for delta in [0.02, 0.05, 0.1]:
    base = C.mode_normalized(T1, 0.5, UD)
    cf = GD - base + C.mode_normalized(T1, 0.5 + delta, UD)
    mp_ = GD - base + C.mode_normalized(T1, 0.5 + delta, UD) + C.mode_normalized(T1, 0.5 - delta, UD)
    def beta_env_sig(sig, lo, hi):
        return C.beta_from_envelope_fit(sig, UD, T1, lo, hi, "hann")
    def beta_trans_sig(sig, i0, i1):
        return beta_pair(T1, i0, i1, sig)
    res = dict(delta=delta, beta_env_zeta=beta_env_sig(GD, LO, UD[-1]), beta_env_cf=beta_env_sig(cf, LO, UD[-1]),
               beta_env_mirror=beta_env_sig(mp_, LO, UD[-1]))
    # fenêtres équilibrées (retour) et non équilibrées, m ≈ 256 : décalage de β̂ induit
    dr = []; dn = []
    for i0, i1 in rand_w:            # fenêtres de longueur 1 en u, glissantes
        b0 = beta_trans_sig(GD, i0, i1); b1 = beta_trans_sig(cf, i0, i1)
        if math.isnan(b0) or math.isnan(b1): continue
        (dr if state[i0] == state[i1] else dn).append(b1 - b0)
    res.update(shift_return_median=float(np.median(dr)), shift_nonreturn_median=float(np.median(dn)), shift_return_iqr=float(np.quantile(dr, .75) - np.quantile(dr, .25)),
               shift_nonreturn_iqr=float(np.quantile(dn, .75) - np.quantile(dn, .25)))
    # contacts du mode 1 : décalage log λ = (arctan(T/β) − arctan(2T))/T ; marge de succession inchangée (rang seul)
    res["contact_shift_log_lambda"] = float((math.atan(T1 / (0.5 + delta)) - math.atan(2 * T1)) / T1)
    # erreur de reconstruction : résidu après les 5 modes extraits, zêta contre contrefactuel (identique sauf le mode 1 remplacé)
    rec = GD - sum(C.mode_normalized(T, b, UD) for T, b in MODES)
    res["reconstruction_rms_zeta"] = float(np.sqrt(np.mean(rec ** 2)))
    res["reconstruction_rms_cf_with_true_modes"] = float(np.sqrt(np.mean((cf - sum(C.mode_normalized(T, b, UD) for T, b in MODES)) ** 2)))
    res["individual_signal_rms_change"] = float(np.sqrt(np.mean((cf - GD) ** 2)))
    dcf = (C.mode_smoothed(T1, 0.5 + delta, uu) - C.mode_smoothed(T1, 0.5, uu))
    res["collective_D_rms_change_m64"] = float(np.sqrt(np.mean([(dcf[i1] - dcf[i0]) ** 2 for i0, i1 in wins])))
    B5[str(delta)] = res
    say(f"  δ={delta}: β̂_env zêta {res['beta_env_zeta']:.4f}, contrefactuel {res['beta_env_cf']:.4f}, paire miroir {res['beta_env_mirror']:.4f} ; "
        f"décalage de β̂ (fenêtres retour / non-retour) {res['shift_return_median']:+.4f} / {res['shift_nonreturn_median']:+.4f} ; log λ contacts {res['contact_shift_log_lambda']:.2e}")
OUT["B5"] = B5

# ---------------------------------------------------------------- B6 : grandeurs conservées candidates
say("=== B6 : candidats à une grandeur conservée I(W) sur fenêtres d'un tour (L = 2π/T̂₁), consécutives")
wins = consecutive(2 * math.pi / T1); m = int(np.median([j - i for i, j in wins]))
I = {k: [] for k in ["signed_D", "energy", "cov_tau_phase", "flux_logP", "logenv", "proj_t15", "proj_t51", "proj_t11", "proj_t55"]}
for i0, i1 in wins:
    w = window_props(i0, i1)
    I["signed_D"].append(w["D"])
    du_ = np.diff(uu[i0:i1 + 1]); I["energy"].append(float(np.sum(du_ * gg[i0:i1] ** 2) / (uu[i1] - uu[i0])))
    c = np.cos(T1 * uu[i0:i1] - phi1); t = tau[i0:i1]
    I["cov_tau_phase"].append(float(np.mean(((t == 2).astype(float) - (t == 1)) * c)))
    I["flux_logP"].append(math.log(abs(proj(T1, i0, i1))))
    I["logenv"].append(float(np.log(np.sqrt(np.mean(gg[i0:i1] ** 2)))))
    for lbl, code in [("t55", 0), ("t51", 1), ("t15", 2), ("t11", 3)]:
        idx = i0 + np.nonzero(t == code)[0]
        I["proj_" + lbl].append(abs(np.sum(np.log(pp[1:][idx]) * pp[1:][idx] ** -0.5 * np.exp(-1j * T1 * uu[1:][idx]))) / max(1, len(idx)))
B6 = {}
for k, v in I.items():
    v = np.array(v); d = np.diff(v)
    B6[k] = dict(mean=float(v.mean()), std=float(v.std()), diff_mean=float(d.mean()), diff_std=float(d.std()),
                 slope_per_u=float(np.polyfit([uu[i0] for i0, _ in wins], v, 1)[0]), rel_stability=float(d.std() / (abs(v.mean()) + 1e-300)))
    say(f"  {k:14s} moyenne {v.mean():+.3e} σ {v.std():.3e} | Δ moy {d.mean():+.3e} σΔ {d.std():.3e} | pente/u {B6[k]['slope_per_u']:+.3e}")
OUT["B6"] = B6

# ---------------------------------------------------------------- C : croisement — une table par fenêtre
say("=== C : table de croisement (fenêtres d'un tour, glissantes au pas L/4)")
wins = consecutive(2 * math.pi / T1, step=math.pi / (2 * T1)); m = int(np.median([j - i for i, j in wins]))
rowsC = []
Tloc_grid = np.arange(T1 - 1.0, T1 + 1.0, 0.01)
# C : estimation locale de T sur chaque fenêtre (pic de |P_T| dans ±1 autour de T̂₁)
for i0, i1 in wins:
    w = window_props(i0, i1); w.update(i0=int(i0), i1=int(i1))
    p1 = proj(T1, i0, i1); b = beta_pair(T1, i0, i1)
    others = sum(C.mode_normalized(T, bb, UD) for T, bb in MODES[1:])
    pint = C.projection(others, UD, T1, uu[i0], uu[i1], "hann")    # interférence des autres modes extraits (estimation, premiers seuls)
    ptar = C.projection(C.mode_normalized(T1, B1, UD), UD, T1, uu[i0], uu[i1], "hann")
    spec = np.abs(C.projection_scan(GD, UD, Tloc_grid, uu[i0], uu[i1], "hann"))
    Tloc = float(Tloc_grid[int(np.argmax(spec))])
    w.update(absP1=abs(p1), beta=b, T_local=Tloc, interf_ratio=abs(pint) / abs(ptar), amp_balance=float(np.sum(np.abs(gg[i0:i1]) * np.diff(uu[i0:i1 + 1]))))
    rowsC.append(w)
for j in range(len(rowsC) - 1):
    rowsC[j]["next_balance_var"] = rowsC[j + 1]["amp_balance"] - rowsC[j]["amp_balance"]
rowsC[-1]["next_balance_var"] = float("nan")
ok = [r for r in rowsC if not math.isnan(r["beta"]) and r["Lu"] > 0]
marg = np.array([abs(r["beta"] - 0.5) for r in ok]); intf = np.array([r["interf_ratio"] for r in ok])
Xg = np.array([[r["n15"] - r["n51"], r["n11"] - r["n55"], r["mean_mag"], r["Lu"]] for r in ok], float)
# phase de battement 1–2 au centre de la fenêtre (interférence attendue ∝ cos de cette phase)
beat = np.array([math.cos((MODES[1][0] - T1) * (uu[r["i0"]] + uu[r["i1"]]) / 2) for r in ok]) if ok and "i0" in ok[0] else None
OUT["C"] = dict(m=m, n=len(ok), corr_margin_interf=float(np.corrcoef(marg, intf)[0, 1]), r2_margin_on_grammar=r2(marg, Xg),
                r2_interf_on_grammar=r2(intf, Xg), r2_margin_on_interf=r2(marg, intf[:, None]),
                corr_margin_Lu=float(np.corrcoef(marg, Xg[:, 3])[0, 1]), corr_interf_Lu=float(np.corrcoef(intf, Xg[:, 3])[0, 1]),
                r2_interf_on_beat_phase=r2(intf, beat[:, None]) if beat is not None else float("nan"),
                r2_margin_on_beat_phase=r2(marg, beat[:, None]) if beat is not None else float("nan"),
                rows=rowsC)
say(f"  n={len(ok)} ; corr(marge, interférence) {OUT['C']['corr_margin_interf']:.3f} ; R² marge~grammaire {OUT['C']['r2_margin_on_grammar']:.3f} ; "
    f"R² interférence~grammaire {OUT['C']['r2_interf_on_grammar']:.3f} ; R² marge~interférence {OUT['C']['r2_margin_on_interf']:.3f} ; corr(marge, Lu) {OUT['C']['corr_margin_Lu']:.3f} ; "
    f"R² interférence~phase de battement 1–2 {OUT['C']['r2_interf_on_beat_phase']:.3f} ; R² marge~phase de battement {OUT['C']['r2_margin_on_beat_phase']:.3f}")
OUT["elapsed_s"] = time.time() - T0
json.dump(OUT, open(os.path.join(HERE, "data", "e350_axisBC_results.json"), "w"), indent=1, default=float)
open(os.path.join(HERE, "data", "e350_axisBC_log.md"), "w").write("\n".join(LOG) + "\n")
say(f"terminé en {time.time() - T0:.0f}s")
