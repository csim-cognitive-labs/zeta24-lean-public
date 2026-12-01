#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""E244 -- amplitude stable et synchronisation : conséquences de la loi arithmétique vraie sur les amplitudes.
Aucune normalisation. Zéros d'Odlyzko (5000). Aucun fichier Lean touché. Déterministe."""
import os, time, json, csv
import numpy as np
from scipy import stats
from scipy.optimize import least_squares
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data", "odlyzko_zeros1_first5000.txt")
os.chdir(HERE)
BLUE, ORANGE, TEAL, PURPLE, GRAY = "#2a6fdb", "#e8710a", "#1a9e77", "#7a5195", "#888888"
plt.rcParams.update({"font.size": 9, "axes.linewidth": 0.6, "axes.grid": True, "grid.alpha": 0.18,
                     "grid.linewidth": 0.4, "lines.linewidth": 0.9, "axes.spines.top": False,
                     "axes.spines.right": False, "legend.frameon": False})
LOG, METR, STATUS = [], {}, []


def P(*a):
    s = " ".join(str(x) for x in a); print(s); LOG.append(s)


def status(test, st, txt):
    STATUS.append((test, st, txt)); P(f"[{st}] {test} : {txt}")


def savefig(fig, name):
    fig.savefig(name + ".png", dpi=150, bbox_inches="tight"); fig.savefig(name + ".svg", bbox_inches="tight"); plt.close(fig)


Tz = np.loadtxt(DATA); assert len(Tz) == 5000
rho = 0.5 + 1j * Tz
LIM = 2200
sv = np.ones(LIM + 1, bool); sv[:2] = False
for i in range(2, int(LIM ** .5) + 1):
    if sv[i]: sv[i * i::i] = False
PR = np.nonzero(sv)[0]
Lam = np.zeros(LIM + 1)
for p in PR:
    q = p
    while q <= LIM: Lam[q] = np.log(p); q *= p
nn = np.arange(LIM + 1)
cL, cnL = np.cumsum(Lam), np.cumsum(nn * Lam)
i = np.nonzero(PR[:-1] < 2000)[0]
pA, qA = PR[i].astype(float), PR[i + 1].astype(float)
nG = len(pA)
la, lb = np.log(pA), np.log(qA)


def R_smooth(N):
    N = N.astype(int); x = N.astype(float)
    psi1 = x * cL[N] - cnL[N]          # sum_{n<x} Lambda(n)(x-n)
    u = 1 / x
    triv = u * np.arctanh(u) + 0.5 * np.log(1 - u * u) if False else u * 0.5 * np.log((1 + u) / (1 - u)) + 0.5 * np.log(1 - u * u)
    return psi1 / x - x / 2 + np.log(2 * np.pi) + triv


CS = R_smooth(qA) - R_smooth(pA)       # cible par écart, canal lissé
# canal psi brut (E243) pour T5
psi0 = cL - Lam / 2
CPSI = (qA - pA) - (psi0[qA.astype(int)] - psi0[pA.astype(int)]) - 0.5 * (np.log(1 - qA ** -2.0) - np.log(1 - pA ** -2.0))


def Delta(r, idx=None):
    """int_{p}^{q} x^{r-1} dx = (e^{r b}-e^{r a})/r ; [gap, point]."""
    a = (la if idx is None else la[idx])[:, None]; b = (lb if idx is None else lb[idx])[:, None]
    r = np.atleast_1d(r)[None, :]
    return (np.exp(r * b) - np.exp(r * a)) / r


def term(r, idx=None, w=1.0):
    """contribution lissée par écart du point r et de son conjugué : 2 Re[ -w Delta/(r+1) ]."""
    r = np.atleast_1d(np.asarray(r, complex))
    return 2 * (-w * Delta(r, idx) / (r + 1)[None, :]).real


def corr_r(r, w=1.0):
    return term(r, None, w)


# ------------------------------------------------------------------ T1
P("# E244 -- amplitude stable et synchronisation (aucune normalisation)\n")
P("## T1 loi par écart, canal lissé, 5000 zéros, p<2000 (" + str(nG) + " écarts)")
Mfull = np.empty((nG, 5000))
for i0 in range(0, nG, 100):
    Mfull[i0:i0 + 100] = term(rho)[i0:i0 + 100] if False else term(rho, np.arange(i0, min(nG, i0 + 100)))
S_true = Mfull.sum(1)
e1 = np.abs(S_true - CS)
T1 = dict(med_abs=float(np.median(e1)), max_abs=float(e1.max()), med_rel=float(np.median(e1 / np.abs(CS))),
          p90_rel=float(np.percentile(e1 / np.abs(CS), 90)), med_C=float(np.median(np.abs(CS))))
METR["T1"] = T1
P(f"|C_n| médian {T1['med_C']:.4e} ; erreur |S-C| médiane {T1['med_abs']:.3e}, max {T1['max_abs']:.3e} ; relative médiane {T1['med_rel']:.3e}, p90 {T1['p90_rel']:.3e}")
status("T1", "PASS" if T1["med_rel"] < 0.05 else "FAIL",
       f"loi par écart (lissé) à 5000 zéros : erreur relative médiane {T1['med_rel']:.2e}, max abs {T1['max_abs']:.2e} (plancher d'erreur de troncature) ; critère rel<5 %")
ERRN = e1.copy()                         # erreur de la loi, PAR écart (plancher par écart)
FLOOR = float(np.percentile(e1, 95)); T1["p95_abs"] = FLOOR
worst = np.argsort(e1)[-5:]; P("pires écarts de la loi (p, erreur) : " + ", ".join(f"p={pA[w]:.0f}: {e1[w]:.2e}" for w in worst))

# ------------------------------------------------------------------ T2
P("\n## T2 remplacement d'UN zéro authentique ; coefficient recomputé au nouveau point")
KS = [2, 10, 100]
defects = {}
rows = []
def slope_of(D):
    bins = np.logspace(np.log10(pA.min()), np.log10(pA.max()), 9)
    xs, ys = [], []
    for lo, hi in zip(bins[:-1], bins[1:]):
        s = (pA >= lo) & (pA < hi)
        if s.sum() >= 3: xs.append(np.log(np.sqrt(lo * hi))); ys.append(np.log(np.sqrt(np.mean(D[s] ** 2)) + 1e-300))
    return float(np.polyfit(xs, ys, 1)[0])
medC = float(np.median(np.abs(CS)))
for k in KS:
    j = k - 1; rk = rho[j]; Tk = Tz[j]
    auth = term(rk)[:, 0]
    sp = (Tz[j + 1] - Tz[j]) / 2
    variants = {
        "(a) beta=1/4, T": [(0.25 + 1j * Tk, 1.0)],
        "(b) beta=1/2, T+0.1": [(0.5 + 1j * (Tk + 0.1), 1.0)],
        "(b) beta=1/2, T+0.5": [(0.5 + 1j * (Tk + 0.5), 1.0)],
        f"(b) beta=1/2, T+demi-espacement({sp:.3f})": [(0.5 + 1j * (Tk + sp), 1.0)],
        "(c) paire 1/4 & 3/4 a T, poids 1+1": [(0.25 + 1j * Tk, 1.0), (0.75 + 1j * Tk, 1.0)],
        "(c) paire 1/4 & 3/4 a T, poids 1/2+1/2": [(0.25 + 1j * Tk, .5), (0.75 + 1j * Tk, .5)],
    }
    for name, pts in variants.items():
        new = sum(term(r, None, w)[:, 0] for r, w in pts)
        D = new - auth
        disp = float(np.mean([abs(r - rk) for r, w in pts]))
        r_ = dict(k=k, variante=name, max=float(np.abs(D).max()), rms=float(np.sqrt(np.mean(D ** 2))),
                  sur_C=float(np.sqrt(np.mean(D ** 2)) / medC), sur_auth=float(np.sqrt(np.mean(D ** 2)) / np.sqrt(np.mean(auth ** 2))),
                  pente=slope_of(D), sur_plancher=float(np.median(np.abs(D) / np.maximum(ERRN, 1e-12))), par_deplacement=float(np.sqrt(np.mean(D ** 2)) / disp))
        rows.append(r_); defects[(k, name)] = D
        P(f"k={k:>3} {name:<42} max|D|={r_['max']:.3e} rms={r_['rms']:.3e} rms/|C|med={r_['sur_C']:.3f} rms/auth_k={r_['sur_auth']:.3f} pente={r_['pente']:+.2f} med(|D|/erreur_loi)={r_['sur_plancher']:.1e} rms/|dρ|={r_['par_deplacement']:.3e}")
METR["T2"] = rows
def grp(prefix): return [r for r in rows if r["variante"].startswith(prefix)]
for key, pre in (("AMPLITUDE_CHANGE_BREAKS_RECONSTRUCTION", "(a)"), ("FREQUENCY_CHANGE_BREAKS_RECONSTRUCTION", "(b)"),
                 ("MIRROR_PAIR_BREAKS_RECONSTRUCTION", "(c)")):
    g = grp(pre); mn = min(r["sur_plancher"] for r in g)
    status("T2" + pre, "PASS" if mn > 10 else "FAIL", f"{key} : rapport médian défaut/erreur-de-la-loi par écart, minimum sur variantes et k = {mn:.1e} ; critère > 10")
aa = [r for r in rows if r["variante"].startswith("(a)")]; bb = [r for r in rows if r["variante"] == "(b) beta=1/2, T+0.1"]
P("DIAGNOSTIC asymétrie (rms par unité de déplacement |Δρ|) : amplitude(a) " + ", ".join(f"k={r['k']}:{r['par_deplacement']:.3e}" for r in aa)
  + " | fréquence(T+0.1) " + ", ".join(f"k={r['k']}:{r['par_deplacement']:.3e}" for r in bb))
status("T2-asymétrie", "DIAGNOSTIC", "tout remplacement casse la reconstruction (l'identité exclut toute substitution, pas spécifiquement l'amplitude) ; "
       "la différence amplitude/fréquence n'est que de magnitude par unité de déplacement (voir lignes ci-dessus), pas de nature")

fig, ax = plt.subplots(1, 2, figsize=(11, 3.8))
k = 10
ax[0].semilogy(pA, np.abs(defects[(k, "(a) beta=1/4, T")]) + 1e-18, color=BLUE, label="amplitude : β=1/4, même T")
ax[0].semilogy(pA, np.abs(defects[(k, "(b) beta=1/2, T+0.1")]) + 1e-18, color=ORANGE, label="fréquence : T+0,1")
ax[0].semilogy(pA, np.abs(defects[(k, "(c) paire 1/4 & 3/4 a T, poids 1+1")]) + 1e-18, color=TEAL, label="paire miroir 1/4,3/4")
ax[0].semilogy(pA, ERRN + 1e-18, color=GRAY, lw=0.6, label="erreur de la loi (T1)")
ax[0].set_xscale("log"); ax[0].set_xlabel("$p_n$"); ax[0].set_ylabel("$|\\Delta_n|$ (brut)"); ax[0].set_title("défaut par écart, zéro $k=10$ remplacé"); ax[0].legend(fontsize=7)
for kk, ls in zip(KS, ("-", "--", ":")):
    ax[1].semilogy(pA, np.abs(defects[(kk, "(a) beta=1/4, T")]) + 1e-18, color=BLUE, ls=ls, label=f"β=1/4, k={kk}")
ax[1].set_xscale("log"); ax[1].set_xlabel("$p_n$"); ax[1].set_title("amplitude : dépendance en $k$"); ax[1].legend(fontsize=7)
savefig(fig, "fig1_defauts_par_ecart")

# ------------------------------------------------------------------ T3
P("\n## T3 compensation (HYPOTHÉTIQUE) du défaut d'amplitude k=10 sur G écarts, K autres zéros")
k = 10; j0 = k - 1
Dfull = defects[(k, "(a) beta=1/4, T")]
istart500 = int(np.argmax(pA >= 500))
order = [j for j in np.argsort(np.abs(Tz - Tz[j0])) if j != j0]
t3 = {}
rng = np.random.default_rng(244)
fig2rows = []
for G in (12, 24, 36):
    fit = np.arange(istart500 - G // 2, istart500 - G // 2 + G); tr = np.arange(fit[-1] + 1, fit[-1] + 1 + 36)
    allidx = np.concatenate([fit, tr]); Df, Dt = Dfull[fit], Dfull[tr]
    for K in (G, 2 * G):
        J = np.array(order[:K])
        base = term(rho[J], allidx)                       # [gaps, K] contributions authentiques
        def resid_f(dT):
            return Dfull[fit] + (term(0.5 + 1j * (Tz[J] + dT), fit) - base[:len(fit)]).sum(1)
        def resid_a(b):
            return Dfull[fit] + (term(b + 1j * Tz[J], fit) - base[:len(fit)]).sum(1)
        def best(res, x0s, lo, hi):
            bst = None
            for x0 in x0s:
                try:
                    s = least_squares(res, x0, bounds=(lo, hi), method="trf", max_nfev=150, xtol=1e-12, ftol=1e-12)
                except Exception:
                    continue
                if bst is None or s.cost < bst.cost: bst = s
            return bst
        sf = best(resid_f, [np.zeros(K)] + [rng.normal(0, s, K) for s in (0.02, 0.1, 0.3, 0.3)], -3 * np.ones(K), 3 * np.ones(K))
        sa = best(resid_a, [0.5 * np.ones(K)] + [np.clip(0.5 + rng.normal(0, s, K), 0.02, 1.2) for s in (0.02, 0.1, 0.3, 0.3)], 0.02 * np.ones(K), 1.2 * np.ones(K))
        # transport
        tf = Dt + (term(0.5 + 1j * (Tz[J] + sf.x), tr) - base[len(fit):]).sum(1)
        ta = Dt + (term(sa.x + 1j * Tz[J], tr) - base[len(fit):]).sum(1)
        c, *_ = np.linalg.lstsq(base[:len(fit)], -Df, rcond=1e-13)
        rin_l = np.linalg.norm(Df + base[:len(fit)] @ c) / np.linalg.norm(Df)
        rout_l = np.linalg.norm(Dt + base[len(fit):] @ c) / np.linalg.norm(Dt)
        r = dict(G=G, K=K, freq_in=float(np.linalg.norm(sf.fun) / np.linalg.norm(Df)), freq_out=float(np.linalg.norm(tf) / np.linalg.norm(Dt)),
                 amp_in=float(np.linalg.norm(sa.fun) / np.linalg.norm(Df)), amp_out=float(np.linalg.norm(ta) / np.linalg.norm(Dt)),
                 lin_in=float(rin_l), lin_out=float(rout_l), freq_dT_max=float(np.abs(sf.x).max()), amp_beta_range=(float(sa.x.min()), float(sa.x.max())))
        t3[f"G={G},K={K}"] = r; fig2rows.append(r)
        P(f"G={G:>2} K={K:>2} | fréquence seule : dans {r['freq_in']:.2e}, transport {r['freq_out']:.3f} (|ΔT|max {r['freq_dT_max']:.2f}) | "
          f"amplitude seule : dans {r['amp_in']:.2e}, transport {r['amp_out']:.3f} (β∈[{r['amp_beta_range'][0]:.2f},{r['amp_beta_range'][1]:.2f}]) | "
          f"coeff. libres : dans {r['lin_in']:.2e}, transport {r['lin_out']:.3f}")
METR["T3"] = t3
ftr = [r["freq_out"] for r in fig2rows]; atr = [r["amp_out"] for r in fig2rows]
fin = [r["freq_in"] for r in fig2rows]; ain = [r["amp_in"] for r in fig2rows]
status("T3-dans-la-fenêtre", "MESURE", f"résidu relatif dans la fenêtre : fréquence seule médian {np.median(fin):.2e}, amplitude seule {np.median(ain):.2e} (ajustement non linéaire, K≥G ; "
       "ni l'un ni l'autre n'est contraint par la loi des vrais zéros)")
status("T3-transport", "MESURE", f"résidu relatif sur les 36 écarts suivants : fréquence seule médian {np.median(ftr):.3f} (min {min(ftr):.3f}), amplitude seule {np.median(atr):.3f} (min {min(atr):.3f}), "
       f"coefficients libres {np.median([r['lin_out'] for r in fig2rows]):.3f}")
labs = [f"G={r['G']}\nK={r['K']}" for r in fig2rows]; x = np.arange(len(labs))
fig, ax = plt.subplots(1, 2, figsize=(11, 3.8))
for a, (kf, ka, kl), ttl in ((ax[0], ("freq_in", "amp_in", "lin_in"), "résidu dans les écarts ajustés"), (ax[1], ("freq_out", "amp_out", "lin_out"), "résidu sur 36 écarts suivants (transport)")):
    a.bar(x - 0.27, [r[kf] + 1e-16 for r in fig2rows], 0.27, color=ORANGE, label="fréquence seule (β=1/2)")
    a.bar(x, [r[ka] + 1e-16 for r in fig2rows], 0.27, color=BLUE, label="amplitude seule (T fixé)")
    a.bar(x + 0.27, [r[kl] + 1e-16 for r in fig2rows], 0.27, color=TEAL, label="coefficients libres")
    a.set_yscale("log"); a.set_xticks(x); a.set_xticklabels(labs, fontsize=7); a.set_title(ttl); a.axhline(1, color=GRAY, lw=0.6)
ax[0].set_ylabel("résidu / défaut initial"); ax[0].legend(fontsize=7)
savefig(fig, "fig2_ajustement_et_transport")

# ------------------------------------------------------------------ T4
P("\n## T4 contre-modèle β=1/4 : départ zéro 1 (ON), arrivée à T_l=T_2, β_l=1/4")
Te, Tl, bl = Tz[0], Tz[1], 0.25
th_line = np.arctan(2 * Tl); th_cm = np.arctan(Tl / bl)
lam = np.exp((th_cm - th_line) / Tl)
ks = np.arange(0, 41)
Ce = np.exp((np.arctan(2 * Te) + ks * np.pi) / Te)
Cl_line = np.exp((th_line + ks * np.pi) / Tl)
Cl_cm = np.exp((th_cm + ks * np.pi) / Tl)
chk = dict(phase_in_window=bool(th_line <= th_cm < th_line + 1 / (2 * Tl)), phase_excess=float(th_cm - th_line), window_top=float(1 / (2 * Tl)),
           lam=float(lam), lam_ge_1=bool(lam >= 1), lam_lt=bool(lam < np.exp(1 / (2 * Tl ** 2))), lam_bound=float(np.exp(1 / (2 * Tl ** 2))),
           contacts_eq_line_times_lam=bool(np.allclose(Cl_cm, Cl_line * lam, rtol=1e-12)),
           nested_k_ge_1=bool(np.all(Cl_cm[1:] < Ce[1:])), nested_k_ge_0=bool(np.all(Cl_cm < Ce)), min_ratio=float(np.min(Cl_cm[1:] / Ce[1:])), max_ratio=float(np.max(Cl_cm[1:] / Ce[1:])))
for kk, vv in chk.items(): P(f"{kk} = {vv}")
ok4 = chk["phase_in_window"] and chk["lam_ge_1"] and chk["lam_lt"] and chk["contacts_eq_line_times_lam"] and chk["nested_k_ge_1"]
status("T4-contrats", "PASS" if ok4 else "FAIL", f"contrats géométriques réduits satisfaits par β_l=1/4 (λ={lam:.5f}<{chk['lam_bound']:.5f}, emboîtement k≥1) : aveugles à β")
d4 = [r for r in rows if r["k"] == 2 and r["variante"].startswith("(a)")][0]
P(f"défaut arithmétique du remplacement zéro 2 → 1/4+iT_2 : max|D|={d4['max']:.3e}, rms/|C|med={d4['sur_C']:.3f}, med(|D|/erreur_loi)={d4['sur_plancher']:.1e}")
status("T4-arithmétique", "PASS" if d4["sur_plancher"] > 10 else "FAIL", "la famille modifiée ne reconstruit pas le reste avec les premiers de ζ (défaut non nul) ; "
       "cela montre seulement qu'un point de remplacement n'est pas un zéro de ζ, rien sur le zéro authentique")
fig, ax = plt.subplots(1, 2, figsize=(11, 3.8))
ax[0].plot(ks[1:], np.log(Ce[1:]), color=GRAY, label="départ $T_1$ (ligne)")
ax[0].plot(ks[1:], np.log(Cl_line[1:]), color=BLUE, label="arrivée $T_2$, β=1/2")
ax[0].plot(ks[1:], np.log(Cl_cm[1:]), color=ORANGE, label="arrivée $T_2$, β=1/4")
ax[0].set_xlabel("indice de contact $k$"); ax[0].set_ylabel("$\\log C_k$"); ax[0].set_title("contacts réduits : emboîtement conservé"); ax[0].legend(fontsize=7)
ax[1].plot(ks, np.log(Cl_cm / Cl_line), color=ORANGE, label="$\\log(C_k(1/4)/C_k(1/2))=\\log\\lambda$")
ax[1].axhline(1 / (2 * Tl ** 2), color=GRAY, lw=0.6, label="borne $1/(2T_l^2)$"); ax[1].set_xlabel("$k$"); ax[1].set_title("facteur radial constant"); ax[1].legend(fontsize=7)
savefig(fig, "fig3_contremodele_quart")

# ------------------------------------------------------------------ T5
P("\n## T5a reclassification : intensité quadratique comme correction directe (N=300, p<2000)")
N5 = 300
D5 = -Delta(rho[:N5]) / (rho[:N5] + 1)[None, :]       # termes complexes lissés par écart
Sc = D5.sum(1); S5 = 2 * Sc.real
diag = (np.abs(D5) ** 2).sum(1); inten = np.abs(Sc) ** 2; cross = inten - diag
def r2(x, y): return float(stats.linregress(x, y)[2] ** 2)
def r2multi(Xc, y):
    X = np.column_stack([np.ones(len(y))] + Xc); c, *_ = np.linalg.lstsq(X, y, rcond=None); res = y - X @ c
    return float(1 - res @ res / ((y - y.mean()) @ (y - y.mean())))
t5a = {}
for lab, tgt in (("lisse", CS), ("psi_brut", CPSI)):
    if lab == "psi_brut":
        Dp = Delta(rho[:N5]); Scp = Dp.sum(1); Sp = 2 * Scp.real; dg = (np.abs(Dp) ** 2).sum(1); it = np.abs(Scp) ** 2; cr = it - dg
    else: Sp, it, cr = S5, inten, cross
    t5a[lab] = dict(R2_lineaire=r2(Sp, tgt), R2_intensite=r2(it, tgt), R2_croise=r2(cr, tgt), R2_lin_plus_intensite=r2multi([Sp, it], tgt),
                    R2_lin_plus_croise=r2multi([Sp, cr], tgt), gain_intensite=r2multi([Sp, it], tgt) - r2(Sp, tgt))
    P(lab, {k_: round(v, 4) for k_, v in t5a[lab].items()})
METR["T5a"] = t5a
ok5a = all(t5a[l]["R2_intensite"] < 0.5 * t5a[l]["R2_lineaire"] and t5a[l]["gain_intensite"] < 0.05 for l in t5a)
status("T5a", "PASS" if ok5a else "FAIL", f"QUADRATIC_INTENSITY_AS_DIRECT_CORRECTION : R² linéaire {t5a['lisse']['R2_lineaire']:.3f} contre intensité {t5a['lisse']['R2_intensite']:.3f} "
       f"et croisé {t5a['lisse']['R2_croise']:.3f} (lissé) ; gain de l'intensité ajoutée {t5a['lisse']['gain_intensite']:.3f} ; verdict REFUTED = l'intensité n'est pas la correction directe (les battements ne sont pas réfutés comme structure)")

P("\n## T5b contacts : sous-ensemble sélectionné contre aléatoires STRATIFIÉS par hauteur (N=1000)")
N5b = 1000; Tj = Tz[:N5b]; th = np.arctan(2 * Tj)
kmin = np.ceil((Tj[None, :] * la[:, None] - th[None, :]) / np.pi)
has = (th[None, :] + kmin * np.pi) / Tj[None, :] < lb[:, None]
M5 = term(rho[:N5b]); M5p = 2 * Delta(rho[:N5b]).real
nb = 20; edges = np.quantile(np.arange(N5b), np.linspace(0, 1, nb + 1)).astype(int); edges[-1] = N5b
bins = [np.arange(edges[b], edges[b + 1]) for b in range(nb)]
rg = np.random.default_rng(244); t5b = {}
for lab, M, tgt in (("lisse", M5, CS), ("psi_brut", M5p, CPSI)):
    S_has = (M * has).sum(1); c_has = np.corrcoef(S_has, tgt)[0, 1]
    nul_s, nul_u = [], []
    for _ in range(40):
        Rs = np.zeros_like(has); Ru = np.zeros_like(has)
        for g in range(nG):
            for bidx in bins:
                m = int(has[g, bidx].sum())
                if m: Rs[g, rg.choice(bidx, m, replace=False)] = True
            Ru[g, rg.choice(N5b, int(has[g].sum()), replace=False)] = True
        nul_s.append(np.corrcoef((M * Rs).sum(1), tgt)[0, 1]); nul_u.append(np.corrcoef((M * Ru).sum(1), tgt)[0, 1])
    t5b[lab] = dict(corr_contact=float(c_has), strat_mean=float(np.mean(nul_s)), strat_sd=float(np.std(nul_s)), unstrat_mean=float(np.mean(nul_u)), unstrat_sd=float(np.std(nul_u)),
                    z_strat=float((c_has - np.mean(nul_s)) / (np.std(nul_s) + 1e-12)), z_unstrat=float((c_has - np.mean(nul_u)) / (np.std(nul_u) + 1e-12)),
                    nul_strat=nul_s, nul_unstrat=nul_u)
    P(f"{lab} : corr contact {c_has:+.4f} ; hasard non stratifié {np.mean(nul_u):+.4f}±{np.std(nul_u):.4f} (z={t5b[lab]['z_unstrat']:+.1f}) ; hasard stratifié par hauteur {np.mean(nul_s):+.4f}±{np.std(nul_s):.4f} (z={t5b[lab]['z_strat']:+.1f})")
METR["T5b"] = {k_: {a: b for a, b in v.items() if not a.startswith("nul")} for k_, v in t5b.items()}
sp_ = t5b["lisse"]["z_strat"] > 3
status("T5b", "MESURE", f"CONTACTS_STRATIFIED : lissé corr contact {t5b['lisse']['corr_contact']:+.3f} contre stratifié {t5b['lisse']['strat_mean']:+.3f}±{t5b['lisse']['strat_sd']:.3f} "
       f"(z={t5b['lisse']['z_strat']:+.1f}) ; psi brut {t5b['psi_brut']['corr_contact']:+.3f} contre {t5b['psi_brut']['strat_mean']:+.3f}±{t5b['psi_brut']['strat_sd']:.3f} (z={t5b['psi_brut']['z_strat']:+.1f}) ; "
       f"sélection spécifique après stratification : {'OUI' if sp_ else 'NON'}")

fig, ax = plt.subplots(1, 3, figsize=(12, 3.7))
ax[0].scatter(S5, CS, s=6, color=BLUE, label="$S_N$ linéaire"); lim = [min(CS.min(), S5.min()), max(CS.max(), S5.max())]; ax[0].plot(lim, lim, color=GRAY, lw=0.6, label="$S=C$")
ax[0].set_xlabel("somme linéaire"); ax[0].set_ylabel("$C_n$ (lissé)"); ax[0].set_title(f"$R^2$={t5a['lisse']['R2_lineaire']:.3f}"); ax[0].legend(fontsize=7)
ax[1].scatter(inten, CS, s=6, color=ORANGE, label="intensité $|\\sum\\Delta|^2$"); ax[1].set_xscale("symlog", linthresh=1e-4); ax[1].set_xlabel("intensité"); ax[1].set_title(f"$R^2$={t5a['lisse']['R2_intensite']:.3f}"); ax[1].legend(fontsize=7)
ax[2].scatter(cross, CS, s=6, color=TEAL, label="somme croisée (battements)"); ax[2].set_xscale("symlog", linthresh=1e-4); ax[2].set_xlabel("terme croisé"); ax[2].set_title(f"$R^2$={t5a['lisse']['R2_croise']:.3f}"); ax[2].legend(fontsize=7)
savefig(fig, "fig4_intensite_quadratique")

fig, ax = plt.subplots(1, 2, figsize=(11, 3.7))
for a, lab in zip(ax, ("lisse", "psi_brut")):
    a.hist(t5b[lab]["nul_unstrat"], bins=20, color=GRAY, alpha=0.7, label="aléatoire non stratifié")
    a.hist(t5b[lab]["nul_strat"], bins=20, color=BLUE, alpha=0.7, label="aléatoire stratifié (hauteur)")
    a.axvline(t5b[lab]["corr_contact"], color=ORANGE, label="sélection par contacts"); a.set_xlabel("corrélation avec $C_n$"); a.set_title(f"canal {lab}"); a.legend(fontsize=7)
savefig(fig, "fig5_contacts_stratifies")

# ------------------------------------------------------------------ verdicts / sorties
def stt(prefix): return [s for s in STATUS if s[0].startswith(prefix)][0][1]
V = {"PER_GAP_LAW": stt("T1"), "AMPLITUDE_CHANGE_BREAKS_RECONSTRUCTION": "TRUE" if stt("T2(a)") == "PASS" else "FALSE",
     "FREQUENCY_CHANGE_BREAKS_RECONSTRUCTION": "TRUE" if stt("T2(b)") == "PASS" else "FALSE",
     "MIRROR_PAIR_BREAKS_RECONSTRUCTION": "TRUE" if stt("T2(c)") == "PASS" else "FALSE",
     "FREQUENCY_ONLY_COMPENSATION_TRANSPORTS": "FALSE" if min(ftr) > 0.5 else "TRUE",
     "AMPLITUDE_ONLY_COMPENSATION_TRANSPORTS": "FALSE" if min(atr) > 0.5 else "TRUE",
     "COUNTERMODEL_QUARTER_SATISFIES_CONTRACTS": "TRUE" if ok4 else "FALSE",
     "QUADRATIC_INTENSITY_AS_DIRECT_CORRECTION": "REFUTED" if ok5a else "NOT_REFUTED",
     "CONTACTS_STRATIFIED": "SPECIFIC" if sp_ else "NOT_SPECIFIC"}
METR["VERDICTS"] = V; METR["runtime_s"] = time.time() - T0
P("\n## Verdicts"); [P(f"{k_} = {v}") for k_, v in V.items()]
P(f"\nDurée : {time.time()-T0:.1f} s")
METR["STATUS"] = STATUS
json.dump(METR, open("e244_metrics.json", "w"), indent=1, default=lambda o: o.tolist() if hasattr(o, "tolist") else str(o))
open("e244_output.md", "w").write("\n".join(LOG) + "\n")
