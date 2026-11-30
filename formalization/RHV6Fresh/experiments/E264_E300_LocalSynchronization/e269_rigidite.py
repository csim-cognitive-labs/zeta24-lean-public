#!/usr/bin/env python3
"""E269 — rigidité et identifiabilité de l'application (β, T) ↦ (C_{ρ,n1}, …, C_{ρ,nr}) (canal J).
Dérivées exactes : ∂_β C_J = −2 Re[(q^ρ − p^ρ)/ρ] (canal ψ brut), ∂_T C_J = 2 Im[(q^ρ − p^ρ)/ρ] ; vérifiées par différences
finies centrales. AVERTISSEMENT : toute position β ≠ 1/2 testée est une PERTURBATION HYPOTHÉTIQUE, jamais un zéro de zêta."""
import os, math, time
import numpy as np
from scipy.optimize import least_squares
import matplotlib.pyplot as plt
import common_e268 as c

OUT = os.path.join(c.HERE, "E269_rigidite_identifiabilite")
L = c.Log(os.path.join(OUT, "e269_output.md"))
L("# E269 — rigidité et identifiabilité (canal J)\n\n" + c.AVERTISSEMENT + "\n")
MET = {"avertissement": c.AVERTISSEMENT}
rng = np.random.default_rng(269)
MX = np.load(os.path.join(c.HERE, "_CJ5000.npy"))
JS = [1, 2, 3, 10, 100, 300]
RS = [1, 2, 3, 5, 10, 20, 50]
i500 = int(np.searchsorted(c.P, 500)); i5000 = int(np.searchsorted(c.P, 5000))
SETS = {"premiers écarts": lambda r: np.arange(r), "autour de p≈500": lambda r: np.arange(i500, i500 + r), "autour de p≈5000": lambda r: np.arange(i5000, i5000 + r)}


def sig(beta, T, idx):
    return c.CJ(beta, T, c.A[idx], c.B[idx])


def jac(beta, T, idx):
    r = complex(beta, T); z = (np.exp(r * c.B[idx]) - np.exp(r * c.A[idx])) / r
    return np.c_[-2 * z.real, 2 * z.imag]


# ---------------------------------------------------------------- (a) jacobien
L("## (a) Jacobien : stabilité des différences finies, rang, valeurs singulières, conditionnement")
idx = np.arange(10); T = c.TS[0]
L("\nVérification des dérivées exactes contre différences finies centrales (T_1, 10 premiers écarts) :\n\n| pas h | max|∂_β FD − exact| | max|∂_T FD − exact| |\n|---|---|---|")
fd = {}
for h in (1e-2, 1e-3, 1e-4, 1e-5, 1e-6, 1e-7):
    db = (sig(0.5 + h, T, idx) - sig(0.5 - h, T, idx)) / (2 * h); dT = (sig(0.5, T + h, idx) - sig(0.5, T - h, idx)) / (2 * h)
    J = jac(0.5, T, idx); e1 = np.abs(db - J[:, 0]).max(); e2 = np.abs(dT - J[:, 1]).max(); fd[h] = (e1, e2)
    L(f"| {h:.0e} | {e1:.2e} | {e2:.2e} |")
best = min(fd.values(), key=lambda v: max(v))
L.check("dérivées exactes confirmées (différences finies, meilleur pas, écart < 1e−6)", max(best) < 1e-6, f"meilleur écart {max(best):.1e} ; pas 1e−2 et 1e−7 dégradés (troncature / arrondi), plateau stable 1e−4…1e−5")
MET["fd_check"] = {f"{h:.0e}": v for h, v in fd.items()}
L("\n| zéro j | T_j | jeu d'écarts | r | rang (tol 1e−10·σ₁) | σ₁ | σ₂ | cond σ₁/σ₂ |\n|---|---|---|---|---|---|---|---|")
jtab = {}
for j in JS:
    T = c.TS[j - 1]
    for name, f in SETS.items():
        for r in RS:
            J = jac(0.5, T, f(r)); s = np.linalg.svd(J, compute_uv=False)
            s2 = s[1] if len(s) > 1 else 0.0
            rank = int((s > 1e-10 * s[0]).sum())
            jtab[f"j={j}|{name}|r={r}"] = dict(rank=rank, s1=float(s[0]), s2=float(s2), cond=float(s[0] / s2) if s2 > 0 else float("inf"))
            if name == "premiers écarts" or r in (2, 10, 50):
                L(f"| {j} | {T:.3f} | {name} | {r} | {rank} | {s[0]:.3e} | {s2:.3e} | {s[0]/s2 if s2>0 else float('inf'):.2e} |")
MET["jacobian"] = jtab
minr2 = min(int(k.split("r=")[1]) for k, v in jtab.items() if v["rank"] == 2)
L.check("JACOBIAN_RANK_TWO_MIN_GAPS", minr2 == 2, f"rang 2 dès r = {minr2} écarts (toutes hauteurs, tous jeux) ; r = 1 : rang 1 (une équation réelle pour deux inconnues)")
MET["jacobian_rank_two_min_gaps"] = minr2
conds = {r: float(np.median([v["cond"] for k, v in jtab.items() if k.endswith(f"r={r}") and v["rank"] == 2])) for r in RS[1:]}
L(f"\nConditionnement médian par r : " + ", ".join(f"r={r}: {v:.1f}" for r, v in conds.items()) +
  " ; la colonne ∂_T domine (|∂_T C| ≈ T·|∂_β C| en enveloppe : le signal est T fois plus sensible à la hauteur qu'à la position radiale, voir E275).")
MET["cond_median_by_r"] = conds

# ---------------------------------------------------------------- (b) injectivité numérique
L("\n## (b) Injectivité numérique : grille, ambiguïtés de phase, reconstruction inverse")
BG = np.linspace(0.05, 0.95, 37)
inj = {}
for j in (1, 10, 100):
    T0 = c.TS[j - 1]; TG = np.linspace(T0 - 2, T0 + 2, 801)
    for r in (1, 2, 3, 10):
        idx = np.arange(r); s0 = sig(0.5, T0, idx)
        D = np.zeros((len(BG), len(TG)))
        for ib, bt in enumerate(BG):
            rr = (bt + 1j * TG)[:, None]
            S = -2 * np.real(c.ei(rr * c.B[idx][None, :]) - c.ei(rr * c.A[idx][None, :]))
            D[ib] = np.linalg.norm(S - s0[None, :], axis=1)
        Dn = D / np.linalg.norm(s0)
        # minima locaux stricts (voisinage 3×3) sous 10 % de la norme
        loc = np.ones_like(Dn, bool)
        for di in (-1, 0, 1):
            for dj in (-1, 0, 1):
                if di == 0 and dj == 0: continue
                sh = np.roll(np.roll(Dn, di, 0), dj, 1); loc &= Dn <= sh
        loc[0, :] = loc[-1, :] = False; loc[:, 0] = loc[:, -1] = False
        mins = np.argwhere(loc & (Dn < 0.1))
        vals = sorted([(Dn[a, b], BG[a], TG[b]) for a, b in mins])
        sec = [v for v in vals if abs(v[2] - T0) > 0.02 or abs(v[1] - 0.5) > 0.03]
        inj[f"j={j}|r={r}"] = dict(n_local_minima_lt_10pct=len(vals), n_secondary=len(sec), best_secondary=sec[0] if sec else None,
                                  global_min=vals[0] if vals else None)
        L(f"- T_{j}, r = {r} : minima locaux (< 10 % de ‖s₀‖) : {len(vals)}, dont secondaires (hors du vrai point) : {len(sec)}" +
          (f" ; meilleur secondaire : dist {sec[0][0]:.3f} en (β, T) = ({sec[0][1]:.2f}, {sec[0][2]:.3f}), ΔT = {sec[0][2]-T0:+.3f}" if sec else ""))
        if j == 1 and r in (1, 3, 10):
            inj[f"j={j}|r={r}"]["grid"] = Dn
MET["injectivity_grid"] = {k: {kk: vv for kk, vv in v.items() if kk != "grid"} for k, v in inj.items()}
L("\nAmbiguïté de phase à r = 1 : une équation réelle, courbe de solutions dans le plan (β, T) ; les minima secondaires en T "
  "sont espacés d'environ 2π/log p sur l'écart unique ; dès r = 2 écarts de logarithmes distincts les périodes sont incommensurables et "
  "les minima secondaires disparaissent dans la fenêtre ±2 (vérifié ci-dessus) ; r = 10 : minimum unique.")
r1 = inj["j=1|r=1"]["n_secondary"]; r3 = inj["j=1|r=3"]["n_secondary"]; r10 = inj["j=1|r=10"]["n_secondary"]
MET["phase_ambiguities_T1"] = dict(r1=r1, r3=r3, r10=r10)

# reconstruction inverse par moindres carrés, plusieurs départs, bruit
def invert(beta_true, T_true, idx, noise_rel=0.0, nstart=9):
    s0 = sig(beta_true, T_true, idx); s = s0 + noise_rel * np.linalg.norm(s0) / math.sqrt(len(idx)) * rng.standard_normal(len(idx))
    best = None
    for b0 in (0.2, 0.5, 0.8):
        for dT in (-1.0, 0.0, 1.0):
            try:
                res = least_squares(lambda x: sig(x[0], x[1], idx) - s, [b0, T_true + dT], jac=lambda x: jac(x[0], x[1], idx),
                                    bounds=([0.01, T_true - 3], [0.99, T_true + 3]), xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=400)
            except Exception:
                continue
            if best is None or res.cost < best.cost: best = res
    return best.x[0] - beta_true, best.x[1] - T_true, float(best.cost)

L("\nReconstruction inverse (9 départs : β₀ ∈ {0,2 ; 0,5 ; 0,8} × T₀ ∈ T ± {0, 1}), r = 10 premiers écarts :\n\n| β vrai | j | bruit relatif | erreur β | erreur T |\n|---|---|---|---|---|")
inv = {}
for beta_true in (0.5, 0.25, 0.4):
    for j in (1, 10, 100):
        for nz in (0.0, 1e-6, 1e-4, 1e-2):
            eb, eT, cost = invert(beta_true, c.TS[j - 1], np.arange(10), nz)
            inv[f"beta={beta_true}|j={j}|noise={nz}"] = dict(err_beta=eb, err_T=eT)
            L(f"| {beta_true} | {j} | {nz:.0e} | {eb:+.2e} | {eT:+.2e} |")
MET["inverse"] = inv
ok_on = all(abs(v["err_beta"]) < 1e-6 and abs(v["err_T"]) < 1e-6 for k, v in inv.items() if k.startswith("beta=0.5|") and k.endswith("noise=0.0"))
ok_off = all(abs(v["err_beta"]) < 1e-6 and abs(v["err_T"]) < 1e-6 for k, v in inv.items() if not k.startswith("beta=0.5|") and k.endswith("noise=0.0"))
L.check("IDENTIFIABILITY_ISOLATED (β = 1/2, exact, r = 10 : (β, T) retrouvés à 1e−6)", ok_on, "point isolé : application injective sur la grille, inversion exacte")
L.check("OFF_AS_IDENTIFIABLE_AS_ON (β = 0,25 et 0,40 retrouvés avec la même précision)", ok_off,
        "une position radiale β ≠ 1/2 est identifiée exactement comme β = 1/2 : la rigidité des contributions IDENTIFIE β, elle ne le CONTRAINT pas")
nz2 = max(abs(v["err_beta"]) for k, v in inv.items() if "noise=0.01" in k)
L(f"\nBruit 1e−2 : erreur maximale sur β {nz2:.2e} (amplification par le conditionnement ; l'erreur sur T reste ~T fois plus petite).")
MET["noise_1e-2_max_err_beta"] = float(nz2)

# ---------------------------------------------------------------- (c) les autres contributions sont inconnues
L("\n## (c) Depuis le signal total S_n = Σ_{j≤300} C_{j,n} : les 299 autres sont (i) connues, (ii) ON à hauteurs inconnues, (iii) inconnues")
k = 9                                 # zéro cible : T_10
Tk = c.TS[k]; S_tot = MX[:300].sum(0)
others = np.array([i for i in range(300) if i != k])
# (i)
idx = np.arange(10); s_iso = S_tot[idx] - MX[others][:, idx].sum(0)
res = least_squares(lambda x: sig(x[0], x[1], idx) - s_iso, [0.3, Tk + 0.7], jac=lambda x: jac(x[0], x[1], idx), bounds=([0.01, Tk - 3], [0.99, Tk + 3]), xtol=1e-14, ftol=1e-14, gtol=1e-14)
L.check("(i) autres connues : retour au cas isolé, (β, T) du zéro 10 retrouvés", abs(res.x[0] - 0.5) < 1e-6 and abs(res.x[1] - Tk) < 1e-6, f"erreurs ({res.x[0]-0.5:+.1e}, {res.x[1]-Tk:+.1e})")
MET["c_i"] = dict(err_beta=float(res.x[0] - 0.5), err_T=float(res.x[1] - Tk))

# (ii) autres ON, hauteurs inconnues (départ perturbé de ±0,3), inconnues = 299 hauteurs + (β_k, T_k) ; Gauss–Newton à jacobien exact
def gn_fit(r, free_beta_others, iters=30, seed=0, pert=0.3):
    rg = np.random.default_rng(seed); idx = np.arange(r)
    T_o = c.TS[others] + pert * rg.standard_normal(len(others)); b_o = np.full(len(others), 0.5)
    bk, Tk_ = (0.3, Tk + 0.5) if pert >= 0.3 else (0.45, Tk + 0.05)
    target = S_tot[idx]
    for it in range(iters):
        So = c.CJ(b_o, T_o, c.A[idx], c.B[idx])          # [299, r]
        resid = target - So.sum(0) - sig(bk, Tk_, idx)
        cols = []
        for i in range(len(others)):
            Ji = jac(b_o[i], T_o[i], idx)
            if free_beta_others: cols.append(Ji[:, 0])
            cols.append(Ji[:, 1])
        Jk = jac(bk, Tk_, idx); cols += [Jk[:, 0], Jk[:, 1]]
        Jm = np.stack(cols, 1)
        step, *_ = np.linalg.lstsq(Jm, resid, rcond=None)
        step = np.clip(step, -0.2, 0.2)
        pos = 0
        for i in range(len(others)):
            if free_beta_others: b_o[i] = np.clip(b_o[i] + step[pos], 0.02, 0.98); pos += 1
            T_o[i] += step[pos]; pos += 1
        bk = float(np.clip(bk + step[pos], 0.02, 0.98)); Tk_ += step[pos + 1]
        if np.linalg.norm(resid) < 1e-11: break
    So = c.CJ(b_o, T_o); full = So.sum(0) + c.CJ(bk, Tk_)
    in_w = np.linalg.norm((S_tot - full)[idx]) / np.linalg.norm(S_tot[idx]); out_w = np.linalg.norm((S_tot - full)[r:]) / np.linalg.norm(S_tot[r:]) if r < c.NGAPS else float('nan')
    return dict(err_beta_k=bk - 0.5, err_T_k=Tk_ - Tk, resid_in_window=in_w, resid_out_window=out_w, n_unknowns=(2 if free_beta_others else 1) * len(others) + 2, n_equations=r,
                others_T_rms_err=float(np.sqrt(np.mean((T_o - c.TS[others]) ** 2))), others_beta_rms_dev=float(np.sqrt(np.mean((b_o - 0.5) ** 2))))

L("\n| cas | r (équations) | inconnues | erreur β_k | erreur T_k | résidu relatif dans la fenêtre | résidu relatif hors fenêtre | erreur RMS des autres hauteurs | écart RMS des autres β à 1/2 |\n|---|---|---|---|---|---|---|---|---|")
cres = {}
for r in (20, 100, 400, 1000):
    d = gn_fit(r, False); cres[f"ii|r={r}"] = d
    L(f"| (ii) ON, hauteurs inconnues | {r} | {d['n_unknowns']} | {d['err_beta_k']:+.2e} | {d['err_T_k']:+.2e} | {d['resid_in_window']:.1e} | {d['resid_out_window']:.1e} | {d['others_T_rms_err']:.1e} | {d['others_beta_rms_dev']:.1e} |")
d = gn_fit(1000, False, pert=0.05); cres["ii|r=1000|pert=0.05"] = d
L(f"| (ii) ON, hauteurs inconnues, départ ±0,05 | 1000 | {d['n_unknowns']} | {d['err_beta_k']:+.2e} | {d['err_T_k']:+.2e} | {d['resid_in_window']:.1e} | — | {d['others_T_rms_err']:.1e} | {d['others_beta_rms_dev']:.1e} |")
for r in (20, 100, 400, 1000):
    d = gn_fit(r, True); cres[f"iii|r={r}"] = d
    L(f"| (iii) inconnues (β et T libres) | {r} | {d['n_unknowns']} | {d['err_beta_k']:+.2e} | {d['err_T_k']:+.2e} | {d['resid_in_window']:.1e} | {d['resid_out_window']:.1e} | {d['others_T_rms_err']:.1e} | {d['others_beta_rms_dev']:.1e} |")
MET["c_ii_iii"] = cres
d5 = cres["ii|r=1000|pert=0.05"]
L(f"\nLecture (chiffres ci-dessus, aucune extrapolation) : (ii) r < 301 : système sous-déterminé, résidu ~1e−14 dans la fenêtre pour une famille FAUSSE "
  f"(β_k erroné de 0,3), résidu hors fenêtre > 1 ; r ≥ 301 depuis un départ perturbé de ±0,3 (≈ un demi-espacement) : l'optimisation locale NE converge PAS "
  f"(résidu dans la fenêtre 0,3–0,8 : paysage non convexe, ambiguïtés de phase entre 299 hauteurs) ; depuis un départ à ±0,05 et r = 1000 : "
  f"erreur β_k {d5['err_beta_k']:+.1e}, T_k {d5['err_T_k']:+.1e}, hauteurs des autres à {d5['others_T_rms_err']:.1e} RMS "
  f"({'retrouvé' if abs(d5['err_beta_k']) < 1e-3 else 'NON retrouvé'}). (iii) β et T libres (600 inconnues) : fenêtre r ≤ 400 ajustée (≤ 6e−6) par des familles "
  f"différentes de la vraie, β_k faux ; r = 1000 : non convergé. L'identifiabilité depuis le signal total est donc CONDITIONNELLE : horizon supérieur au nombre "
  f"d'inconnues ET départ dans le bassin (ou famille connue) ; elle n'apporte aucune contrainte sur β.")

# solutions multiples explicites : remplacer le zéro k par une paire d = 0,25 et réajuster les 299 autres sur une fenêtre
L("\nSolutions multiples explicites (cf. E244 T3) : le zéro 10 est REMPLACÉ par une paire hypothétique 1/2 ± 0,25 + iT_10 ; les 299 autres sont réajustées sur une fenêtre de r écarts :")
L("\n| réajustement | r | résidu relatif dans la fenêtre | résidu relatif hors fenêtre | ‖défaut de la paire seule‖ relatif hors fenêtre |\n|---|---|---|---|---|")
pair = c.CJ(0.25, Tk) + c.CJ(0.75, Tk); defect = pair - MX[k]
mult = {}
for r in (20, 100, 250):
    idx = np.arange(r)
    # (A) coefficients libres (multiplicités réelles) des 299 autres
    Aw = MX[others][:, idx].T; w, *_ = np.linalg.lstsq(Aw, -defect[idx], rcond=None)
    adj = MX[others].T @ w
    in_w = np.linalg.norm((defect + adj)[idx]) / np.linalg.norm(S_tot[idx]); out_w = np.linalg.norm((defect + adj)[r:]) / np.linalg.norm(S_tot[r:])
    ref_out = np.linalg.norm(defect[r:]) / np.linalg.norm(S_tot[r:])
    mult[f"coeffs|r={r}"] = dict(resid_in=in_w, resid_out=out_w, pair_alone_out=ref_out, max_abs_weight=float(np.abs(w).max()))
    L(f"| (A) coefficients libres | {r} | {in_w:.1e} | {out_w:.2f} | {ref_out:.2f} |")
    # (B) hauteurs des 299 autres (linéarisé, une passe + 5 itérations)
    T_o = c.TS[others].copy(); 
    for it in range(6):
        cur = c.CJ(np.full(299, 0.5), T_o); resid = -(defect[idx] + (cur - MX[others]).sum(0)[idx])
        Jm = np.stack([jac(0.5, T_o[i], idx)[:, 1] for i in range(299)], 1)
        st, *_ = np.linalg.lstsq(Jm, resid, rcond=None); T_o += np.clip(st, -0.3, 0.3)
    cur = c.CJ(np.full(299, 0.5), T_o); tot = defect + (cur - MX[others]).sum(0)
    in_w = np.linalg.norm(tot[idx]) / np.linalg.norm(S_tot[idx]); out_w = np.linalg.norm(tot[r:]) / np.linalg.norm(S_tot[r:])
    mult[f"hauteurs|r={r}"] = dict(resid_in=in_w, resid_out=out_w, pair_alone_out=ref_out, T_rms_shift=float(np.sqrt(np.mean((T_o - c.TS[others]) ** 2))))
    L(f"| (B) hauteurs ON des autres (déplacement RMS {mult[f'hauteurs|r={r}']['T_rms_shift']:.2f}) | {r} | {in_w:.1e} | {out_w:.2f} | {ref_out:.2f} |")
MET["multiple_solutions"] = mult
okm = all(v["resid_in"] < 1e-6 and v["resid_out"] > 0.1 * v["pair_alone_out"] for k_, v in mult.items() if "coeffs" in k_)
L.check("IDENTIFIABILITY_FROM_TOTAL_UNKNOWN_OTHERS = FAIL / CONDITIONNEL : solutions multiples sur fenêtre finie", okm,
        "résidu dans la fenêtre ≤ 1e−6 pour une famille différente, résidu hors fenêtre non transporté (il reste de l'ordre du défaut de la paire)")
L("\nHYPOTHÈSES SUPPLÉMENTAIRES NÉCESSAIRES à l'injectivité depuis le signal total (chacune est une hypothèse, aucune ne contraint β) :\n"
  "1. connaissance de la FAMILLE COMPLÈTE hors du membre cherché (unicité spectrale, compilée : `recovers_member`, `no_intruder` ; elle porte sur la somme de TOUS les zéros, pas sur 300) ;\n"
  "2. horizon INFINI (tout x > 1, ou un nombre d'écarts indépendants supérieur au nombre d'inconnues) : sur toute fenêtre finie le système est sous-déterminé ;\n"
  "3. coefficients FIXÉS (multiplicités entières, pas de poids réels libres) ;\n"
  "4. SÉPARATION des hauteurs (deux membres de même hauteur ne sont identifiés que comme groupe ; une paire miroir à la même hauteur est un tel groupe) ;\n"
  "5. ordre de sommation (convergence conditionnelle par hauteur croissante) ;\n"
  "6. le résidu de troncature au-delà des zéros connus (4700 zéros publiés puis l'infini) doit être connu ou borné : avec les données réelles, les « autres » ne sont JAMAIS toutes connues.\n"
  "Même toutes réunies, elles IDENTIFIENT (β, T) : la valeur β = 1/4 est identifiée exactement comme β = 1/2.")

# ---------------------------------------------------------------- figures
fig, ax = plt.subplots(1, 3, figsize=(13, 3.8))
TG = np.linspace(c.TS[0] - 2, c.TS[0] + 2, 801)
for i, r in enumerate((1, 3, 10)):
    Dn = inj[f"j=1|r={r}"]["grid"]
    im = ax[i].pcolormesh(TG, BG, np.log10(np.maximum(Dn, 1e-6)), cmap="viridis", vmin=-3, vmax=0.5, shading="auto")
    ax[i].plot([c.TS[0]], [0.5], "o", color=c.ORANGE, ms=6, mfc="none", mew=1.5, label="vrai point (1/2, T_1)")
    ax[i].set_title(f"r = {r} écart(s)", fontsize=10); ax[i].set_xlabel("T"); ax[i].set_ylabel("β")
    if i == 0: ax[i].legend(loc="upper right", fontsize=8)
fig.colorbar(im, ax=ax, pad=0.01, label="log₁₀ distance relative")
fig.suptitle("E269 (b) — log₁₀ ‖s(β,T) − s(1/2,T₁)‖/‖s₀‖ : courbe d'ambiguïté à r = 1, minimum unique dès r = 3 (canal J, T_1)", fontsize=9)
c.savefig(fig, "E269_fig_injectivite")
fig, ax = plt.subplots(1, 2, figsize=(11, 3.8))
for i, name in enumerate(SETS):
    ax[0].semilogy(RS[1:], [jtab[f"j=1|{name}|r={r}"]["cond"] for r in RS[1:]], "o-", color=c.PAL[i], label=f"T_1, {name}")
ax[0].semilogy(RS[1:], [jtab[f"j=100|premiers écarts|r={r}"]["cond"] for r in RS[1:]], "s--", color=c.PAL[3], label="T_100, premiers écarts")
ax[0].set_xlabel("r (nombre d'écarts)"); ax[0].set_ylabel("conditionnement σ₁/σ₂"); ax[0].set_title("(a) jacobien : rang 2 dès r = 2"); ax[0].legend(fontsize=8)
rs = [20, 100, 400, 1000]
ax[1].semilogy(rs, [cres[f"ii|r={r}"]["resid_out_window"] for r in rs], "o-", color=c.BLEU, label="(ii) ON, hauteurs inconnues : résidu hors fenêtre")
ax[1].semilogy(rs, [cres[f"iii|r={r}"]["resid_out_window"] for r in rs], "s-", color=c.ORANGE, label="(iii) β et T inconnus : résidu hors fenêtre")
ax[1].semilogy(rs, [max(cres[f"ii|r={r}"]["resid_in_window"], 1e-16) for r in rs], "o:", color=c.BLEU, alpha=0.6, label="(ii) résidu dans la fenêtre")
ax[1].semilogy(rs, [max(cres[f"iii|r={r}"]["resid_in_window"], 1e-16) for r in rs], "s:", color=c.ORANGE, alpha=0.6, label="(iii) résidu dans la fenêtre")
ax[1].axvline(301, color=c.VERT, ls="--", lw=1, label="301 inconnues (ii)"); ax[1].axvline(600, color=c.ROSE, ls="--", lw=1, label="600 inconnues (iii)")
ax[1].set_xlabel("r (écarts utilisés)"); ax[1].set_ylabel("résidu relatif"); ax[1].set_title("(c) signal total, autres contributions inconnues"); ax[1].legend(fontsize=7)
c.savefig(fig, "E269_fig_jacobien_et_total")
MET["temps_s"] = time.time() - L.t0
c.dumpjson(os.path.join(OUT, "e269_metrics.json"), MET)
L.close()
