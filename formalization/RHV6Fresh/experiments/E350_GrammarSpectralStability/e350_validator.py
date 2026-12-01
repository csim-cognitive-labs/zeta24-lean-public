#!/usr/bin/env python3
"""E350 — VALIDATION A POSTERIORI (après gel des producteurs) : les zéros publiés (Odlyzko, 5000) sont lus ICI SEULEMENT.
1. non-circularité statique des producteurs ; 2. fréquences retrouvées contre hauteurs publiées ; 3. β̂ contre un demi
(valeur certifiée dans Lean pour les trois premiers zéros, publiée au-delà) ; 4. DÉCOMPOSITION de la projection
P_T^arith = P^cible + P^autres(5000 zéros publiés, β = 1/2 de référence) + P^conjugué + résidu(queue + numérique) par horizon
et par fenêtre, et influence de chaque composante sur β̂ ; 5. réponses chiffrées à l'axe E ; 6. figures."""
import os, sys, json, math
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import e350_common as C
HERE = os.path.dirname(os.path.abspath(__file__))
TS = np.loadtxt(os.path.join(os.path.dirname(HERE), "data", "odlyzko_zeros1_first5000.txt"))
A = json.load(open(os.path.join(HERE, "data", "e350_axisA_results.json")))
LOG = []; RES = {"PASS": 0, "FAIL": 0, "MESURE": 0}


def check(label, cond, detail=""):
    RES["PASS" if cond else "FAIL"] += 1; s = f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}"; LOG.append(s); print(s)


def note(label, detail):
    RES["MESURE"] += 1; s = f"- {label} : MESURE — {detail}"; LOG.append(s); print(s)


for f in ["e350_common.py", "e350_axisA_projections.py", "e350_axisBC_grammar_windows.py"]:
    src = open(os.path.join(HERE, f)).read()
    hits = [m for m in ("odlyzko", "zeros1", "loadtxt", "14.13", "21.02", "N(15", "N(22", "N(28") if m in src]
    check(f"non_circularite_{f}", not hits, "aucune référence aux zéros publiés" if not hits else "motifs : " + ", ".join(hits))

# ---- fréquences et β par horizon (estimateur principal)
rows = []
for h in A["horizons"]:
    ms = h["modes"]; matched = []
    for m in ms:
        j = int(np.argmin(np.abs(TS - m["T"]))); matched.append((m["T"], j + 1, float(TS[j]), abs(TS[j] - m["T"]), m["beta_env"], m["beta_trans"], m["contrast"], m["cost_reduction"]))
    nid = sum(1 for x in matched if x[3] < 0.05)
    # modes distincts identifiés (indices publiés distincts)
    ids = sorted(set(x[1] for x in matched if x[3] < 0.05))
    rows.append((h["ngaps"], nid, ids, matched))
    note(f"horizon_{h['ngaps']}", f"{nid}/{len(ms)} modes à < 0,05 d'une hauteur publiée, rangs {ids} ; " + " ; ".join(
        f"T̂={x[0]:.3f}→z{x[1]} |Δ|={x[3]:.3f} β̂_env={x[4]:.4f} β̂_tr={x[5]:.4f}" for x in matched[:8]))
best = rows[-1]
check("vingt_mille_ecarts_huit_frequences", best[1] >= 7 and len(best[2]) >= 7, f"{best[1]} modes identifiés, {len(best[2])} hauteurs distinctes : {best[2]}")
err5000 = [abs(x[4] - 0.5) for x in [r for r in rows if r[0] == 5000][0][3] if x[3] < 0.05]
err20000 = [abs(x[4] - 0.5) for x in best[3] if x[3] < 0.05]
note("ecart_beta_env_a_un_demi", f"5000 écarts : " + ", ".join(f"{e:.4f}" for e in err5000) + " | 20000 écarts : " + ", ".join(f"{e:.4f}" for e in err20000))
check("beta_env_modes_identifies_20000", max(err20000) < 0.03, f"max |β̂_env − 1/2| = {max(err20000):.4f} sur les modes identifiés (mesure finie, pas une preuve)")

# ---- variantes : quadrature × fenêtre × borne basse (explication de E349)
note("variantes", " | ".join(f"{v['ngaps']} {v['quad']} {v['taper']} lo={v['lo']:.1f}: T̂₁={v['modes'][0]['T']:.4f} β̂₁={v['modes'][0]['beta_env']:.4f}, "
                             f"n_id={sum(1 for m in v['modes'] if np.min(np.abs(TS - m['T'])) < 0.05)}/{len(v['modes'])}" for v in A["variants"]))

# ---- décomposition P_T^arith = cible + autres + conjugué + résidu (horizon 20000, fenêtres translatées du mode 1)
CH = C.Channels(20000)
lo = math.log(50); P, u, du, R, g = CH.samples("zeta", 20000); hi = float(u[-1])
ud, gd = C.dense(CH, "zeta", lo, hi, 1e-3)
rho = 0.5 + 1j * TS[:5000]
def mode_c(rho, u):                       # contribution normalisée COMPLEXE d'un zéro et de son conjugué : −(e^{ρu}/(ρ(ρ+1)) + c.c.) e^{-u/2}
    return -np.exp((rho - 0.5) * u) / (rho * (rho + 1))
def comp(T, U, L, taper):
    """composantes de P_T(U,L) : arith, cible (terme e^{+iT1 u} du zéro 1), conjugué (terme e^{−iT1 u} du zéro 1), autres (4999 zéros publiés, deux termes), résidu."""
    idx, w = C.trap_weights(ud, U, U + L, taper); uu = ud[idx]; e = np.exp(-1j * T * uu) * w
    arith = np.sum(gd[idx] * e)
    tgt = np.sum(mode_c(rho[0], uu) * e); conj = np.sum(np.conj(mode_c(rho[0], uu)) * e)
    oth = 0j
    for a in range(1, 5000, 500):
        blk = mode_c(rho[a:a + 500, None], uu[None, :]); oth += np.sum((blk + np.conj(blk)) * e[None, :])
    return dict(arith=arith, target=tgt, conj=conj, others=oth, residual=arith - tgt - conj - oth)
T1 = A["horizons"][-1]["modes"][0]["T"]
DEC = {}
for taper in ["rect", "hann"]:
    for L in [math.pi / T1, 8 * math.pi / T1, 1.0, 2.0, (hi - lo) / 2]:
        U = lo; cs = []
        while U + 2 * L <= hi + 1e-9:
            c0 = comp(T1, U, L, taper); c1 = comp(T1, U + L, L, taper)
            b_arith = 0.5 + math.log(abs(c1["arith"]) / abs(c0["arith"])) / L
            b_tgt = 0.5 + math.log(abs(c1["target"]) / abs(c0["target"])) / L
            # influence de chaque composante : β̂ lu sur cible + composante
            infl = {k: 0.5 + math.log(abs(c1["target"] + c1[k]) / abs(c0["target"] + c0[k])) / L - b_tgt for k in ["conj", "others", "residual"]}
            cs.append(dict(U=U, b_arith=b_arith, b_target=b_tgt, frac={k: abs(c0[k]) / abs(c0["target"]) for k in ["conj", "others", "residual"]}, infl=infl))
            U += L
        key = f"{taper} L={L:.3f}"
        DEC[key] = dict(n=len(cs), margin_median=float(np.median([abs(c["b_arith"] - 0.5) for c in cs])),
                        target_margin=float(np.median([abs(c["b_target"] - 0.5) for c in cs])),
                        frac_median={k: float(np.median([c["frac"][k] for c in cs])) for k in ["conj", "others", "residual"]},
                        infl_median_abs={k: float(np.median([abs(c["infl"][k]) for c in cs])) for k in ["conj", "others", "residual"]})
        d = DEC[key]
        note(f"decomposition_{key}", f"n={d['n']} ; marge méd |β̂−1/2| arith {d['margin_median']:.4f} (cible seule {d['target_margin']:.1e}) ; "
             f"|composante|/|cible| méd : conj {d['frac_median']['conj']:.3f}, autres {d['frac_median']['others']:.3f}, résidu {d['frac_median']['residual']:.3f} ; "
             f"influence méd sur β̂ : conj {d['infl_median_abs']['conj']:.4f}, autres {d['infl_median_abs']['others']:.4f}, résidu {d['infl_median_abs']['residual']:.4f}")
json.dump(DEC, open(os.path.join(HERE, "data", "e350_decomposition.json"), "w"), indent=1)

# ---- lignes de base contre K : loi analytique ? marge ∝ interférence/cible ∝ 1/K (fuite spectrale d'une sinusoïde voisine sur une fenêtre de longueur K demi-tours)
for b in A["baselines"][:3]:
    Ks = [r["K"] for r in b["rows"]]; ms = [r["margin_median"] for r in b["rows"]]
    if len(Ks) >= 3:
        sl = np.polyfit(np.log(Ks), np.log(np.maximum(ms, 1e-12)), 1)[0]
        note(f"loi_en_K_T={b['T']:.2f}", "marge méd contre K : " + ", ".join(f"K={K}: {m:.4f}" for K, m in zip(Ks, ms)) + f" ; pente log-log {sl:.2f} (−1 = loi en 1/K)")
# ---- fenêtres disjointes
for d in A["disjoint"][:2]:
    for Lw in [1.0, 2.0, 3.0]:
        bs = [r["beta"] for r in d["rows"] if r["L"] == Lw]
        note(f"disjoint_T={d['T']:.2f}_L={Lw}", f"β̂ sur {len(bs)} fenêtres disjointes : méd {np.median(bs):.4f}, étendue [{min(bs):.3f}, {max(bs):.3f}]")
# ---- témoin
W = A["witness"]["modes"]
note("temoin", "modes (T̂, β̂_env) : " + ", ".join(f"({m['T']:.3f}, {m['beta_env']:.3f})" for m in W) + " ; attendu : membres hauts 0,6 / bas 0,4 par fréquence")
check("temoin_detecte_hors_ligne", any(abs(m["beta_env"] - 0.5) > 0.05 for m in W[:3]), "au moins un des trois premiers modes du témoin lu loin d'un demi")

# ---- figures
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
CAT = ["#1f5fa8", "#d1742a", "#3f8f5a", "#8e4fb4", "#b5333d", "#5c6670", "#c9a227", "#2a9d8f"]
fig, ax = plt.subplots(2, 2, figsize=(13, 9))
# (a) spectre |P_T| sur l'horizon 20000 (dense, Hann) et hauteurs publiées
Tg = np.arange(10, 60, 0.01); sp = np.abs(C.projection_scan(gd, ud, Tg, lo, hi, "hann"))
ax[0, 0].plot(Tg, sp, lw=0.8, color=CAT[0], label="|P_T(log 50, log p_20001)|, Hann")
for t in TS[TS < 60]: ax[0, 0].axvline(t, color="#bbb", lw=0.5)
ax[0, 0].set_xlabel("T"); ax[0, 0].set_ylabel("|P_T|"); ax[0, 0].set_title("spectre de projection du signal des premiers (hauteurs publiées en gris)", fontsize=9); ax[0, 0].legend(fontsize=7)
# (b) β̂_env par horizon pour les 5 premiers modes identifiés
for k in range(5):
    xs = []; ys = []
    for ng, nid, ids, matched in rows:
        for x in matched:
            if x[3] < 0.05 and x[1] == k + 1: xs.append(ng); ys.append(x[4]); break
    ax[0, 1].plot(xs, ys, "o-", ms=3, lw=0.9, color=CAT[k], label=f"zéro {k + 1}")
ax[0, 1].axhline(0.5, color="#888", ls="--", lw=0.8); ax[0, 1].set_xscale("log"); ax[0, 1].set_xlabel("nombre d'écarts premiers (horizon)"); ax[0, 1].set_ylabel("β̂_env")
ax[0, 1].set_title("position radiale lue depuis les seuls premiers, par horizon", fontsize=9); ax[0, 1].legend(fontsize=7)
# (c) marge contre K (lignes de base)
for i, b in enumerate(A["baselines"][:4]):
    ax[1, 0].plot([r["K"] for r in b["rows"]], [r["margin_median"] for r in b["rows"]], "o-", ms=3, lw=0.9, color=CAT[i], label=f"T̂={b['T']:.2f}")
Ks = np.array([1, 256]); ax[1, 0].plot(Ks, 0.3 / Ks, ls=":", color="#888", label="∝ 1/K")
ax[1, 0].set_xscale("log"); ax[1, 0].set_yscale("log"); ax[1, 0].set_xlabel("K demi-tours (L = H)"); ax[1, 0].set_ylabel("marge médiane |β̂ − 1/2|"); ax[1, 0].set_title("marge contre la longueur de fenêtre", fontsize=9); ax[1, 0].legend(fontsize=7)
# (d) décomposition : fractions et influence, fenêtre de Hann
keys = [k for k in DEC if k.startswith("hann")]
xs = np.arange(len(keys)); w = 0.25
for j, comp_ in enumerate(["conj", "others", "residual"]):
    ax[1, 1].bar(xs + (j - 1) * w, [DEC[k]["infl_median_abs"][comp_] for k in keys], width=w, color=CAT[j], label=f"influence de « {comp_} » sur β̂")
ax[1, 1].set_xticks(xs); ax[1, 1].set_xticklabels([k.replace("hann ", "") for k in keys], fontsize=7); ax[1, 1].set_yscale("log"); ax[1, 1].set_ylabel("|Δβ̂| médian")
ax[1, 1].set_title("influence de chaque composante de P_T sur β̂ (zéros publiés, validation seule)", fontsize=9); ax[1, 1].legend(fontsize=7)
plt.tight_layout(); plt.savefig(os.path.join(HERE, "figures", "e350_A_spectral_projections.png"), dpi=140); plt.close()
# figure 2 : contributions exactes et projections sur plusieurs fenêtres, sans normalisation variable
fig, ax = plt.subplots(2, 1, figsize=(13, 7))
m = (ud > 6) & (ud < 9)
ax[0].plot(ud[m], gd[m], lw=0.6, color="#5c6670", label="g(u) = R(e^u) e^{−u/2} (premiers seuls)")
ax[0].plot(ud[m], 2 * np.real(mode_c(rho[0], ud[m])), lw=0.9, color=CAT[0], label="contribution exacte du zéro 1 (β = 1/2 de référence)")
ax[0].plot(ud[m], 2 * np.real(mode_c(rho[0], ud[m]) + mode_c(rho[1], ud[m]) + mode_c(rho[2], ud[m])), lw=0.9, color=CAT[1], label="zéros 1+2+3")
ax[0].set_xlabel("u = log x"); ax[0].set_ylabel("amplitude (échelle fixe e^{−u/2})"); ax[0].legend(fontsize=7); ax[0].set_title("signal exact et contributions, fenêtre 6 < u < 9", fontsize=9)
Us = np.arange(lo, hi - 1.0, 0.25)
for i, T in enumerate([A["horizons"][-1]["modes"][k]["T"] for k in range(3)]):
    ax[1].plot(Us + 0.5, [abs(C.projection(gd, ud, T, U, U + 1.0, "hann")) for U in Us], lw=0.9, color=CAT[i], label=f"|P_T(U, 1)|, T̂={T:.3f}")
ax[1].set_xlabel("centre de la fenêtre (u)"); ax[1].set_ylabel("|P_T(U, L=1)|"); ax[1].set_yscale("log"); ax[1].legend(fontsize=7)
ax[1].set_title("projections glissantes : une enveloppe plate ⟺ β = 1/2 (identité de translation), fluctuations = interférence", fontsize=9)
plt.tight_layout(); plt.savefig(os.path.join(HERE, "figures", "e350_A_windows_projections.png"), dpi=140); plt.close()
open(os.path.join(HERE, "data", "e350_validation.md"), "w").write("# E350 — validation a posteriori (zéros publiés lus ici seulement)\n\n" + "\n".join(LOG) + f"\n\nPASS {RES['PASS']} / FAIL {RES['FAIL']} / MESURE {RES['MESURE']}\n")
print(RES)
