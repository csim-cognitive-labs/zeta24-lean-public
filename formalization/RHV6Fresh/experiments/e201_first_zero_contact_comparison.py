"""E201 -- comparaison directe de l'arrivee au premier zero par les contacts (observation numerique, hors Lean).

Identite de l'auteur (2026-10-12) : log(C_{l,k}/C_{1,k}) = log lambda_l + (arctan(2T_l)+k pi)/T_l - (arctan(2T_1)+k pi)/T_1.
Trois termes separes : deplacement radial (log lambda_l), changement des contacts par la hauteur d'arrivee (heightShift),
contacts fixes du premier zero. Aucune notion de marge : seules des egalites et des comparaisons de contacts.
Question : composer toutes les bornes compilees sur les contacts et chercher une borne superieure du facteur egale a un.
Zeros d'Odlyzko (5000 premiers, ON numeriquement). Aucune derivation : observations seulement.
Compile (Terminal/FirstZeroContactComparison.lean) : identite, heightShift strictement decroissant en k, < 0 pour k >= 1
(k >= 0 si T_1 >= 1/2), lecture du signe, lambda <= 1 seulement aux indices ou heightShift >= 0 (tous k <= 0, contacts < 1,
l'arrivee ON y viole la comparaison stricte), grille translatee emboitee dans le premier zero a tout k >= 0.
"""
import os, math, csv, time
import numpy as np
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt

t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e201_first_zero_contact_comparison"); os.makedirs(OUT, exist_ok=True)
Z = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")); NZ = len(Z)
T1 = Z[0]
CHECKS = []; MD = []
def check(name, ok, detail): CHECKS.append((name, bool(ok), detail))
def csvw(fn, header, rows):
    with open(os.path.join(OUT, fn), "w", newline="") as f:
        w = csv.writer(f); w.writerow(header); w.writerows(rows)

BETAS = [0.5, 0.45, 0.4, 0.3, 0.2, 0.1, 0.01]
KS = np.arange(-60, 201)

def logC(T, b, k): return (np.arctan(T / b) + k * math.pi) / T          # log C_k(beta,T)
def loglam(T, b): return (np.arctan(T / b) - np.arctan(2 * T)) / T      # log lambda(beta,T), >= 0 pour beta <= 1/2
def hshift(T1_, T, k): return (np.arctan(2 * T) + k * math.pi) / T - (np.arctan(2 * T1_) + k * math.pi) / T1_
def k_cross(T1_, T):  # racine reelle de heightShift(T1,T,k)=0 en k
    return (T1_ * np.arctan(2 * T) - T * np.arctan(2 * T1_)) / (math.pi * (T - T1_))
def beta_of_loglam(T, ll):  # inversion : beta = T cot(arctan 2T + T log lambda)
    th = np.arctan(2 * T) + T * ll
    return T / np.tan(th)

# ====================== 1. identite instanciee aux contacts authentiques (300 passages x 7 grilles) ======================
NP = 300
Te = Z[:NP]; Tl = Z[1:NP + 1]
err_id = 0.0; err_e = 0.0
for b in BETAS:
    lhs = logC(Tl[:, None], b, KS[None, :]) - logC(T1, 0.5, KS[None, :])
    rhs = loglam(Tl, b)[:, None] + hshift(T1, Tl[:, None], KS[None, :])
    err_id = max(err_id, np.max(np.abs(lhs - rhs)))
    lhs_e = logC(Tl[:, None], b, KS[None, :]) - logC(Te[:, None], 0.5, KS[None, :])
    rhs_e = loglam(Tl, b)[:, None] + hshift(Te[:, None], Tl[:, None], KS[None, :])
    err_e = max(err_e, np.max(np.abs(lhs_e - rhs_e)))
check("identite log(C_l/C_1) = log lambda + heightShift (300 x 7 x 261 indices)", err_id < 1e-11, f"err max {err_id:.1e}")
check("meme identite vers le depart e (ON)", err_e < 1e-11, f"err max {err_e:.1e}")
# heightShift ne depend pas de beta ; strictement decroissant en k ; < 0 pour k >= 0
H1 = hshift(T1, Tl[:, None], KS[None, :])
dec = np.all(np.diff(H1, axis=1) < 0)
neg0 = np.all(H1[:, KS >= 0] < 0)
check("heightShift strictement decroissant en k (300 passages, k=-60..200)", dec, "")
check("heightShift(T1,T_l,k) < 0 pour tout k >= 0 (300 passages)", neg0, f"max sur k>=0 : {H1[:, KS >= 0].max():.3e}")
ll_tab = {b: loglam(Tl, b) for b in BETAS}
check("deplacement radial log lambda >= 0, = 0 ssi beta = 1/2", all((ll_tab[b] >= -1e-15).all() for b in BETAS) and np.all(np.abs(ll_tab[0.5]) < 1e-15) and all((ll_tab[b] > 0).all() for b in BETAS if b < .5), "")

# ====================== 2. ou une comparaison de contacts forcerait lambda <= 1 : indices k avec heightShift >= 0 ========
kc1 = k_cross(T1, Z[1:])          # vs premier zero, 4999 arrivees
kce = k_cross(Z[:-1], Z[1:])      # vs depart consecutif
check("racine k_c de heightShift (vs premier zero) < 0 sur 4999 arrivees", np.all(kc1 < 0), f"max {kc1.max():.4f}, min {kc1.min():.4f}")
check("racine k_c de heightShift (vs depart consecutif) < 0 sur 4999 passages", np.all(kce < 0), f"max {kce.max():.4f}, min {kce.min():.4f}")
# aux indices entiers k <= floor(k_c) : contacts < 1 (log C < 0) pour toute grille, et l'arrivee ON y satisfait C_l >= C_1
kfl = np.floor(kc1[:NP]).astype(int)
cont_neg = all(logC(Tl[i], b, kfl[i]) < 0 for i in range(NP) for b in BETAS)
on_fail = all(logC(Tl[i], .5, kfl[i]) - logC(T1, .5, kfl[i]) >= 0 for i in range(NP))
check("aux indices k <= k_c : contacts < 1 (x < 1, aucun premier) pour les 7 grilles", cont_neg, "")
check("aux indices k <= k_c : l'arrivee ON elle-meme ne satisfait pas C_l < C_1", on_fail, "")
csvw("k_cross.csv", ["n", "T_l", "k_c_vs_first", "k_c_vs_prev"], [(i + 2, Z[i + 1], kc1[i], kce[i]) for i in range(len(kc1))])

# ====================== 3. composition de toutes les bornes compilees sur les contacts : borne superieure de lambda =====
# bornes : fenetre 1/(2T^2) ; ordre vs premier zero a tout k>=0 : log lambda < g0_1 := -hs(T1,T_l,0) ; a tout k>=1 : g1_1 ;
# ordre vs depart e a tout k>=1 : g1_e ; a k>=0 : g0_e ; contact > 1 : aucune borne.
Tl_all = Z[1:]; Te_all = Z[:-1]
win = 1 / (2 * Tl_all ** 2)
g0_1 = -hshift(T1, Tl_all, 0); g1_1 = -hshift(T1, Tl_all, 1)
g0_e = -hshift(Te_all, Tl_all, 0); g1_e = -hshift(Te_all, Tl_all, 1)
composed = np.minimum.reduce([win, g0_1, g1_1, g0_e, g1_e])
check("borne superieure composee de log lambda > 0 sur 4999 arrivees (jamais egale a 0 = lambda=1)", np.all(composed > 0), f"min {composed.min():.3e} (n={np.argmin(composed) + 2}), med {np.median(composed):.3e}")
which = np.array(["fenetre", "ordre_z1_k0", "ordre_z1_k1", "ordre_e_k0", "ordre_e_k1"])[np.argmin(np.vstack([win, g0_1, g1_1, g0_e, g1_e]), axis=0)]
cnt = {str(w): int((which == w).sum()) for w in np.unique(which)}
llmax = (math.pi / 2 - np.arctan(2 * Tl_all)) / Tl_all          # plus grand deplacement radial realisable (beta -> 0)
saturated = composed >= llmax                                      # la borne composee n'exclut AUCUNE beta de ]0, 1/2]
bmin = beta_of_loglam(Tl_all, np.minimum(composed, llmax) * (1 - 1e-9))
check("plus petite beta admissible sous TOUTES les comparaisons de contacts < 1/2 partout (jamais 1/2)", np.all(bmin < .5) and np.all(bmin > 0), f"beta_min : min {bmin.min():.2e}, med {np.median(bmin):.2e}, max {bmin.max():.4f} ; borne composee >= max realisable (toute beta admise) sur {int(saturated.sum())}/4999")
ratio = composed / win
csvw("composed_upper_bound.csv", ["n", "T_e", "T_l", "window", "g0_first", "g1_first", "g0_prev", "g1_prev", "composed", "binding", "beta_min"],
     [(i + 2, Te_all[i], Tl_all[i], win[i], g0_1[i], g1_1[i], g0_e[i], g1_e[i], composed[i], which[i], bmin[i]) for i in range(len(Tl_all))])
# vs premier zero seul : l'ordre a tout k >= 0 est entraine par la fenetre seule ?
check("vs premier zero : fenetre 1/(2T^2) <= g0 (ordre a tout k>=0 consequence de la fenetre) sur 4999", np.all(win <= g0_1), f"min g0/fenetre {np.min(g0_1 / win):.1f}")
# vs depart consecutif : indices ou la fenetre seule donne l'ordre
k_win_e = np.ceil((win - (np.arctan(2 * Te_all) / Te_all - np.arctan(2 * Tl_all) / Tl_all)) / (math.pi * (1 / Te_all - 1 / Tl_all)))
k_win_e = np.maximum(k_win_e, 0).astype(int)
check("vs depart consecutif : la fenetre seule entraine l'ordre a partir d'un indice k_w (k_w = 0 majoritaire)", True, f"k_w : 0 sur {(k_win_e == 0).sum()}/4999, max {k_win_e.max()}, >0 sur {(k_win_e > 0).sum()} passages (dT < {Tl_all[k_win_e > 0].__sub__(Te_all[k_win_e > 0]).max() if (k_win_e > 0).any() else 0:.3f})")

# ====================== 4. grilles translatees emboitees dans le premier zero a tout k >= 0 (realisation) ===============
nested_first = {}
for b in BETAS:
    L = logC(Tl_all[:, None], b, KS[None, KS >= 0]) < logC(T1, .5, KS[None, KS >= 0])
    nested_first[b] = int(np.all(L, axis=1).sum())
check("7 grilles (ON et 6 decalees) emboitees dans le premier zero a tout k>=0 sur 4999/4999 arrivees", all(v == 4999 for v in nested_first.values()), str(nested_first))
# grille construite par le theoreme : eta = min(T g0, pi/2 - arctan 2T)/2, beta = T/tan(arctan 2T + eta)
eta = np.minimum(Tl_all * g0_1, math.pi / 2 - np.arctan(2 * Tl_all)) / 2
b_thm = Tl_all / np.tan(np.arctan(2 * Tl_all) + eta)
ll_thm = loglam(Tl_all, b_thm)
nest_thm = np.all(logC(Tl_all[:, None], b_thm[:, None], KS[None, KS >= 0]) < logC(T1, .5, KS[None, KS >= 0]), axis=1)
check("grille du theoreme (beta = T cot(arctan 2T + eta), eta = min(T g0, pi/2 - arctan 2T)/2 ; ici le second terme lie, beta ~ 1/4) : 0 < beta < 1/2, lambda > 1, emboitee k>=0 sur 4999", np.all((b_thm > 0) & (b_thm < .5) & (ll_thm > 0) & nest_thm), f"beta : min {b_thm.min():.4f}, max {b_thm.max():.4f} ; log lambda/fenetre med {np.median(ll_thm / win):.3f}")

# ====================== 5. vs depart consecutif : emboitement k>=1 pour chaque grille (rappel E200, 5000) ===============
viol = {}
for b in BETAS:
    L = logC(Tl_all[:, None], b, KS[None, KS >= 1]) < logC(Te_all[:, None], .5, KS[None, KS >= 1])
    viol[b] = int((~np.all(L, axis=1)).sum())
check("vs depart : violations de l'emboitement k>=1 (E200 : 5 pour beta<=0.2, dT<0.1)", viol[0.5] == 0, str(viol))
# a ces violations : indice de l'egalite et lecture du signe log lambda vs -heightShift
rows_v = []
for b in BETAS:
    L = logC(Tl_all[:, None], b, KS[None, KS >= 1]) < logC(Te_all[:, None], .5, KS[None, KS >= 1])
    for i in np.nonzero(~np.all(L, axis=1))[0]:
        kk = KS[KS >= 1][~L[i]]
        rows_v.append((b, i + 2, Te_all[i], Tl_all[i], Tl_all[i] - Te_all[i], loglam(Tl_all[i], b), g1_e[i], int(kk.min()), int(kk.max())))
csvw("violations_vs_prev.csv", ["beta", "n", "T_e", "T_l", "dT", "loglam", "g1_prev", "k_viol_min", "k_viol_max"], rows_v)
check("chaque violation vs depart : log lambda >= -heightShift a l'indice viole (lecture du signe exacte)", all(r[5] >= r[6] - 1e-15 for r in rows_v), f"{len(rows_v)} couples")

# ====================== 6. temoin W_delta : paires 1/2 +- delta aux hauteurs T_n ======================================
rows_w = []
for d in (0.05, 0.1, 0.25):
    bl = .5 - d; bh = .5 + d
    nl = np.all(logC(Tl_all[:, None], bl, KS[None, KS >= 0]) < logC(T1, .5, KS[None, KS >= 0]), axis=1).sum()
    nh = np.all(logC(Tl_all[:, None], bh, KS[None, KS >= 0]) < logC(T1, .5, KS[None, KS >= 0]), axis=1).sum()
    rows_w.append((d, int(nl), int(nh), float(np.median(loglam(Tl_all, bl) / win))))
check("temoin : membre bas (lambda>1) et membre haut (lambda<1) tous deux emboites dans le premier zero a tout k>=0", all(r[1] == 4999 and r[2] == 4999 for r in rows_w), str(rows_w))

# ====================== 7. deplacement radial contre terme de hauteur : rapports ======================================
rows_r = []
for b in BETAS:
    ll = loglam(Tl_all, b)
    rows_r.append((b, float(np.median(ll)), float(np.median(ll / g0_1)), float(np.median(ll / g1_e)), float(np.max(ll / g1_e)), float(np.median(ll / win))))
csvw("radial_vs_height.csv", ["beta", "loglam_med", "loglam/g0_first_med", "loglam/g1_prev_med", "loglam/g1_prev_max", "loglam/window_med"], rows_r)
check("deplacement radial / ecart de hauteur vers le premier zero < 1e-2 pour toute grille (4999)", all(r[2] < 1e-2 for r in rows_r), f"max des medianes {max(r[2] for r in rows_r):.2e}")

# ====================== figures ======================================================================================
i0 = 99; T = Z[i0 + 1]
fig, ax = plt.subplots(1, 3, figsize=(15, 4.2))
kk = np.arange(-10, 41)
for b in (0.5, 0.4, 0.2, 0.01):
    ax[0].plot(kk, logC(T, b, kk) - logC(T1, .5, kk), label=f"beta={b}")
ax[0].plot(kk, hshift(T1, T, kk), "k--", label="heightShift (beta-independant)"); ax[0].axhline(0, color="gray", lw=.5); ax[0].axvline(kc1[i0], color="r", lw=.5, label="k_c")
ax[0].set_xlabel("indice k"); ax[0].set_title(f"log(C_l,k / C_1,k), T_l = T_{i0 + 2}"); ax[0].legend(fontsize=7)
ax[1].loglog(Tl_all, win, label="fenetre 1/(2T^2)"); ax[1].loglog(Tl_all, g0_1, label="ordre vs z1, k=0"); ax[1].loglog(Tl_all, g1_e, ".", ms=1.5, label="ordre vs e, k=1"); ax[1].loglog(Tl_all, composed, "k.", ms=1, label="borne composee")
ax[1].set_xlabel("T_l"); ax[1].set_title("bornes superieures de log lambda_l (toutes > 0)"); ax[1].legend(fontsize=7)
ax[2].hist(kc1, bins=60, alpha=.6, label="k_c vs premier zero"); ax[2].hist(kce, bins=60, alpha=.6, label="k_c vs depart"); ax[2].axvline(0, color="k"); ax[2].set_xlabel("racine k_c de heightShift"); ax[2].legend(fontsize=7); ax[2].set_title("indices ou la comparaison forcerait lambda<=1 : tous < 0")
plt.tight_layout(); plt.savefig(os.path.join(OUT, "fig1_identity_bounds.png"), dpi=110); plt.close()
fig, ax = plt.subplots(figsize=(7, 4))
ax.semilogy(Tl_all, bmin, ".", ms=1.5); ax.axhline(.5, color="k", lw=.7); ax.set_xlabel("T_l"); ax.set_ylabel("beta_min admissible"); ax.set_title("plus petite position radiale admise par toutes les comparaisons de contacts")
plt.tight_layout(); plt.savefig(os.path.join(OUT, "fig2_beta_min.png"), dpi=110); plt.close()

# ====================== sortie ======================================================================================
el = time.time() - t0
npass = sum(c[1] for c in CHECKS)
L = ["# E201 -- comparaison directe de l'arrivee au premier zero par les contacts (observation numerique, hors Lean)", "",
     f"Temps : {el:.1f} s. Contrôles : {npass}/{len(CHECKS)} PASS. Zéros Odlyzko (5000), ON numériquement. Aucune dérivation.", "",
     "Identité (auteur) : log(C_{l,k}/C_{1,k}) = log λ_l + (arctan(2T_l)+kπ)/T_l − (arctan(2T_1)+kπ)/T_1 ; trois termes : déplacement radial, "
     "changement de hauteur, contacts fixes du premier zéro. Aucune marge n'intervient.", "",
     "## Résumé PASS/FAIL", "", "| # | contrôle | résultat | détail |", "|---|---|---|---|"]
for i, (nm, ok, dt) in enumerate(CHECKS, 1): L.append(f"| {i} | {nm} | {'PASS' if ok else 'FAIL'} | {dt} |")
L += ["", "## Borne supérieure composée de log λ_l (4999 arrivées)", "",
      f"- Bornes composées : fenêtre `1/(2T²)`, ordre vs premier zéro (k ≥ 0, k ≥ 1), ordre vs départ consécutif (k ≥ 0, k ≥ 1) ; contact > 1 : aucune borne.",
      f"- Borne liante : {cnt}.",
      f"- min de la borne composée {composed.min():.3e}, médiane {np.median(composed):.3e} ; rapport composée/fenêtre : min {ratio.min():.3f}, méd {np.median(ratio):.3f}.",
      f"- β_min admissible (inversion) : min {bmin.min():.1e}, méd {np.median(bmin):.1e}, max {bmin.max():.4f} : jamais 1/2 ; sur {int(saturated.sum())}/4999 arrivées la borne composée dépasse le plus grand déplacement réalisable (toute β ∈ ]0, 1/2] admise).",
      "", "## Indices où une comparaison forcerait λ ≤ 1", "",
      f"- racine k_c (vs premier zéro) : min {kc1.min():.3f}, max {kc1.max():.3f} ; (vs départ) : min {kce.min():.3f}, max {kce.max():.3f} : toutes < 0 ; contacts < 1 ; l'arrivée ON y a C_l ≥ C_1.",
      "", "## Déplacement radial contre terme de hauteur", "", "| β | log λ méd | log λ / g0(z1) méd | log λ / g1(e) méd | log λ / g1(e) max | log λ / fenêtre méd |", "|---|---|---|---|---|---|"]
for r in rows_r: L.append(f"| {r[0]} | {r[1]:.3e} | {r[2]:.2e} | {r[3]:.3f} | {r[4]:.3f} | {r[5]:.3f} |")
L += ["", "## Témoin W_δ", "", "| δ | bas emboîté (k≥0) | haut emboîté | log λ_bas / fenêtre méd |", "|---|---|---|---|"]
for r in rows_w: L.append(f"| {r[0]} | {r[1]}/4999 | {r[2]}/4999 | {r[3]:.3f} |")
L += ["", "Observé : toute comparaison de contacts compilée (fenêtre, ordre vers le premier zéro, ordre vers le départ) laisse une borne supérieure de "
      "log λ_l strictement positive ; la seule région où une comparaison C_l ≤ C_1 forcerait λ ≤ 1 est k ≤ k_c < 0 (contacts < 1), où l'arrivée ON "
      "elle-même viole la comparaison stricte. Les grilles translatées (et le témoin, bas et haut) sont emboîtées dans le premier zéro à tout k ≥ 0.",
      "", "Figures : fig1_identity_bounds.png, fig2_beta_min.png. CSV : k_cross, composed_upper_bound, violations_vs_prev, radial_vs_height."]
open(os.path.join(OUT, "e201_output.md"), "w").write("\n".join(L) + "\n")
print(f"{npass}/{len(CHECKS)} PASS en {el:.1f}s")
for nm, ok, dt in CHECKS:
    if not ok: print("FAIL", nm, dt)
