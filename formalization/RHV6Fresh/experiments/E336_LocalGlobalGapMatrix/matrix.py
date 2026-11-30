"""E336 - P1 (identite distributionnelle) et P2 (matrice locale d_{j,n} sur I1..I5).

Contributions BRUTES, jamais normalisees :
  d_{j,n} = -2 int_{p_n}^{p_{n+1}} x^{beta_j-1} cos(T_j log x)/log x dx = b_j(p_{n+1}) - b_j(p_n),
  b_j(x) = -2 Re Ei(rho_j log x).
Canal J : J0 au demi-saut, w(n) = Lambda(n)/log n, F = li - log 2 + int_x^inf dt/(t(t^2-1)log t),
D_n = Delta(J0 - F) sur [p_n, p_{n+1}].
"""
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

from common_e336 import (log, check, save_checks, save_csv, save_json, reference_modes, e334_modes, sub,
                         b_matrix, density_u, atoms, C_field, J0_right, F_increment, J0_at, background_b,
                         gl_nodes, taylor_transform, Ei_c, FIG)

NLIST = [1, 3, 10, 100, 1000, 5000]
REF = reference_modes(5000)
M34 = e334_modes()
SUMMARY = {}

# ===========================================================================
# P1 : identite distributionnelle
#   <A, phi> = -1/2 sum_n Lambda(n) n^{-1/2} phi(log n) + 1/2 int b(u) phi(u) du
#            = sum_{T>0} int e^{(beta-1/2)u} cos(T u) phi(u) du   (une paire conjuguee = un cosinus)
# ===========================================================================
log("P1 : identite distributionnelle")
_, nA, lpA, kA = atoms(1e7)
uA = np.log(nA)


def bump(a, b, mod=False):
    def f(u):
        u = np.asarray(u, dtype=float)
        t = (2 * u - a - b) / (b - a)
        out = np.zeros_like(u)
        m = np.abs(t) < 1
        out[m] = np.exp(-1.0 / (1 - t[m] ** 2))
        if mod:
            out = out * (1 + 0.5 * np.sin(3 * u))
        return out
    return f


TESTS = [("bosse[0.5;2.6]", 0.5, 2.6, False), ("bosse[1.5;4.5]", 1.5, 4.5, False),
         ("bosse[3;7]", 3.0, 7.0, False), ("bosse_modulee[1;5]", 1.0, 5.0, True)]
Tmax = REF["T"].max()

P1_rows, P1_fals = [], []
p1_err = {}
for name, a, b, mod in TESTS:
    phi = bump(a, b, mod)
    # quadrature fine : panneaux de largeur <= 1/Tmax, 10 noeuds
    npan = int(np.ceil((b - a) * Tmax / 1.0))
    nd, wt = gl_nodes(np.linspace(a, b, npan + 1)[:-1], np.linspace(a, b, npan + 1)[1:], 10)
    nd, wt = nd.ravel(), wt.ravel()
    ph = phi(nd)
    sel = (uA > a) & (uA < b)
    atom_term = -0.5 * np.sum(lpA[sel] * nA[sel] ** -0.5 * phi(uA[sel]))
    bg_term = 0.5 * np.sum(background_b(nd) * ph * wt)
    lhs = atom_term + bg_term
    # cote spectral, reference : sum_j int cos(T_j u) phi du = Re sum_j sum_nodes w phi e^{-i T u}
    Fj = taylor_transform(nd, wt * ph, REF["T"]).real
    cum = np.cumsum(Fj)
    p1_err[name] = {}
    for N in NLIST:
        e = lhs - cum[N - 1]
        p1_err[name][N] = abs(e)
        P1_rows.append((name, "reference", N, atom_term, bg_term, lhs, cum[N - 1], e))
    # modes E334 (beta = 1/2 + d, m, psi)
    s34 = 0.0
    for T, be, m, ps in zip(M34["T"], M34["beta"], M34["m"], M34["psi"]):
        s34 += np.sum((m * np.exp(1j * ps) * np.exp((be - 0.5 + 1j * T) * nd)).real * ph * wt)
    p1_err[name]["E334"] = abs(lhs - s34)
    P1_rows.append((name, "E334(106)", 106, atom_term, bg_term, lhs, s34, lhs - s34))
    p1_err[name]["ref106"] = abs(lhs - cum[105])
    P1_rows.append((name, "reference", 106, atom_term, bg_term, lhs, cum[105], lhs - cum[105]))
    spec = cum[-1]
    # falsifications
    fals = {
        "signe +1/2 sur les atomes": (-atom_term + bg_term) - spec,
        "jacobien e^u applique aux atomes": (-0.5 * np.sum(lpA[sel] * nA[sel] ** 0.5 * phi(uA[sel])) + bg_term) - spec,
        "densite du fond sans jacobien (b e^{-u})": (atom_term + 0.5 * np.sum(background_b(nd) * np.exp(-nd) * ph * wt)) - spec,
        "facteur 2 cote spectral (conjugues comptes deux fois)": lhs - 2 * spec,
        "normalisation e^{+u/2} cote premier seul": (-0.5 * np.sum(lpA[sel] * nA[sel] ** 0.5 * phi(uA[sel]))
                                                    + 0.5 * np.sum(background_b(nd) * np.exp(nd) * ph * wt)) - spec,
    }
    # controle : la normalisation e^{+u/2} appliquee aux DEUX cotes reste une identite (phi -> phi e^u)
    spec_plus = np.sum(taylor_transform(nd, wt * ph * np.exp(nd), REF["T"]).real)
    lhs_plus = (-0.5 * np.sum(lpA[sel] * nA[sel] ** 0.5 * phi(uA[sel]))
                + 0.5 * np.sum(background_b(nd) * np.exp(nd) * ph * wt))
    for k, v in fals.items():
        P1_fals.append((name, k, v, abs(v) / max(p1_err[name][5000], 1e-300)))
    P1_fals.append((name, "controle : e^{+u/2} des deux cotes (identite invariante)", lhs_plus - spec_plus,
                    abs(lhs_plus - spec_plus) / max(p1_err[name][5000], 1e-300)))
    log(f"  {name}: atomes {atom_term:+.6f}, fond {bg_term:+.6f}, <A,phi> {lhs:+.9f}, "
        f"err N=1 {p1_err[name][1]:.2e}, N=10 {p1_err[name][10]:.2e}, N=5000 {p1_err[name][5000]:.2e}, "
        f"E334 {p1_err[name]['E334']:.2e}")

save_csv("P1_identity_errors.csv", ["phi", "jeu", "N", "atomes", "fond", "lhs", "spectral_N", "erreur"], P1_rows)
save_csv("P1_falsifications.csv", ["phi", "variante", "erreur", "rapport_a_erreur_correcte_N5000"], P1_fals)
check("P1a", all(p1_err[n][5000] <= 1e-6 for n in p1_err),
      "identite distributionnelle (reference N=5000) : erreurs " + ", ".join(f"{n} {p1_err[n][5000]:.1e}" for n in p1_err))
check("P1b", all(p1_err[n][1000] <= p1_err[n][10] / 10 for n in p1_err),
      "convergence : " + ", ".join(f"{n} N=10 {p1_err[n][10]:.1e} -> N=1000 {p1_err[n][1000]:.1e}" for n in p1_err))
fal_ok = True
fal_det = []
for k in ["signe +1/2 sur les atomes", "jacobien e^u applique aux atomes", "densite du fond sans jacobien (b e^{-u})",
          "facteur 2 cote spectral (conjugues comptes deux fois)", "normalisation e^{+u/2} cote premier seul"]:
    best = max((abs(r[2]) for r in P1_fals if r[1] == k))
    ratio = max((r[3] for r in P1_fals if r[1] == k))
    fal_ok &= (best >= 1e-3 and ratio >= 100)
    fal_det.append(f"{k}: max {best:.2e}")
check("P1c", fal_ok, "falsifications detectees : " + " ; ".join(fal_det))
check("P1d", all(abs(p1_err[n]["E334"] - p1_err[n]["ref106"]) <= 1e-5 for n in p1_err),
      "modes E334 contre reference N=106 : " + ", ".join(f"{n} {p1_err[n]['E334']:.2e}/{p1_err[n]['ref106']:.2e}" for n in p1_err))
SUMMARY["P1"] = {n: {str(k): float(v) for k, v in d.items()} for n, d in p1_err.items()}

# ===========================================================================
# P2 : matrice d_{j,n}
# ===========================================================================
log("P2 : matrice locale")
pr_all = atoms(1e7)[0]
P = pr_all[pr_all <= 1000].astype(float)          # 168 premiers, 167 ecarts
PI = P[:6]                                          # 2,3,5,7,11,13 -> I1..I5
IW = ["I1", "I2", "I3", "I4", "I5"]
_, nA, lpA, _ = atoms(1e7)
wA = lpA / np.log(nA)

Cp = C_field(P)
D = np.diff(Cp)
D_chk = (J0_at(P[1:], nA, wA) - J0_at(P[:-1], nA, wA)) - F_increment(P[:-1], P[1:], 16)
D_right = np.diff(J0_right(P)) - F_increment(P[:-1], P[1:], 16)
log(f"  D_n : deux calculs, ecart max {np.max(np.abs(D - D_chk)):.1e} ; convention continue a droite, ecart max "
    f"{np.max(np.abs(D - D_right)):.1e} (ecarts de premier a premier : w(p)=1 aux deux bouts)")

Bref = b_matrix(REF, P)
B34 = b_matrix(M34, P)
dref = np.diff(Bref, axis=1)
d34 = np.diff(B34, axis=1)
Sref = np.cumsum(dref, axis=0)
S34 = d34.sum(axis=0)

# decomposition de D_n sur I1..I5
dec_rows = []
for i in range(5):
    a, b = PI[i], PI[i + 1]
    internal = nA[(nA > a) & (nA < b)]
    w_int = wA[(nA > a) & (nA < b)]
    dF = F_increment(np.array([a]), np.array([b]), 32)[0]
    dec_rows.append((IW[i], int(a), int(b), int(b - a), 0.5, " ".join(str(int(v)) for v in internal),
                     float(np.sum(w_int)), 0.5, dF, D[i], 1.0 + np.sum(w_int) - dF - D[i]))
save_csv("P2_decomposition_Dn.csv", ["fenetre", "p_n", "p_n1", "ecart", "demi_saut_gauche", "evenements_internes",
                                     "poids_internes", "demi_saut_droit", "delta_F", "D_n", "verif"], dec_rows)

# tableau D = S + R
rows = []
for i in range(5):
    for N in NLIST:
        S = Sref[N - 1, i]
        absum = np.sum(np.abs(dref[:N, i]))
        rows.append((IW[i], int(PI[i]), int(PI[i + 1]), "reference", N, D[i], S, D[i] - S, abs(S) / absum))
    absum = np.sum(np.abs(d34[:, i]))
    rows.append((IW[i], int(PI[i]), int(PI[i + 1]), "E334", 106, D[i], S34[i], D[i] - S34[i], abs(S34[i]) / absum))
save_csv("P2_D_S_R_I1_I5.csv", ["fenetre", "p_n", "p_n1", "jeu", "N", "D_n", "S_nN", "R_nN", "compensation_absS_sur_somme_abs"], rows)
Rmax = {N: float(np.max(np.abs(D[:5] - Sref[N - 1, :5]))) for N in NLIST}
SUMMARY["P2_table"] = [dict(zip(["fenetre", "p_n", "p_n1", "jeu", "N", "D", "S", "R", "comp"], r)) for r in rows]
check("P2d", Rmax[5000] <= 0.05, f"max_n |R_(n,5000)| sur I1-I5 = {Rmax[5000]:.3e}")
check("P2e", Rmax[5000] < Rmax[10], f"max|R| : " + ", ".join(f"N={N} {Rmax[N]:.3e}" for N in NLIST))
g106 = float(np.max(np.abs(S34[:5] - Sref[105, :5])))
check("P2g", g106 <= 1e-4, f"modes E334 contre reference N=106 : max|S^E334 - S^ref| = {g106:.2e}")

# matrices completes I1..I5
save_csv("P2_matrix_I1_I5_reference.csv", ["j", "T_reference"] + IW,
         [(j + 1, REF["T"][j]) + tuple(dref[j, :5]) for j in range(5000)])
save_csv("P2_matrix_I1_I5_E334.csv", ["j", "T_E334", "beta_E334"] + IW,
         [(j + 1, M34["T"][j], M34["beta"][j]) + tuple(d34[j, :5]) for j in range(len(M34["T"]))])

# P2a : integrale = difference de Ei
log("  P2a : integrale de la densite brute contre difference de Ei")
int_rows = []
samp_j = [0, 1, 2, 9, 99, 999, 4999]
samp_n = [0, 1, 2, 3, 4, 24, 100, 166]
maxerr = 0.0
for lab, mo, js in [("reference", REF, samp_j), ("E334", M34, [0, 49, 105])]:
    for j in js:
        row = (mo["beta"][j], mo["T"][j], mo["m"][j], mo["psi"][j])
        for n in samp_n:
            ua, ub = np.log(P[n]), np.log(P[n + 1])
            npan = max(4, int(np.ceil((ub - ua) * mo["T"][j] / 0.5)))
            e = np.linspace(ua, ub, npan + 1)
            nd, wt = gl_nodes(e[:-1], e[1:], 12)
            integ = np.sum(density_u(row, nd.ravel()) * wt.ravel())
            dd = (dref if lab == "reference" else d34)[j, n]
            maxerr = max(maxerr, abs(integ - dd))
            int_rows.append((lab, j + 1, mo["T"][j], int(P[n]), int(P[n + 1]), integ, dd, integ - dd))
save_csv("P2_integral_vs_Ei.csv", ["jeu", "j", "T", "p_n", "p_n1", "integrale", "difference_Ei", "ecart"], int_rows)
check("P2a", maxerr <= 1e-9, f"integrale brute = difference de Ei(rho log x) : ecart max {maxerr:.2e} sur {len(int_rows)} cas")

# P2b : Ei scipy contre mpmath
mp.mp.dps = 30
eb = 0.0
for j in [0, 9, 99, 999, 4999]:
    for x in [2.0, 3.0, 13.0, 997.0]:
        z = (0.5 + 1j * REF["T"][j]) * np.log(x)
        a1 = Ei_c(z).real
        a2 = float(mp.re(mp.ei(mp.mpc(0.5, REF["T"][j]) * mp.log(x))))
        eb = max(eb, abs(a1 - a2))
check("P2b", eb <= 1e-12, f"Re Ei(rho log x) scipy contre mpmath (30 chiffres) : ecart max {eb:.1e}")

# transitions : additivite, classes d'ecarts
log("  transitions")
g = np.diff(P).astype(int)
tr_rows = []
add_err = {"D": 0.0, "colonnes": 0.0, "S5000": 0.0, "R5000": 0.0}
add_err_I = dict(add_err)
for i in range(len(g) - 1):
    cls = f"{g[i]}->{g[i + 1]}"
    Du = Cp[i + 2] - Cp[i]
    col_u = Bref[:, i + 2] - Bref[:, i]
    e_D = abs(D[i] + D[i + 1] - Du)
    e_col = np.max(np.abs(dref[:, i] + dref[:, i + 1] - col_u))
    Su = np.sum(col_u)
    e_S = abs(Sref[-1, i] + Sref[-1, i + 1] - Su)
    R1, R2, Ru = D[i] - Sref[-1, i], D[i + 1] - Sref[-1, i + 1], Du - Su
    e_R = abs(R1 + R2 - Ru)
    for k, v in zip(add_err, [e_D, e_col, e_S, e_R]):
        add_err[k] = max(add_err[k], v)
        if i < 4:
            add_err_I[k] = max(add_err_I[k], v)
    tr_rows.append((int(P[i]), int(P[i + 1]), int(P[i + 2]), cls, D[i], D[i + 1], Du, R1, R2, Ru,
                    abs(Ru) / (abs(R1) + abs(R2) + 1e-300), e_D, e_col, e_S, e_R))
save_csv("P2_transitions.csv", ["p_n", "p_n1", "p_n2", "transition", "D_n", "D_n1", "D_union", "R_n_5000",
                                "R_n1_5000", "R_union_5000", "compensation_R_union", "err_add_D", "err_add_col",
                                "err_add_S", "err_add_R"], tr_rows)
check("P2c", max(add_err_I.values()) <= 1e-12,
      "additivite sur 1->2, 2->2, 2->4, 4->2 : " + ", ".join(f"{k} {v:.1e}" for k, v in add_err_I.items()))
cls_stats = {}
for r in tr_rows:
    c = r[3]
    cls_stats.setdefault(c, []).append(r[10])
SUMMARY["P2_transition_classes"] = {c: {"n": len(v), "median_|R_union|/(|R_n|+|R_n1|)": float(np.median(v))}
                                    for c, v in sorted(cls_stats.items(), key=lambda kv: -len(kv[1]))}
SUMMARY["P2_additivity_all_p_le_1000"] = add_err

# P2f : le saut est porte par le complement
log("  P2f : saut aux premiers")
jr = []
ok_f = True
Nj = [1, 3, 10, 100, 1000, 5000]
for p in PI:
    for epsr in [1e-7, 1e-4, 1e-3, 1e-2]:
        eps = epsr * p
        xx = np.array([p - eps, p + eps])
        Cj = np.diff(C_field(xx))[0]
        Bx = b_matrix(REF, xx)
        dS = np.cumsum(np.diff(Bx, axis=1)[:, 0])
        for N in Nj:
            Rj = Cj - dS[N - 1]
            jr.append((int(p), epsr, N, Cj, dS[N - 1], Rj))
            if epsr == 1e-7:
                ok_f &= abs(Rj - 1.0) <= 1e-3
save_csv("P2_jump_complement.csv", ["p", "eps_rel", "N", "saut_C", "saut_S_N", "saut_R_N"], jr)
check("P2f", ok_f, "a eps = 1e-7 p, le saut w(p) = 1 de C est entierement dans le complement R_N pour tout N <= 5000 "
      "(colonnes continues) ; a eps fixe il passe dans S_N quand N croit (P2_jump_complement.csv)")

# signes et compensations
sg_rows = []
for i in range(5):
    for N in [10, 100, 1000, 5000]:
        opp = np.mean(np.sign(dref[:N, i]) != np.sign(D[i]))
        sg_rows.append((IW[i], N, D[i], opp, abs(Sref[N - 1, i]) / np.sum(np.abs(dref[:N, i]))))
save_csv("P2_signs_compensation.csv", ["fenetre", "N", "D_n", "fraction_modes_de_signe_oppose_a_D",
                                       "compensation_absS_sur_somme_abs"], sg_rows)
chg = np.sum(np.sign(dref[:, 1:5]) != np.sign(dref[:, 0:4]), axis=1)
save_csv("P2_sign_changes_per_mode.csv", ["j", "T_reference", "changements_de_signe_sur_I1_I5"] + IW,
         [(j + 1, REF["T"][j], int(chg[j])) + tuple(np.sign(dref[j, :5]).astype(int)) for j in range(200)])
SUMMARY["P2_sign_changes_hist_j<=5000"] = {int(k): int(np.sum(chg == k)) for k in range(5)}

# figures I1..I5
log("  figures")
xg = np.linspace(2.0, 13.0, 2201)
Bg = b_matrix(REF, xg)
Cg = C_field(xg)
Bg34 = b_matrix(M34, xg)
fig, axs = plt.subplots(3, 1, figsize=(11, 11), sharex=True)
for j in range(6):
    axs[0].plot(xg, Bg[j], lw=1, label=f"b_{j + 1} (T={REF['T'][j]:.2f}, reference)")
axs[0].set_ylabel("b_j(x) = -2 Re Ei(rho_j log x)")
axs[0].legend(fontsize=7, ncol=2)
axs[0].set_title("Contributions individuelles brutes (reference)")
axs[1].plot(xg, Cg, color="k", lw=1.5, label="C = J0 - F (premiers)")
for N, c in zip([3, 10, 100, 1000, 5000], ["#c33", "#e80", "#2a2", "#26c", "#808"]):
    axs[1].plot(xg, Bg[:N].sum(0), color=c, lw=0.9, label=f"S_N, N={N} (reference)")
axs[1].plot(xg, Bg34.sum(0), color="#0aa", lw=0.9, ls="--", label="S, 106 modes E334")
axs[1].set_ylabel("resultante")
axs[1].legend(fontsize=7, ncol=2)
for N, c in zip([10, 100, 1000, 5000], ["#e80", "#2a2", "#26c", "#808"]):
    axs[2].plot(xg, Cg - Bg[:N].sum(0), color=c, lw=0.9, label=f"complement C - S_N, N={N}")
axs[2].plot(xg, Cg - Bg34.sum(0), color="#0aa", lw=0.9, ls="--", label="complement, 106 modes E334")
axs[2].set_ylabel("complement")
axs[2].legend(fontsize=7)
for ax in axs:
    for p in PI:
        ax.axvline(p, color="0.7", lw=0.5)
    for q in [4, 8, 9]:
        ax.axvline(q, color="0.85", lw=0.5, ls=":")
axs[2].set_xlabel("x (traits pleins : premiers ; pointilles : 4, 8, 9)")
fig.tight_layout()
fig.savefig(f"{FIG}/fig_P2_courbes_I1_I5.png", dpi=130)
plt.close(fig)

fig, axs = plt.subplots(1, 2, figsize=(13, 6))
lim = np.max(np.abs(dref[:200, :5]))
im = axs[0].imshow(dref[:200, :5], aspect="auto", cmap="RdBu_r", vmin=-lim, vmax=lim,
                   extent=[0.5, 5.5, 200.5, 0.5])
axs[0].set_xticks(range(1, 6), IW)
axs[0].set_ylabel("j (reference)")
axs[0].set_title("d_{j,n} signe, j <= 200, I1..I5")
fig.colorbar(im, ax=axs[0])
im2 = axs[1].imshow(np.log10(np.abs(dref) + 1e-16), aspect="auto", cmap="viridis",
                    extent=[0.5, dref.shape[1] + 0.5, 5000.5, 0.5], vmin=-8, vmax=0)
axs[1].set_xlabel("n (ecarts p <= 1000)")
axs[1].set_ylabel("j (reference)")
axs[1].set_title("log10 |d_{j,n}|")
fig.colorbar(im2, ax=axs[1])
fig.tight_layout()
fig.savefig(f"{FIG}/fig_P2_matrice.png", dpi=130)
plt.close(fig)

save_json("P1_P2_summary.json", SUMMARY)
save_checks("checks_matrix.json")
log("P1/P2 termines")
