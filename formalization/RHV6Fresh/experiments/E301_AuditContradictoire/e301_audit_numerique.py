"""E301 — audit numérique séparé en trois expériences, canal LISSÉ (le seul dont la synchronisation est compilée :
`localSynchronization`, contribution `c_ρ(I) = −m/(ρ(ρ+1))·(p_{n+1}^ρ − p_n^ρ)`, conjugués inclus).

F1  contributions individuelles AUTHENTIQUES (300 zéros × 1000 écarts) et reconstruction de la cible arithmétique
    `ΔR(I)` calculée depuis les premiers seuls (Σ Λ(n)(1 − n/x) − fond de Lean) avec 5000 zéros : test de l'IDENTITÉ
    (vraie pour toute β), pas de β.
F2  paire OFF artificielle à la place de l'arrivée, queue authentique FIGÉE : le défaut est exactement Δ ; contrôles
    ON (double ON à même hauteur, ON décalé en hauteur) détectés de la même façon. Test de MODIFICATION, pas d'OFF.
F3  queue VARIABLE soumise à la borne démontrée sans RH (`localHeightResidual_bound` : |ΔQ_H(I)| ≤ budget(H)(p_n+p_{n+1}),
    et sa forme télescopée sur toute fenêtre) : la compensation −Δ exigée par la paire OFF est-elle admissible ?
Zéros : Odlyzko (1–300 certifiés ON hors Lean, E174 ; 301–5000 numériques). Aucune valeur n'est un théorème.
"""
import json, pathlib, numpy as np, matplotlib
matplotlib.use("Agg"); import matplotlib.pyplot as plt
here = pathlib.Path(__file__).parent; root = here.parent
T = np.loadtxt(root / "data" / "odlyzko_zeros1_first5000.txt")
NZ, NG, NA = len(T), 1000, 300
def primes_upto(n):
    s = np.ones(n + 1, bool); s[:2] = False
    for i in range(2, int(n ** .5) + 1):
        if s[i]: s[i*i::i] = False
    return np.nonzero(s)[0]
P = primes_upto(9000).astype(float)[:NG + 1]           # p_0 = 2, …, p_1000
LOG_A = 0.2487544770337843                              # log de la constante de Glaisher
ZP_M1 = 1 / 12 - LOG_A                                  # ζ'(−1)
B_M1 = ZP_M1 / (-1 / 12)                                # ζ'/ζ(−1) ≈ 1,9851
def background(x):                                      # smoothedZeroBackground (rhv3_lean)
    k = np.arange(1, 400)
    triv = np.sum(x[:, None] ** (-2.0 * k) / ((2 * k) * (2 * k - 1)), axis=1)  # −x^ρ/(ρ(ρ+1)), ρ = −2k
    return x / 2 - np.log(2 * np.pi) + B_M1 / x - triv
def smoothed_vm(x):                                     # Σ_{n<x} Λ(n)(1 − n/x)
    N = int(x.max()) + 1
    lam = np.zeros(N + 1)
    for p in primes_upto(N):
        q = p
        while q <= N: lam[q] = np.log(p); q *= p
    n = np.arange(N + 1)
    out = np.empty_like(x)
    for i, xi in enumerate(x):
        m = n < xi
        out[i] = np.sum(lam[m] * (1 - n[m] / xi))
    return out
target_R = smoothed_vm(P) - background(P)               # R(p_n), arithmétique seule
dR = np.diff(target_R)                                  # cible ΔR(I_n), n = 0..999
def contrib(beta, gamma, x):                            # 2 Re[−x^ρ/(ρ(ρ+1))] (ρ et son conjugué)
    rho = beta + 1j * gamma
    return 2 * np.real(-np.exp(np.outer(rho, np.log(x))) / (rho * (rho + 1))[:, None])
def gap_contrib(beta, gamma):
    v = contrib(np.atleast_1d(beta), np.atleast_1d(gamma), P)
    return np.diff(v, axis=1)
# ---------- F1
C_all = np.zeros((NZ, NG))
for s in range(0, NZ, 500):
    C_all[s:s + 500] = gap_contrib(np.full(min(500, NZ - s), .5), T[s:s + 500])
C300 = C_all[:NA]
recon = C_all.sum(0)
res1 = dR - recon
dominated = int(np.sum(np.abs(C300).max(0) > 0.5 * np.abs(recon)))
F1 = dict(n_zeros=NZ, n_gaps=NG, res_median=float(np.median(np.abs(res1))), res_max=float(np.abs(res1).max()),
          rel_median=float(np.median(np.abs(res1) / np.abs(dR))),
          gaps_one_zero_over_half_canal_lisse=dominated,
          verdict="identité vérifiée à la troncature près ; vraie pour toute β, non discriminante")
# ---------- budget(H) : Σ_{|Im ρ|>H} m/|ρ(ρ+1)| (conjugués inclus), queue > T_5000 par la densité de Riemann–von Mangoldt
def budget(H):
    rho = .5 + 1j * T[T > H]
    s = 2 * np.sum(1 / np.abs(rho * (rho + 1)))
    Tm = max(H, T[-1])
    return s + 2 * (np.log(Tm / (2 * np.pi)) + 1) / (2 * np.pi * Tm) * 1.0
B5000 = budget(T[-1] - 1e-9)
F1["residu_sous_borne_demontree_budget_T5000"] = float(np.mean(np.abs(res1) <= B5000 * (P[:-1] + P[1:])))
F1["budget_T5000"] = float(B5000)
# ---------- F2 / F3 : arrivée l = zéro j+1 (passage e = j → l), d ∈ {0,1 ; 0,25 ; 0,4}
cases = []
for j in [0, 9, 49, 149, 298]:
    Te, Tl = T[j], T[j + 1]
    c_l = gap_contrib(np.array([.5]), np.array([Tl]))[0]
    B = budget(Te); bound = B * (P[:-1] + P[1:])
    noise = np.abs(res1)
    for d in [.1, .25, .4]:
        pair = gap_contrib(np.array([.5 - d, .5 + d]), np.array([Tl, Tl])).sum(0)
        D_off = pair - c_l                              # remplacement du membre par la paire OFF
        D_on2 = c_l                                     # contrôle : double ON (même hauteur)
        D_shift = gap_contrib(np.array([.5]), np.array([Tl + .01]))[0] - c_l   # contrôle : ON décalé
        det = lambda D: float(np.mean(np.abs(D) > 3 * noise))
        # F3 : admissibilité de la compensation −Δ par une queue variable bornée (écart par écart et fenêtres)
        r_gap = float(np.max(np.abs(D_off) / bound))
        cum = np.concatenate([[0], np.cumsum(D_off)])   # Σ_{n0≤n<n1} Δ = cum[n1] − cum[n0]
        win = np.abs(cum[None, :] - cum[:, None]) / (B * (P[:, None] + P[None, :]) + 1e-300)
        np.fill_diagonal(win, 0)
        cases.append(dict(j=j + 1, T_e=float(Te), T_l=float(Tl), d=d, budget=float(B),
                          F2_detect_off=det(D_off), F2_detect_on_double=det(D_on2), F2_detect_on_shift=det(D_shift),
                          F3_max_ratio_gap=r_gap, F3_max_ratio_window=float(win.max()),
                          F3_admissible=bool(r_gap <= 1 and win.max() <= 1)))
F2F3 = cases
out = dict(F1=F1, F2_F3=F2F3,
           F2_verdict="queue figée : toute modification (OFF, double ON, ON décalé de 0,01) est détectée ; le test lit la "
                      "modification, pas la partie réelle ; il suppose les 4999 autres contributions figées (non justifié)",
           F3_verdict="compensation −Δ admissible sur tous les écarts et toutes les fenêtres pour tous les cas : la borne "
                      "démontrée (exposant 1) ne discrimine pas" if all(c["F3_admissible"] for c in cases) else
                      "au moins un cas non admissible : voir détails",
           discriminant=dict(F1=False, F2=False, F3=False,
                             condition="F3 deviendrait discriminante avec une borne de la queue d'exposant θ < 1 − β_l "
                                       "uniforme en l'écart : bande sans zéro (prime_blocks_iff_zero_free), non démontrée"))
v = np.nonzero(np.abs(res1) > B5000 * (P[:-1] + P[1:]))[0]
F1["ecarts_hors_borne"] = [dict(n=int(i), p=float(P[i]), res=float(res1[i]), borne=float(B5000 * (P[i] + P[i + 1]))) for i in v]
json.dump(out, open(here / "e301_metrics.json", "w"), ensure_ascii=False, indent=1)
print(json.dumps(out, ensure_ascii=False, indent=1)[:3500])
# ---------- figures
(here / "figures").mkdir(exist_ok=True)
fig, ax = plt.subplots(1, 2, figsize=(13, 4.6))
j = 9; Tl = T[j + 1]; c_l = gap_contrib(np.array([.5]), np.array([Tl]))[0]
D_off = gap_contrib(np.array([.25, .75]), np.array([Tl, Tl])).sum(0) - c_l
D_shift = gap_contrib(np.array([.5]), np.array([Tl + .01]))[0] - c_l
ax[0].semilogy(P[1:], np.abs(res1), color="#888", lw=1, label="résidu authentique (5000 zéros)")
ax[0].semilogy(P[1:], np.abs(D_off), color="#e63946", lw=1, label=f"défaut, paire OFF d = 0,25 à T_{j+2}")
ax[0].semilogy(P[1:], np.abs(c_l), color="#457b9d", lw=1, label="défaut, double ON (contrôle)")
ax[0].semilogy(P[1:], np.abs(D_shift), color="#2a9d8f", lw=1, label="défaut, ON décalé de 0,01 (contrôle)")
ax[0].set_xlabel("p_{n+1}"); ax[0].set_ylabel("|·| sur l'écart"); ax[0].legend(fontsize=8, frameon=False)
ax[0].set_title("F2 — queue figée : toute modification est détectée (non discriminant)", fontsize=10)
B = budget(T[j]); bound = B * (P[:-1] + P[1:])
ax[1].semilogy(P[1:], bound, color="#333", lw=1.4, label="borne démontrée budget(T_e)(p_n + p_{n+1})")
for d, col in [(.1, "#f4a261"), (.25, "#e63946"), (.4, "#9d4edd")]:
    D = gap_contrib(np.array([.5 - d, .5 + d]), np.array([Tl, Tl])).sum(0) - c_l
    ax[1].semilogy(P[1:], np.abs(D), color=col, lw=1, label=f"compensation exigée |Δ|, d = {d}")
ax[1].set_xlabel("p_{n+1}"); ax[1].legend(fontsize=8, frameon=False)
ax[1].set_title("F3 — queue variable bornée : la compensation reste admissible", fontsize=10)
fig.tight_layout(); fig.savefig(here / "figures" / "E301_F2_F3.png", dpi=130)
