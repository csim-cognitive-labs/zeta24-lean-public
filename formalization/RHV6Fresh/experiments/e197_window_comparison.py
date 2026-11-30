"""E197 — étude comparative de fenêtres de zéros (début, suite du préfixe certifié, milieu, fin), auteur 2026-10-11.

Observation numérique, hors Lean. Une seule liste de zéros : Odlyzko, 5000 premiers (data/odlyzko_zeros1_first5000.txt),
traités comme simples et ON NUMÉRIQUEMENT ; seuls les membres 1–3 (hauteur ≤ 28) sont certifiés dans Lean
(N(15) = 1, N(22) = 2, N(28) = 3, trois membres ON : `first_three_zeros_control`).

Canal lissé, objets du code :
  R(x) = Σ_{n<x} Λ(n)(1 − n/x) − B(x),  B(x) = x/2 − ζ'/ζ(0) + ζ'/ζ(−1)/x + Σ_n −x^{−2n−2}/((−2n−2)(−2n−1)),
  terme d'un zéro (avec conjugué) t_ρ(x) = 2 Re(−x^ρ/(ρ(ρ+1))),
  P_H = Σ_{γ ≤ H} t_ρ, groupe G = fibre de la fenêtre, historique retiré H(x) = R − P_{T_{n0−1}},
  complément K = H − G = Σ_{zéros au-dessus de la fenêtre, ≤ N} t_ρ + ε_N,  ε_N = R − P_{T_N} (résidu NUMÉRIQUE).
Majoration DÉMONTRÉE dans Lean (forme) : ‖Q_H(x)‖ ≤ followingBudget(H)·x ; la VALEUR de followingBudget au-delà du
5000e zéro est estimée ici par la densité de Riemann–von Mangoldt (non démontrée dans Lean).

Fenêtre de zéros ≠ fenêtre de premiers : la fenêtre de premiers est construite depuis les contacts : de la cellule de la
Tour du premier membre qui contient son occurrence Occ(n0) = p_{n0−1} à la cellule de la Tour du dernier membre qui
contient p_min(last) = p_{last} ; elle contient tous les premiers de [x_lo, x_hi], en nombre non fixé à m.
"""
import os, sys, math, csv, json, time
import numpy as np, mpmath as mp
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt

t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e197_window_comparison")
os.makedirs(OUT, exist_ok=True)
Z = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))
NZ = len(Z)
CERT = 3  # membres certifiés dans Lean (hauteur ≤ 28)

# --- premiers, von Mangoldt, sommes préfixes ---
LIM = 80000
sieve = np.ones(LIM + 1, bool); sieve[:2] = False
for i in range(2, int(LIM ** .5) + 1):
    if sieve[i]: sieve[i * i::i] = False
PRIMES = np.nonzero(sieve)[0]
LAM = np.zeros(LIM + 1)
for p in PRIMES:
    q = p
    while q <= LIM:
        LAM[q] = math.log(p); q *= p
CA = np.cumsum(LAM)                 # CA[k] = Σ_{n≤k} Λ(n)
CB = np.cumsum(LAM * np.arange(LIM + 1))
mp.mp.dps = 30
LD0 = float(mp.diff(mp.zeta, 0) / mp.zeta(0))          # ζ'/ζ(0) = log 2π
LDm1 = float(mp.diff(mp.zeta, -1) / mp.zeta(-1))       # ζ'/ζ(−1)

def smoothed_sum(x):
    k = math.ceil(x) - 1            # n < x  ⟺  n ≤ ⌈x⌉ − 1
    return CA[k] - CB[k] / x

def background(x):
    triv = sum(-(x ** (-2 * n - 2)) / ((-2 * n - 2) * (-2 * n - 1)) for n in range(60))
    return x / 2 - LD0 + LDm1 / x + triv

def remainder(x): return smoothed_sum(x) - background(x)

RHO = 0.5 + 1j * Z
COEF = -1.0 / (RHO * (RHO + 1))     # multiplicité 1 (numérique)
def terms(xs, idx):
    """matrice t_ρ(x) (conjugué inclus) pour les zéros d'indices 0-based idx."""
    xs = np.asarray(xs, float)
    L = np.log(xs)[:, None]
    return 2 * np.real(COEF[idx][None, :] * np.exp(RHO[idx][None, :] * L))

def contacts(T, beta=0.5):
    phi = math.atan(T / beta)
    return phi, (lambda k: math.exp((phi + k * math.pi) / T))

def kcell(T, x, beta=0.5):
    phi = math.atan(T / beta)
    return math.floor((T * math.log(x) - phi) / math.pi)

def budget_value(n_index):
    """followingBudget(T_n) ≈ Σ_{k>n} 2/|ρ_k(ρ_k+1)| (zéros connus) + queue par densité (non démontrée dans Lean)."""
    known = float(np.sum(2 * np.abs(COEF[n_index:])))
    Tc = Z[-1]; ts = np.arange(Tc, 4e6, 2.0)
    tail = float(np.sum(2 * np.log(ts / (2 * math.pi)) / (2 * math.pi) / ts ** 2) * 2.0) + 2 * math.log(4e6 / (2 * math.pi)) / (2 * math.pi) / 4e6
    return known + tail

POS = {"debut": 1, "suite": 4, "milieu": 2483, "fin": NZ - 36 + 1}
SIZES = (12, 24, 36)

summary, checks = [], []
point_rows = []
prime_rows = []
member_rows = []

def classify(p): return "A" if p % 6 == 5 else ("B" if p % 6 == 1 else "-")

for pos, n0 in POS.items():
    for m in SIZES:
        mem = list(range(n0, n0 + m))            # 1-based
        last = mem[-1]
        Ts = Z[np.array(mem) - 1]
        occ_first = int(PRIMES[n0 - 1]); pmin_last = int(PRIMES[last])
        T0, Tl = Ts[0], Ts[-1]
        _, C0 = contacts(T0); _, Cl = contacts(Tl)
        x_lo = C0(kcell(T0, occ_first)); x_hi = Cl(kcell(Tl, pmin_last) + 1)
        assert x_lo <= occ_first <= x_hi and x_lo > 1
        # contacts authentiques de tous les membres dans [x_lo, x_hi]
        pts = []
        for j, T in zip(mem, Ts):
            _, C = contacts(T)
            k = kcell(T, x_lo)
            while True:
                c = C(k)
                if c > x_hi: break
                if c >= x_lo: pts.append((c, "contact", j, k))
                k += 1
        prs = [int(p) for p in PRIMES if x_lo <= p <= x_hi]
        pts += [(float(p), "premier", 0, 0) for p in prs]
        pts.sort()
        xs = np.array([q[0] for q in pts])
        sq = np.sqrt(xs)
        R = np.array([remainder(x) for x in xs])
        Bk = np.array([background(x) for x in xs])
        SL = np.array([smoothed_sum(x) for x in xs])
        Mcert = terms(xs, np.arange(CERT)).sum(1)
        Mhist = terms(xs, np.arange(n0 - 1)).sum(1) if n0 > 1 else np.zeros_like(xs)
        Gm = terms(xs, np.array(mem) - 1)
        G = Gm.sum(1)
        Kexp = terms(xs, np.arange(last, NZ)).sum(1) if last < NZ else np.zeros_like(xs)
        Pfull = Mhist + G + Kexp
        eps = R - Pfull                          # résidu numérique de troncature N = 5000
        Hrem = R - Mhist
        K = Hrem - G
        # sensibilité à la troncature
        sens = {}
        for N in sorted({last, (last + NZ) // 2, NZ}):
            PN = terms(xs, np.arange(N)).sum(1)
            eN = R - PN
            bud = budget_value(N)
            sens[N] = dict(rms_eps_sqrt=float(np.sqrt(np.mean((eN / sq) ** 2))), max_eps=float(np.max(np.abs(eN))),
                           budget=bud, max_ratio_proven_linear=float(np.max(np.abs(eN) / (bud * xs))),
                           max_ratio_budget_sqrt=float(np.max(np.abs(eN) / (bud * sq))))
        # identités (recalcul dans le même script ; recalcul indépendant : e197_independent_check.py)
        id_split = float(np.max(np.abs(Hrem - (G + Kexp + eps))))
        fib_cert_hist = (terms(xs, np.arange(CERT, n0 - 1)).sum(1) if n0 - 1 > CERT else np.zeros_like(xs))
        chain_lhs = R - Mcert
        chain_rhs = (fib_cert_hist if n0 - 1 >= CERT else -terms(xs, np.arange(n0 - 1, CERT)).sum(1)) + G + Kexp + eps
        id_chain = float(np.max(np.abs(chain_lhs - chain_rhs)))
        # hauteurs, contacts, phases
        dT = np.diff(Ts)
        unf = dT * np.log(Ts[:-1] / (2 * math.pi)) / (2 * math.pi)
        phis = np.arctan(2 * Ts)
        disp = []   # déplacement entre Tours au premier partagé M = p_min(e) = Occ(l), en cellules
        for a in range(m - 1):
            M = PRIMES[mem[a]]
            disp.append(((Ts[a + 1] - Ts[a]) * math.log(M) - (phis[a + 1] - phis[a])) / math.pi)
        cells_ok = 0
        for j, T in zip(mem, Ts):
            n_c = sum(1 for q in pts if q[1] == "contact" and q[2] == j)
            pred = T / math.pi * math.log(x_hi / x_lo)
            cells_ok += int(abs(n_c - pred) <= 1.0 + 1e-9)
            env = 2 / (abs(RHO[j - 1]) * abs(RHO[j - 1] + 1))
            member_rows.append(dict(position=pos, m=m, member=j, certifie_lean=int(j <= CERT), T=float(T),
                                    phase=float(math.atan(2 * T)), pas_log=float(math.pi / T), contacts_dans_fenetre=n_c,
                                    cellules_predites=pred, enveloppe_brute=2 / abs(RHO[j - 1]), enveloppe_lissee=env,
                                    borne_radiale_demontree=("beta=1/2 (Lean)" if j <= CERT else "0<=beta<=1 seulement")))
        # grammaire des premiers de la fenêtre de premiers
        gaps = np.diff(prs) if len(prs) > 1 else np.array([])
        st = [classify(p) for p in prs]
        trans = {"AA": 0, "AB": 0, "BA": 0, "BB": 0}
        for a in range(len(prs) - 1):
            key = st[a] + st[a + 1]
            if key in trans: trans[key] += 1
            prime_rows.append(dict(position=pos, m=m, p=prs[a], p_suivant=prs[a + 1], ecart=int(gaps[a]),
                                   magnitude_a=int(gaps[a] // 6), classe_r=int(gaps[a] % 6), transition=key,
                                   cellule_tour_premier=kcell(T0, prs[a]), Lambda=math.log(prs[a])))
        alternations = sum(1 for a in range(len(prs) - 1) if st[a] != st[a + 1])
        # cumuls normalisés (ajustements neutralisés dans la LECTURE, conservés dans les identités)
        Gn, Kn, Hn, En = G / sq, K / sq, Hrem / sq, eps / sq
        EG = float(np.sum(2 * np.abs(COEF[np.array(mem) - 1])))           # enveloppe du groupe (si ON)
        inter = float(2 * np.dot(G, K) / (np.dot(G, G) + np.dot(K, K)))
        rms = lambda v: float(np.sqrt(np.mean(v ** 2)))
        row = dict(position=pos, n0=n0, m=m, dernier=last, membres_certifies_lean=sum(1 for j in mem if j <= CERT),
                   T_premier=float(T0), T_dernier=float(Tl), progression_cumulee=float(Tl - T0),
                   progression_moyenne=float(dT.mean()), progression_depliee_moyenne=float(unf.mean()),
                   progression_depliee_min=float(unf.min()), contraction_pas=float(T0 / Tl),
                   deplacement_moyen_cellules=float(np.mean(disp)), deplacement_min_cellules=float(np.min(disp)),
                   x_lo=x_lo, x_hi=x_hi, log_largeur=math.log(x_hi / x_lo), nb_premiers=len(prs),
                   nb_contacts=sum(1 for q in pts if q[1] == "contact"), cellules_conformes=f"{cells_ok}/{m}",
                   AA=trans["AA"], AB=trans["AB"], BA=trans["BA"], BB=trans["BB"], alternances=alternations,
                   balance_AB_BA=trans["AB"] - trans["BA"],
                   magnitude_moyenne=float(np.mean(gaps // 6)) if len(gaps) else float("nan"),
                   delta_fond=float(Bk[-1] - Bk[0]), delta_li_canal_comptage=float(mp.li(x_hi) - mp.li(x_lo)), delta_somme_premiers=float(SL[-1] - SL[0]),
                   delta_reste=float(R[-1] - R[0]), delta_reste_sur_sqrt=float(R[-1] / sq[-1] - R[0] / sq[0]),
                   rms_R=rms(R / sq), rms_H=rms(Hn), rms_G=rms(Gn), rms_K=rms(Kn), rms_eps=rms(En),
                   max_abs_R_moins_Pcert_sur_sqrt=float(np.max(np.abs((R - Mcert) / sq))),
                   enveloppe_groupe=EG, rms_G_sur_enveloppe=rms(Gn / EG), part_G=rms(Gn) / rms(Hn),
                   interaction_GK=inter, cumul_G_fin=float(np.mean(Gn)), cumul_K_fin=float(np.mean(Kn)),
                   id_retrait=id_split, id_chaine=id_chain, troncature=json.dumps(sens))
        summary.append(row)
        if m == 36:
            for q, x, r_, h_, g_, k_, e_, b_, c_, ph_ in zip(pts, xs, R, Hrem, G, K, eps, Bk, Mcert, Mhist):
                point_rows.append(dict(position=pos, n0=n0, dernier=last, x=x, type=q[1], membre=q[2], k=q[3], R=r_,
                                       fond=b_, somme_premiers=r_ + b_, P_cert=c_, P_hist=ph_, H=h_, G=g_, K=k_,
                                       eps=e_))
            # figure synchronisée
            fig, ax = plt.subplots(4, 1, figsize=(12, 13), sharex=True)
            lx = np.log(xs)
            for j in mem:
                cj = [q[0] for q in pts if q[1] == "contact" and q[2] == j]
                ax[0].plot(np.log(cj), [j] * len(cj), "|", ms=6, color="C0" if j > CERT else "C3")
            for p in prs: ax[0].axvline(math.log(p), color="0.85", lw=0.6, zorder=0)
            ax[0].set_ylabel("membre (rouge : certifié Lean)"); ax[0].set_title(f"E197 {pos} : membres {n0}–{last}, "
                                                                            f"{len(prs)} premiers, contacts authentiques")
            for i in range(m): ax[1].plot(lx, Gm[:, i] / sq, lw=0.5)
            ax[1].plot(lx, EG * np.ones_like(lx), "k--", lw=0.8); ax[1].plot(lx, -EG * np.ones_like(lx), "k--", lw=0.8)
            ax[1].set_ylabel("t_ρ/√x par membre\n(±enveloppe du groupe, ON)")
            colors = {"AA": "C0", "AB": "C1", "BA": "C2", "BB": "C3"}
            bal = 0; bl = []
            for a in range(len(prs) - 1):
                key = st[a] + st[a + 1]
                ax[2].bar(math.log(prs[a]), gaps[a], width=(lx[-1] - lx[0]) / 300, color=colors.get(key, "0.5"))
                bal += (key == "AB") - (key == "BA"); bl.append(bal)
            ax2b = ax[2].twinx()
            if bl: ax2b.step(np.log(prs[:-1]), bl, "k", where="post", lw=0.8)
            ax2b.set_ylabel("#AB − #BA")
            ax[2].set_ylabel("écart (couleur = transition)")
            ax[3].plot(lx, Hn, label="H = R − P_hist", lw=0.9)
            ax[3].plot(lx, Gn, label="G (groupe)", lw=0.9)
            ax[3].plot(lx, Kn, label="K (complément)", lw=0.9)
            ax[3].plot(lx, En, label="ε (résidu N=5000)", lw=0.9)
            ax[3].plot(lx, np.cumsum(Gn) / np.arange(1, len(Gn) + 1), "--", label="cumul moyen G", lw=0.8)
            ax[3].plot(lx, np.cumsum(Kn) / np.arange(1, len(Kn) + 1), "--", label="cumul moyen K", lw=0.8)
            ax[3].set_ylabel("÷√x"); ax[3].set_xlabel("log x"); ax[3].legend(fontsize=7, ncol=3)
            fig.tight_layout(); fig.savefig(os.path.join(OUT, f"e197_{pos}_36.png"), dpi=110); plt.close(fig)

def write(name, rows):
    with open(os.path.join(OUT, name), "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys())); w.writeheader(); w.writerows(rows)
write("e197_resume_fenetres.csv", summary)
write("e197_points_36.csv", point_rows)
write("e197_premiers.csv", prime_rows)
write("e197_membres.csv", member_rows)

# figure de comparaison (mêmes normalisations)
fig, ax = plt.subplots(1, 3, figsize=(15, 4))
labels = [f"{r['position']}\n{r['m']}" for r in summary]
xi = np.arange(len(summary))
ax[0].bar(xi - 0.2, [r["rms_H"] for r in summary], 0.4, label="RMS H/√x")
ax[0].bar(xi + 0.2, [r["rms_G"] for r in summary], 0.4, label="RMS G/√x"); ax[0].set_yscale("log")
ax[0].set_xticks(xi); ax[0].set_xticklabels(labels, fontsize=6); ax[0].legend(fontsize=7)
ax[1].bar(xi, [r["rms_G_sur_enveloppe"] for r in summary]); ax[1].set_title("G/(√x·enveloppe) : forme sans hauteur")
ax[1].set_xticks(xi); ax[1].set_xticklabels(labels, fontsize=6)
ax[2].bar(xi, [r["max_abs_R_moins_Pcert_sur_sqrt"] for r in summary]); ax[2].set_title("max |R − P_28|/√x")
ax[2].set_xticks(xi); ax[2].set_xticklabels(labels, fontsize=6)
fig.tight_layout(); fig.savefig(os.path.join(OUT, "e197_comparaison.png"), dpi=110); plt.close(fig)

# sortie lisible
lines = ["# E197 — comparaison de fenêtres de zéros (sortie)", "",
         f"Zéros : Odlyzko, {NZ} (numériques) ; certifiés Lean : membres 1–{CERT}. ζ'/ζ(0) = {LD0:.12f}, ζ'/ζ(−1) = {LDm1:.12f}.", ""]
keys = ["position", "n0", "m", "membres_certifies_lean", "T_premier", "T_dernier", "progression_cumulee",
        "progression_depliee_moyenne", "progression_depliee_min", "contraction_pas", "deplacement_moyen_cellules",
        "nb_premiers", "nb_contacts", "cellules_conformes", "AA", "AB", "BA", "BB", "alternances", "balance_AB_BA",
        "delta_fond", "delta_somme_premiers", "delta_reste", "rms_R", "rms_H", "rms_G", "rms_K", "rms_eps",
        "max_abs_R_moins_Pcert_sur_sqrt", "enveloppe_groupe", "rms_G_sur_enveloppe", "part_G", "interaction_GK",
        "id_retrait", "id_chaine"]
for r in summary:
    lines.append(" | ".join(f"{k}={r[k]:.6g}" if isinstance(r[k], float) else f"{k}={r[k]}" for k in keys))
    for N, d in json.loads(r["troncature"]).items():
        lines.append(f"    troncature N={N}: RMS ε/√x={d['rms_eps_sqrt']:.3e} ; max|ε|={d['max_eps']:.3e} ; "
                     f"budget(T_N)≈{d['budget']:.3e} ; max |ε|/(budget·x) = {d['max_ratio_proven_linear']:.3e} "
                     f"(forme démontrée Lean ; valeur du budget estimée) ; max |ε|/(budget·√x) = {d['max_ratio_budget_sqrt']:.3e}")
lines.append(f"\ndurée {time.time() - t0:.1f} s")
open(os.path.join(OUT, "e197_output.md"), "w").write("\n".join(lines) + "\n")
print("\n".join(lines))
