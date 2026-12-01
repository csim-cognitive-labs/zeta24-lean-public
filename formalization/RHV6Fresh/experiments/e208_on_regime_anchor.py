#!/usr/bin/env python3
"""E208 — Ancrage du régime ON et premiers passages (mission E208–E211, 2026-10-13).

Registre des premiers zéros, comptage total N(T), comptage sur la ligne lu par les changements de signe de la fonction de
Hardy Z, défaut D(T) = N − N₀, intervalles de certification, structure miroir et multiplicités. Trois statuts séparés :
  * DÉMONTRÉ (Lean, axiomes standard) : N(15) = 1, N(22) = 2, N(28) = 3 ; les trois premiers membres sont ON et simples
    (`upperCountWithMultiplicity_fifteen`, `_twentytwo`, `_twentyeight`, `first_three_zeros_control`) ;
    D(T) = 2W(T) ≥ 0 croissant (`zeroCountDeficit_eq`, `zeroCountDeficit_mono`) ; la contribution hors ligne d'une fibre est
    paire (`offLine_fiber_contribution_even`).
  * CERTIFIÉ HORS LEAN (Arb, E176/E185) : N(14, 17, 23, 28) = 0, 1, 2, 3 ; liste exhaustive sous 543,09 (E174).
  * NUMÉRIQUE (mpmath, ce script) : N(T) par la méthode de Turing de mpmath (`nzeros`), changements de signe de Z sur une
    grille, points de Gram, S(T) = N(T) − θ(T)/π − 1. Aucune de ces valeurs n'est une certification.
Z(t) = e^{iθ(t)} ζ(1/2 + it) est réelle ; un changement de signe prouve un zéro ON d'ordre impair dans l'intervalle ;
l'absence de changement de signe ne prouve pas l'absence de zéro (`onLine_member_of_sign_change` : détecteur par existence).
"""
import os, json, csv, time
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e208_on_regime_anchor")
os.makedirs(OUT, exist_ok=True)
mp.mp.dps = 15
t0 = time.time()

TS = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))
NZ = 300
T = TS[:NZ]
TMAX = float(T[-1]) + 1.0

lines = []
checks = []
def P(s=""):
    lines.append(s); print(s)
def check(name, ok, detail=""):
    checks.append((name, bool(ok), detail))
    P(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f" — {detail}" if detail else ""))

P("# E208 — ancrage du régime ON et premiers passages\n")

# ---------------------------------------------------------------- 1. grille de Z et θ
P("## 1. Fonction de Hardy sur une grille (numérique)")
step = 0.01
tg = np.arange(0.5, TMAX, step)
Zg = np.array([float(mp.siegelz(float(t))) for t in tg])
thg = np.array([float(mp.siegeltheta(float(t))) for t in tg])
np.savez(os.path.join(OUT, "e208_zgrid.npz"), t=tg, Z=Zg, theta=thg)
sign_idx = np.where(np.sign(Zg[:-1]) * np.sign(Zg[1:]) < 0)[0]
# raffinement de chaque changement de signe par bissection
sign_pos = []
for i in sign_idx:
    a, b = float(tg[i]), float(tg[i + 1])
    fa = Zg[i]
    for _ in range(40):
        m = 0.5 * (a + b); fm = float(mp.siegelz(m))
        if np.sign(fm) == np.sign(fa): a, fa = m, fm
        else: b = m
    sign_pos.append(0.5 * (a + b))
sign_pos = np.array(sign_pos)
P(f"grille : pas {step}, {len(tg)} points jusqu'à {TMAX:.2f} ; {len(sign_pos)} changements de signe de Z")
check("Nombre de changements de signe de Z sous T_300 + 1 = 300", len(sign_pos) == NZ, f"{len(sign_pos)}")
err = np.max(np.abs(sign_pos[:NZ] - T)) if len(sign_pos) >= NZ else np.inf
check("Chaque changement de signe coïncide avec une hauteur publiée (écart max ≤ 1e-7)", err <= 1e-7, f"écart max {err:.2e}")

# ---------------------------------------------------------------- 2. comptage total N(T) (Turing, mpmath) aux milieux
P("\n## 2. Comptage total aux milieux entre zéros consécutifs (mpmath `nzeros`, numérique)")
mids = np.concatenate(([T[0] / 2], 0.5 * (T[:-1] + T[1:]), [T[-1] + 0.5]))
Nmid = np.array([int(mp.nzeros(float(m))) for m in mids])
expected = np.arange(0, NZ + 1)
check("N(milieu_n) = n pour n = 0..300 (comptage total = rang)", np.all(Nmid == expected),
      f"écarts {int(np.sum(Nmid != expected))}")
# N₀ lu par les changements de signe (borne inférieure de N₀ avec multiplicité, exacte si zéros simples)
N0mid = np.array([int(np.sum(sign_pos <= m)) for m in mids])
Dmid = Nmid - N0mid
check("D(milieu_n) = N − N₀(signes) = 0 pour n = 0..300", np.all(Dmid == 0), f"max {int(Dmid.max())}")

# valeurs certifiées / démontrées aux coupures
cuts = {14: 0, 15: 1, 17: 1, 22: 2, 23: 2, 28: 3}
Ncuts = {c: int(mp.nzeros(c)) for c in cuts}
check("Coupures : N(14,15,17,22,23,28) = 0,1,1,2,2,3 (Lean : 15, 22, 28 ; Arb E176 : 14, 17, 23, 28)",
      all(Ncuts[c] == v for c, v in cuts.items()), str(Ncuts))

# ---------------------------------------------------------------- 3. S(T), points de Gram
P("\n## 3. Argument S(T) = N(T) − θ(T)/π − 1 et points de Gram (numérique)")
# N(T) sur la grille par comptage des hauteurs publiées (identique à nzeros aux milieux, vérifié ci-dessus)
Ng = np.searchsorted(T, tg, side="right")
Sg = Ng - thg / np.pi - 1.0
Smax = float(np.max(np.abs(Sg[tg > 20])))
P(f"max |S(T)| sur ]20, {TMAX:.1f}] : {Smax:.3f}")
i_over = np.where((np.abs(Sg) > 1.0) & (tg > 20))[0]
P(f"|S(T)| dépasse 1 pour la première fois en T ≈ {tg[i_over[0]]:.2f}" if len(i_over) else "|S(T)| ≤ 1 sur la plage")
check("|S(T)| < 3/2 sur ]20, T_300 + 1], et |S| > 1 atteint (observation : aucune borne en 1 ne tient)", Smax < 1.5 and len(i_over) > 0, f"max {Smax:.3f}")
# points de Gram g_n : θ(g_n) = nπ, n ≥ -1
gram = []
for n in range(-1, 320):
    target = n * np.pi
    idx = np.where((thg[:-1] - target) * (thg[1:] - target) < 0)[0]
    if len(idx) == 0: continue
    i = idx[0]; a, b = float(tg[i]), float(tg[i + 1]); fa = thg[i] - target
    for _ in range(40):
        m = 0.5 * (a + b); fm = float(mp.siegeltheta(m)) - target
        if fm * fa > 0: a, fa = m, fm
        else: b = m
    gram.append((n, 0.5 * (a + b)))
gram = [(n, g) for n, g in gram if g > 7]
gram_n = np.array([n for n, g in gram]); gram_t = np.array([g for n, g in gram])
# loi de Gram : (-1)^n Z(g_n) > 0
Zgram = np.array([float(mp.siegelz(float(g))) for g in gram_t])
gram_ok = ((-1.0) ** gram_n) * Zgram > 0
P(f"points de Gram : {len(gram)} (n = {gram_n.min()}..{gram_n.max()}) ; loi de Gram vérifiée sur {int(gram_ok.sum())}/{len(gram)}")
check("La loi de Gram est VIOLÉE au moins une fois sous T_300 (elle n'est pas une loi)", not np.all(gram_ok),
      f"{int((~gram_ok).sum())} violations, première en n = {int(gram_n[~gram_ok][0]) if (~gram_ok).any() else -1}")

# ---------------------------------------------------------------- 4. registre des premiers zéros
P("\n## 4. Registre des premiers zéros (statut de chaque colonne dans l'en-tête)")
reg_rows = []
for n in range(NZ):
    Tn = float(T[n])
    # intervalle de certification par changement de signe : Z(Tn − h)·Z(Tn + h) < 0
    h = 1e-6
    za, zb = float(mp.siegelz(Tn - h)), float(mp.siegelz(Tn + h))
    bracket = za * zb < 0
    dZ = float(mp.diff(lambda x: mp.siegelz(x), Tn))
    # structure miroir : β = 1/2 lu sur le changement de signe (ON d'ordre impair) ; miroir = soi
    # multiplicité : Z'(T) ≠ 0 ⟹ simple (numérique) ; aucune multiplicité n'est certifiée par ce script
    Nn = int(np.sum(T <= Tn))
    th = float(mp.siegeltheta(Tn)) / np.pi + 1.0
    reg_rows.append(dict(rang=n + 1, T=Tn, Z_signe_change=int(bracket), Z_prime=dZ, simple_numerique=int(abs(dZ) > 1e-6),
                         N_total=Nn, N0_signes=int(np.sum(sign_pos <= Tn + 1e-9)), D=Nn - int(np.sum(sign_pos <= Tn + 1e-9)),
                         theta_pi_plus_1=th, S=Nn - th, miroir="= soi (ON)",
                         statut=("LEAN" if n < 3 else ("ARB_E174" if Tn < 543.0857 else "NUMERIQUE"))))
with open(os.path.join(OUT, "e208_registre_zeros.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(reg_rows[0].keys())); w.writeheader(); w.writerows(reg_rows)
check("Chaque hauteur publiée (1..300) est encadrée par un changement de signe de Z (zéro ON d'ordre impair)",
      all(r["Z_signe_change"] for r in reg_rows))
check("Z'(T_n) ≠ 0 pour n = 1..300 (simplicité numérique, non certifiée ici)", all(r["simple_numerique"] for r in reg_rows),
      f"min |Z'| = {min(abs(r['Z_prime']) for r in reg_rows):.3e}")
check("D(T_n) = 0 aux 300 premières hauteurs", all(r["D"] == 0 for r in reg_rows))

# ---------------------------------------------------------------- 5. ce qui rend D nul sur chaque intervalle certifié
P("\n## 5. Lecture : ce qui rend D(T) = 0 sur chaque intervalle")
P("- Sur [0, 15], [0, 22], [0, 28] : Lean démontre N = 1, 2, 3 ; chaque pas de comptage vaut UN ; une rupture coûterait DEUX")
P("  (`lowCount_eq_zero_of_count_step`). Donc W = 0 et D = 0 : c'est la PARITÉ du pas (membre bas + miroir) qui ferme, pas la")
P("  lecture de la ligne. N₀ n'y est jamais lu directement.")
P("- Sur ]28, 543] : la liste exhaustive d'E174 (Arb) et les changements de signe donnent N = N₀(signes) numériquement ;")
P("  aucune de ces égalités n'est un théorème du dépôt.")
P("- Propriété exacte qui annule D sur un intervalle (démontrée comme CARACTÉRISATION) : `counting_increment_eq_iff_noOffInInterval` :")
P("  ΔD(T, U) = 0 ⟺ aucun membre hors ligne de hauteur dans ]T, U]. Elle ne dérive rien ; elle dit ce qu'il faut interdire.")

# ---------------------------------------------------------------- figures
def save(fig, name):
    fig.savefig(os.path.join(OUT, name + ".png"), dpi=150, bbox_inches="tight")
    fig.savefig(os.path.join(OUT, name + ".svg"), bbox_inches="tight")
    plt.close(fig)

# Figure A : N, N₀(signes), D avec gros plans
fig, axes = plt.subplots(2, 3, figsize=(15, 8))
def stepplot(ax, lo, hi, title):
    m = (tg >= lo) & (tg <= hi)
    N0g = np.searchsorted(sign_pos, tg, side="right")
    ax.step(tg[m], Ng[m], where="post", color="#1f77b4", lw=1.8, label="N(T) total (Turing)")
    ax.step(tg[m], N0g[m], where="post", color="#ff7f0e", lw=1.0, ls="--", label="N₀(T) par changements de signe de Z")
    ax.step(tg[m], (Ng - N0g)[m], where="post", color="#d62728", lw=1.2, label="D(T) = N − N₀")
    for k in range(NZ):
        if lo <= T[k] <= hi: ax.axvline(T[k], color="gray", lw=0.4, alpha=0.5)
    ax.set_title(title); ax.set_xlabel("T"); ax.grid(alpha=0.3)
stepplot(axes[0, 0], 13.6, 14.6, "gros plan T₁ = 14,1347"); stepplot(axes[0, 1], 20.5, 21.5, "gros plan T₂ = 21,0220")
stepplot(axes[0, 2], 24.5, 25.5, "gros plan T₃ = 25,0109"); stepplot(axes[1, 0], 0.5, 51, "dix premiers zéros")
stepplot(axes[1, 1], 0.5, 240, "zéros 1–100"); stepplot(axes[1, 2], 0.5, TMAX, "zéros 1–300")
axes[0, 0].legend(fontsize=7, loc="upper left")
for c in (15, 22, 28):
    axes[1, 0].axvline(c, color="green", lw=1.0, ls=":"); axes[1, 0].text(c, 0.3, f"N({c}) Lean", rotation=90, fontsize=7, color="green")
fig.suptitle("E208 — Figure A : comptage total, comptage sur la ligne par les signes de Z, défaut D(T)")
save(fig, "e208_figA_comptages_defaut")

# Figure B : Z(t), changements de signe (cercles) et événements de comptage (traits), séparés
fig, axes = plt.subplots(2, 3, figsize=(15, 7))
def zplot(ax, lo, hi, title):
    m = (tg >= lo) & (tg <= hi)
    ax.plot(tg[m], Zg[m], color="#1f77b4", lw=1.0, label="Z(t)")
    ax.axhline(0, color="k", lw=0.5)
    sp = sign_pos[(sign_pos >= lo) & (sign_pos <= hi)]
    ax.scatter(sp, np.zeros_like(sp), s=40, facecolors="none", edgecolors="#ff7f0e", label="changement de signe de Z")
    for k in range(NZ):
        if lo <= T[k] <= hi: ax.axvline(T[k], color="#d62728", lw=0.6, alpha=0.6)
    gm = (gram_t >= lo) & (gram_t <= hi)
    ax.scatter(gram_t[gm], Zgram[gm], s=12, color="green", marker="s", label="points de Gram")
    ax.set_title(title); ax.grid(alpha=0.3)
zplot(axes[0, 0], 13.6, 14.6, "T₁ : signe de Z, événement de comptage (trait)")
zplot(axes[0, 1], 20.5, 21.5, "T₂"); zplot(axes[0, 2], 24.5, 25.5, "T₃")
zplot(axes[1, 0], 0.5, 51, "dix premiers zéros"); zplot(axes[1, 1], 100, 130, "zéros autour de T = 100–130")
zplot(axes[1, 2], 400, 420, "zéros autour de T = 400–420 (loi de Gram violée visible)")
axes[0, 0].legend(fontsize=7)
fig.suptitle("E208 — Figure B : fonction de Hardy, changements de signe (cercles) et événements de comptage (traits), affichés séparément")
save(fig, "e208_figB_hardy_signes_evenements")

# Figure C : S(T) et parité
fig, axes = plt.subplots(1, 3, figsize=(15, 4))
axes[0].plot(tg, Sg, lw=0.6, color="#1f77b4"); axes[0].axhline(0, color="k", lw=0.5)
axes[0].axhline(0.5, color="gray", ls=":"); axes[0].axhline(-0.5, color="gray", ls=":")
axes[0].set_title("S(T) = N(T) − θ(T)/π − 1 (numérique)"); axes[0].set_xlabel("T"); axes[0].grid(alpha=0.3)
m = (tg >= 10) & (tg <= 60)
axes[1].plot(tg[m], Sg[m], lw=1.0, color="#1f77b4"); axes[1].axhline(0, color="k", lw=0.5)
for c, v in cuts.items():
    axes[1].axvline(c, color="green", lw=0.8, ls=":"); axes[1].text(c, 0.45, f"N={v}", fontsize=7, color="green")
axes[1].set_title("gros plan 10–60 : coupures démontrées (Lean 15, 22, 28) et certifiées (Arb 14, 17, 23)"); axes[1].grid(alpha=0.3)
axes[2].hist(Sg[tg > 20], bins=60, color="#1f77b4")
axes[2].set_title("histogramme de S(T) (20 < T ≤ T_300+1)"); axes[2].set_xlabel("S")
fig.suptitle("E208 — Figure C : argument S(T), coupures de certification, parité N ≡ N₀ (mod 2)")
save(fig, "e208_figC_argument_coupures")

# Figure D : intervalles de certification et structure miroir (trois premiers zéros)
fig, ax = plt.subplots(figsize=(12, 4))
for i, (lo, hi, lab, col) in enumerate([(0, 15, "Lean N(15)=1", "#2ca02c"), (15, 22, "Lean N(22)−N(15)=1", "#2ca02c"),
                                        (22, 28, "Lean N(28)−N(22)=1", "#2ca02c"), (28, 543.0857, "Arb E174 (externe)", "#ff7f0e"),
                                        (543.0857, TMAX, "numérique seul", "#d62728")]):
    ax.barh(0, hi - lo, left=lo, height=0.5, color=col, alpha=0.5)
    ax.text(0.5 * (lo + hi) if hi < 100 else lo + 20, 0.0, lab, ha="center", va="center", fontsize=8, rotation=0)
for k in range(3):
    ax.plot([T[k]], [0.6], marker="o", color="k"); ax.text(T[k], 0.75, f"ρ{k+1} = ½ + {T[k]:.4f}i\nmiroir = soi", ha="center", fontsize=7)
ax.set_xlim(0, 120); ax.set_ylim(-0.6, 1.3); ax.set_yticks([]); ax.set_xlabel("T")
ax.set_title("E208 — Figure D : statut de certification par tranche de hauteur ; structure miroir des trois premiers zéros")
save(fig, "e208_figD_certification_miroir")

# ---------------------------------------------------------------- JSON
metrics = dict(nzeros=NZ, grid_step=step, sign_changes=int(len(sign_pos)), max_sign_pos_error=float(err),
               N_at_cuts=Ncuts, max_abs_S_above_20=Smax, gram_points=int(len(gram)), gram_violations=int((~gram_ok).sum()),
               D_max_midpoints=int(Dmid.max()), min_abs_Zprime=float(min(abs(r["Z_prime"]) for r in reg_rows)),
               statuts=dict(LEAN="N(15)=1, N(22)=2, N(28)=3, trois premiers ON simples",
                            ARB="N(14,17,23,28)=0,1,2,3 (E176) ; liste exhaustive < 543,0857 (E174)",
                            NUMERIQUE="nzeros mpmath, signes de Z, Gram, S(T)"),
               runtime_s=time.time() - t0)
json.dump(metrics, open(os.path.join(OUT, "e208_metrics.json"), "w"), indent=1)
npass = sum(1 for _, ok, _ in checks if ok)
P(f"\nRÉSULTAT : {npass} PASS, {len(checks) - npass} FAIL ; durée {time.time() - t0:.0f} s")
open(os.path.join(OUT, "e208_output.md"), "w").write("\n".join(lines) + "\n")
