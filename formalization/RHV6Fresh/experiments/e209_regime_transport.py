#!/usr/bin/env python3
"""E209 — Invariants du passage entre zéros ON consécutifs (mission E208–E211, 2026-10-13).

Pour chaque paire consécutive (T_n, T_{n+1}) des 300 premiers zéros (hauteurs publiées d'Odlyzko ; 4999 passages pour les
invariants de hauteur seule) : hauteurs, écart, variation du comptage total, variation du comptage par changements de
signe de Z, nombre de points de la fibre, multiplicité (numérique), structure miroir, Δθ/π, ΔS, intervalle de Gram,
événement grammatical (classe mod 6 de l'écart de premiers au rang n), contacts des Tours (C_k de ligne, extrema D_k,
pas π/T) et leurs variations. Relations testées SANS utiliser β = 1/2 dans leur définition :
  R1  ΔN = nombre de changements de signe de Z dans ]T_n, T_{n+1}]           (observation ; = « ON et simple » ⟹ pas une loi)
  R2  Δθ/π ∈ ]0, 2[ sur chaque passage                                        (observation ; violée en général, Gram)
  R3  |S(T)| < 1 sur la plage                                                 (observation ; S est non bornée)
  R4  pas π/T strictement contracté, contacts emboîtés à k ≥ 1                (THÉORÈME, toute position radiale)
  R5  rang + 1 et premier partagé (M^Z = M, EV + 1)                           (THÉORÈME, toute position radiale)
  R6  classe mod 6 de l'événement contre Δθ/π et ΔS                           (corrélation ≈ 0 attendue)
Une corrélation observée n'est jamais présentée comme un invariant démontré. Rien ici ne fixe la position radiale.
"""
import os, json, csv, time
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e209_regime_transport"); os.makedirs(OUT, exist_ok=True)
mp.mp.dps = 15; t0 = time.time()
TS = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))
NZ = 300; T = TS[:NZ]
G = np.load(os.path.join(HERE, "e208_on_regime_anchor", "e208_zgrid.npz")); tg, Zg, thg = G["t"], G["Z"], G["theta"]
sign_idx = np.where(np.sign(Zg[:-1]) * np.sign(Zg[1:]) < 0)[0]
sign_pos = []
for i in sign_idx:  # raffinement par bissection (comme E208)
    a, b = float(tg[i]), float(tg[i + 1]); fa = Zg[i]
    for _ in range(40):
        m = 0.5 * (a + b); fm = float(mp.siegelz(m))
        if np.sign(fm) == np.sign(fa): a, fa = m, fm
        else: b = m
    sign_pos.append(0.5 * (a + b))
sign_pos = np.array(sign_pos)

lines, checks = [], []
def P(s=""): lines.append(s); print(s)
def check(name, ok, detail=""):
    checks.append((name, bool(ok), detail)); P(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f" — {detail}" if detail else ""))
P("# E209 — invariants du passage entre zéros ON consécutifs\n")

# premiers et grammaire mod 6
def primes_upto(n):
    s = np.ones(n + 1, dtype=bool); s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = False
    return np.nonzero(s)[0]
PR = primes_upto(60000)
def gap_class(g):  # g = 6m + a, a ∈ {0, 2, 4} (écarts pairs après 3)
    return int(g % 6)

def theta(t): return float(mp.siegeltheta(float(t)))
rows = []
for n in range(NZ - 1):
    Te, Tl = float(T[n]), float(T[n + 1]); gap = Tl - Te
    dN = 1  # hauteurs publiées distinctes : un point par hauteur (vérifié ci-dessous)
    dN0 = int(np.sum((sign_pos > Te + 1e-9) & (sign_pos <= Tl + 1e-9)))
    th_e, th_l = theta(Te), theta(Tl); dth = (th_l - th_e) / np.pi
    dS = dN - dth
    # intervalle de Gram contenant T_l : indice m avec θ ∈ [mπ, (m+1)π[
    gram_m = int(np.floor(th_l / np.pi))
    # grammaire : rang n+1 → premiers p_{n+1}, p_{n+2} (Occ(l) = p_min(e), M^Z = M : indices Lean, rang 1 = index 0)
    p_e, p_l = int(PR[n + 1]), int(PR[n + 2]); g = p_l - p_e; cls = gap_class(g)
    # Tours : pas, contacts de ligne C_k = exp((arctan 2T + kπ)/T), extrema D_k = exp((π/2 + kπ)/T) (aveugles à β)
    pitch_e, pitch_l = np.pi / Te, np.pi / Tl
    phi_e, phi_l = np.arctan(2 * Te), np.arctan(2 * Tl)
    C_e = [np.exp((phi_e + k * np.pi) / Te) for k in range(4)]; C_l = [np.exp((phi_l + k * np.pi) / Tl) for k in range(4)]
    D_e = [np.exp((np.pi / 2 + k * np.pi) / Te) for k in range(4)]; D_l = [np.exp((np.pi / 2 + k * np.pi) / Tl) for k in range(4)]
    nested = all(C_l[k] < C_e[k] for k in range(1, 4))
    dZ = float(mp.diff(lambda x: mp.siegelz(x), Tl))
    rows.append(dict(rang_e=n + 1, rang_l=n + 2, T_e=Te, T_l=Tl, ecart=gap, dN=dN, dN0_signes=dN0, points_fibre=1,
                     mult_num=1 if abs(dZ) > 1e-6 else 0, miroir="= soi", dtheta_pi=dth, dS=dS, gram_m=gram_m,
                     p_e=p_e, p_l=p_l, g=g, classe6=cls, pitch_e=pitch_e, pitch_l=pitch_l, ratio_pitch=pitch_l / pitch_e,
                     phi_e=phi_e, phi_l=phi_l, C1_e=C_e[1], C1_l=C_l[1], D1_e=D_e[1], D1_l=D_l[1], emboite_k1_3=int(nested),
                     log_offset_e=np.log(D_e[1] / C_e[1]), log_offset_l=np.log(D_l[1] / C_l[1])))
with open(os.path.join(OUT, "e209_passages_1_300.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0].keys())); w.writeheader(); w.writerows(rows)

dth = np.array([r["dtheta_pi"] for r in rows]); dS = np.array([r["dS"] for r in rows]); cls = np.array([r["classe6"] for r in rows])
dN0 = np.array([r["dN0_signes"] for r in rows]); ratio = np.array([r["ratio_pitch"] for r in rows])
check("Hauteurs publiées strictement croissantes : un point par hauteur sur 4999 passages (fibre numérique = 1)",
      np.all(np.diff(TS) > 0), f"écart min {np.min(np.diff(TS)):.4f}")
check("R1 : ΔN = ΔN₀(signes) = 1 sur 299/299 passages (observation)", np.all(dN0 == 1), f"{int(np.sum(dN0 == 1))}/299")
check("R2 : 0 < Δθ/π < 2 sur les 299 passages (observation)", np.all((dth > 0) & (dth < 2)), f"min {dth.min():.3f}, max {dth.max():.3f}")
viol = int(np.sum(np.abs(dth - 1) > 0.5))
P(f"R2 bis : |Δθ/π − 1| > 1/2 sur {viol}/299 passages (irrégularités de Gram ; aucune loi)")
check("R3 : |ΔS| < 1 sur les 299 passages (observation)", np.all(np.abs(dS) < 1), f"max |ΔS| {np.abs(dS).max():.3f}")
check("R4 : pas π/T contracté et contacts C_k emboîtés (k = 1..3) sur 299/299 (théorème, toute position radiale)",
      np.all(ratio < 1) and all(r["emboite_k1_3"] for r in rows))
check("R5 : rang + 1 et premier partagé p_min(e) = Occ(l) par construction (théorème M^Z = M, EV + 1)",
      all(r["p_l"] > r["p_e"] for r in rows))
# R6 : classe mod 6 contre Δθ/π et ΔS
corr6 = np.corrcoef(cls, dth)[0, 1]; corr6S = np.corrcoef(cls, dS)[0, 1]
check("R6 : |corr(classe mod 6, Δθ/π)| < 0,15 et |corr(classe, ΔS)| < 0,15 (la grammaire n'ordonne pas le passage)",
      abs(corr6) < 0.15 and abs(corr6S) < 0.15, f"{corr6:.3f}, {corr6S:.3f}")
# hauteur seule sur 4999 passages
gaps = np.diff(TS); th_all = np.array([theta(t) for t in TS[:1000]]); dth_all = np.diff(th_all) / np.pi
check("Sur 999 passages, Δθ/π sort de ]0, 2[ au moins une fois : R2 n'est pas une loi (observation étendue)",
      not np.all((dth_all > 0) & (dth_all < 2)), f"min {dth_all.min():.3f}, max {dth_all.max():.3f}")
P(f"Δθ/π : moyenne {dth.mean():.4f} (≈ 1 par Riemann–von Mangoldt), écart-type {dth.std():.3f}")
P(f"Décalage extremum–contact log(D₁/C₁) = (π/2 − arctan 2T)/T : {rows[0]['log_offset_e']:.5f} à T₁, {rows[-1]['log_offset_l']:.6f} à T₃₀₀ ;")
P("  il vaut arctan(1/(2T))/T pour un membre ON (`extremum_contact_offset`) ; sa valeur pour β ≠ 1/2 est arctan(β/T)/T : lire β exige")
P("  une précision ε < (1/2 − β)/(2(T² + 1/4)) (`offset_reading_separates`, E207) ; aucune lecture indépendante des zéros ne l'atteint.")
P("\nCe qui serait candidat à une loi de conservation : une relation définie sans la conclusion ON et globalement démontrable.")
P("- R4, R5 sont démontrées mais AVEUGLES à la position radiale (vraies pour toute β).")
P("- R1, R2, R3 sont définies sans β mais ne sont pas des lois : R1 ⟺ (ON ∧ simple) sur l'intervalle ; R2 est violée (Gram) ;")
P("  R3 est fausse à l'infini (S non bornée, Selberg). Aucune n'a de possibilité de preuve globale indépendante de RH.")

def save(fig, name):
    fig.savefig(os.path.join(OUT, name + ".png"), dpi=150, bbox_inches="tight"); fig.savefig(os.path.join(OUT, name + ".svg"), bbox_inches="tight"); plt.close(fig)
# Figure A : Δθ/π et ΔS par passage
fig, axes = plt.subplots(2, 2, figsize=(14, 8))
ax = axes[0, 0]; ax.plot(range(2, NZ + 1), dth, ".-", lw=0.5, ms=3); ax.axhline(1, color="k", lw=0.5); ax.axhline(0.5, color="gray", ls=":"); ax.axhline(1.5, color="gray", ls=":")
ax.set_title("Δθ/π par passage (T_n → T_{n+1})"); ax.set_xlabel("rang d'arrivée"); ax.grid(alpha=0.3)
ax = axes[0, 1]; ax.plot(range(2, 13), dth[:11], "o-"); ax.axhline(1, color="k", lw=0.5); ax.set_title("gros plan : passages vers les rangs 2–12"); ax.grid(alpha=0.3)
for i in range(11): ax.text(i + 2, dth[i] + 0.02, f"g={rows[i]['g']}", fontsize=7, ha="center")
ax = axes[1, 0]; ax.plot(range(2, NZ + 1), dS, ".-", lw=0.5, ms=3); ax.axhline(0, color="k", lw=0.5); ax.set_title("ΔS = ΔN − Δθ/π par passage"); ax.grid(alpha=0.3)
ax = axes[1, 1]
for c, col in zip((0, 2, 4), ("#1f77b4", "#ff7f0e", "#2ca02c")):
    m = cls == c; ax.scatter(np.arange(2, NZ + 1)[m], dS[m], s=10, color=col, label=f"classe {c} (écart ≡ {c} mod 6)")
ax.axhline(0, color="k", lw=0.5); ax.legend(fontsize=8); ax.set_title(f"ΔS par classe mod 6 de l'événement premier (corr {corr6S:.3f})"); ax.grid(alpha=0.3)
fig.suptitle("E209 — Figure A : phase θ, argument S et grammaire sur chaque passage (aucune relation ne lit β)")
save(fig, "e209_figA_phase_argument_grammaire")
# Figure B : contacts et extrema des Tours de ligne, emboîtement
fig, axes = plt.subplots(1, 2, figsize=(14, 5))
ax = axes[0]
for k in range(4):
    ax.plot(range(1, NZ + 1), [np.exp((np.arctan(2 * t) + k * np.pi) / t) for t in T], lw=1, label=f"C_{k} (contact de ligne)")
    ax.plot(range(1, NZ + 1), [np.exp((np.pi / 2 + k * np.pi) / t) for t in T], lw=0.7, ls="--", label=f"D_{k} (extremum, aveugle à β)")
ax.set_yscale("log"); ax.set_xlabel("rang"); ax.set_title("contacts C_k et extrema D_k par rang : décroissants, emboîtés (théorème)"); ax.legend(fontsize=6, ncol=2); ax.grid(alpha=0.3)
ax = axes[1]; ax.plot(range(2, NZ + 1), ratio, ".-", ms=3, lw=0.5); ax.set_title("rapport des pas π/T_{n+1} / π/T_n < 1 (contraction, théorème)"); ax.grid(alpha=0.3)
fig.suptitle("E209 — Figure B : géométrie des Tours sur les passages (toute position radiale)")
save(fig, "e209_figB_contacts_tours")
# Figure C : ΔN contre signes, écarts
fig, axes = plt.subplots(1, 3, figsize=(15, 4))
axes[0].bar(range(2, NZ + 1), dN0, width=1, color="#ff7f0e"); axes[0].set_ylim(0, 2); axes[0].set_title("ΔN₀ (changements de signe de Z) par passage ; ΔN = 1 partout")
axes[1].hist(gaps[:299], bins=40, color="#1f77b4"); axes[1].set_title("écarts T_{n+1} − T_n (1–300)")
axes[2].scatter(gaps[:299], dth, s=8); axes[2].set_xlabel("écart"); axes[2].set_ylabel("Δθ/π"); axes[2].set_title("Δθ/π contre écart (densité locale)")
for a in axes: a.grid(alpha=0.3)
fig.suptitle("E209 — Figure C : comptage, signes et écarts par passage")
save(fig, "e209_figC_comptage_ecarts")

json.dump(dict(passages=NZ - 1, R1_all_one=bool(np.all(dN0 == 1)), dtheta_min=float(dth.min()), dtheta_max=float(dth.max()),
               dtheta_mean=float(dth.mean()), gram_irregular=viol, max_abs_dS=float(np.abs(dS).max()), corr_class_dtheta=float(corr6),
               corr_class_dS=float(corr6S), pitch_ratio_max=float(ratio.max()), runtime_s=time.time() - t0),
          open(os.path.join(OUT, "e209_metrics.json"), "w"), indent=1)
npass = sum(1 for _, ok, _ in checks if ok)
P(f"\nRÉSULTAT : {npass} PASS, {len(checks) - npass} FAIL ; durée {time.time() - t0:.0f} s")
open(os.path.join(OUT, "e209_output.md"), "w").write("\n".join(lines) + "\n")
