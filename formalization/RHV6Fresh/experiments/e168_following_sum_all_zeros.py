"""E168 (audit de solution, repris le 2026-10-05) : TOUS les zéros suivants, ensemble.
Objet : followingSum(H, x) = somme sur les zéros de hauteur |Im| > H de  -x^rho / (rho (rho+1))
(contributions lissées du reste, OnLineBetaEqPrevious.lean), H = hauteur du zéro engagé T_n.
A. zêta (zéros publiés, tous en ligne) : sup de |somme| / sqrt(x) par décade.
B. même somme, le zéro suivant T_n+1 remplacé par une paire HYPOTHÉTIQUE 1/2 -+ d à la même hauteur.
C. horizon d'amplitude : x où le seul membre haut de la paire égale tout le budget en ligne des suivants.
LIMITES : somme tronquée à 5000 zéros (la queue au-delà est omise : le budget en ligne est sous-estimé, donc les
horizons de C aussi) ; C compare des amplitudes, ce n'est pas un franchissement certifié de la somme ; A et B sont
des sup sur une grille finie, pas des bornes.
"""
import os, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
T = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")) if l.strip()])
out = []
def fsum(betas, heights, u):
    # 2 Re sum  -e^{u rho}/(rho(rho+1)) / e^{u/2}   (paire conjuguée), u = log x
    rho = betas + 1j * heights
    c = -1.0 / (rho * (rho + 1))
    return 2 * np.real((c[None, :] * np.exp(u[:, None] * (rho[None, :] - 0.5))).sum(axis=1))
decades = np.arange(1, 13)
out.append("A/B. sup par décade de |somme des suivants| / sqrt(x), zéro engagé = T_n, x de 10^1 à 10^13")
for n in [0, 9, 99]:
    H = T[n]; foll = T[n + 1:]
    out.append(f"-- zéro engagé n = {n+1}, T = {H:.4f} ; suivants : {len(foll)} zéros")
    hdr = "décade          | " + " | ".join(f"1e{k:<2d}" for k in decades)
    out.append(hdr)
    for label, d in [("zêta (en ligne)", 0.0), ("paire d = 0,1", 0.1), ("paire d = 0,3", 0.3)]:
        if d == 0.0:
            b = np.full(len(foll), 0.5); h = foll
        else:
            b = np.concatenate([[0.5 - d, 0.5 + d], np.full(len(foll) - 1, 0.5)]); h = np.concatenate([[foll[0], foll[0]], foll[1:]])
        row = []
        for k in decades:
            u = np.linspace(k * np.log(10), (k + 1) * np.log(10), 4000)
            row.append(np.max(np.abs(fsum(b, h, u))))
        out.append(f"{label:<15s} | " + " | ".join(f"{v:.2e}"[:4] + f"{v:.2e}"[-4:] if False else f"{v:8.2e}" for v in row))
out.append("")
out.append("C. horizon d'amplitude sur 4998 passages : x* tel que x*^d / |rho_l (rho_l+1)| = somme des 1/|rho (rho+1)| de tous les suivants en ligne (tronquée)")
absc = 1.0 / (np.hypot(0.5, T) * np.hypot(1.5, T))
tail = np.cumsum(absc[::-1])[::-1]          # tail[i] = sum_{j>=i}
N = 4998
out.append("d    | log10 x* médiane | min | max")
for d in [0.1, 0.3, 0.49]:
    Tl = T[1:N + 1]
    budget = tail[1:N + 1]                   # tous les suivants de T_n, à partir de T_n+1
    own = 1.0 / (np.hypot(0.5 + d, Tl) * np.hypot(1.5 + d, Tl))
    lx = np.log10(budget / own) / d
    out.append(f"{d:<4g} | {np.median(lx):.2f} | {np.min(lx):.2f} | {np.max(lx):.2f}")
out.append("")
out.append("Lecture : dans zêta la somme de tous les suivants reste de l'ordre de sqrt(x) sur la grille ; avec une paire hypothétique,")
out.append("elle croît comme x^d : pour tout d > 0 il existe un horizon fini, aucune 'place' ne subsiste face à une borne de la SOMME.")
txt = "\n".join(out); print(txt)
open(os.path.join(HERE, "e168_following_sum_all_zeros_output.md"), "w").write("```\n" + txt + "\n```\n")
