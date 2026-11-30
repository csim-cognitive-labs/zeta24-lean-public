#!/usr/bin/env python3
"""E156 — contrôle ciblé (auteur, 2026-10-02) : le poids exact Λ(p), dans la formule non mise au carré, porte-t-il
une orientation du demi-tour liée à l'ordre algébrique C⁻ < p < C⁺ ? Flux signé d'une cellule exacte
G_k = Σ_{C_k < n ≤ C_{k+1}} w(n) − (masse du fond), comparé au flux orienté du terme propre
F_k = 2(−1)^k (C_{k+1}^β + C_k^β)/|ρ| (incrément compilé, signe alterné par cellule). ζ (Tour de ligne) contre le
monde témoin W_δ = ζ(s−δ)ζ(s+δ) (Tour de son membre 1/2 + δ, paquet miroir compris) et contre la Tour translatée
(β = 0,4, poids de ζ)."""
import math, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
T = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()])
XMAX = 10 ** 6
s = np.ones(XMAX + 1, bool); s[:2] = False
for i in range(2, int(XMAX ** .5) + 1):
    if s[i]: s[i * i::i] = False
ev, lw = [], []
for p in np.nonzero(s)[0]:
    q = int(p)
    while q <= XMAX: ev.append(q); lw.append(math.log(p)); q *= int(p)
o = np.argsort(ev); EV = np.array(ev, float)[o]; LW = np.array(lw)[o]
out = ["# E156 — orientation du demi-tour et poids exact (formule non mise au carré)\n",
       f"Sauts de ψ : min Λ(n) sur les {len(EV)} événements ≤ 10⁶ = {LW.min():.4f} > 0 : chaque saut est positif, "
       "le même quelle que soit la cellule, son indice, son sens de lecture ; le terme d'un membre est continu en p, "
       "le saut appartient à la somme entière.\n",
       "| monde | Tour lue | j | corr(G_k, F_k) | pente G sur F | corr(G_k, (−1)^k) |", "|---|---|---|---|---|---|"]
for name, d, beta in (("ζ", 0.0, 0.5), ("ζ", 0.0, 0.4), ("W_0,1", 0.1, 0.6)):
    w = LW * (EV ** d + EV ** (-d)) if d else LW
    c0 = np.concatenate([[0.0], np.cumsum(w)])
    for j in (1, 2, 10):
        Tj = T[j - 1]; ph = math.atan(Tj / beta)
        k0 = math.ceil((Tj * math.log(1e2) - ph) / math.pi); k1 = math.floor((Tj * math.log(XMAX) - ph) / math.pi)
        kk = np.arange(k0, k1 + 1); C = np.exp((ph + kk * math.pi) / Tj)
        a, b = C[:-1], C[1:]
        mass = (b - a) if d == 0 else (b ** (1 + d) - a ** (1 + d)) / (1 + d) + (b ** (1 - d) - a ** (1 - d)) / (1 - d)
        G = np.diff(c0[np.searchsorted(EV, C, side="right")]) - mass
        sg = (-1.0) ** kk[:-1]
        F = 2 * sg * (b ** beta + a ** beta) / math.hypot(beta, Tj)
        out.append(f"| {name} | (β = {beta}, T_{j}) | {j} | {np.corrcoef(G, F)[0,1]:+.3f} | {np.dot(G,F)/np.dot(F,F):+.3f} | "
                   f"{np.corrcoef(G, sg)[0,1]:+.3f} |")
out.append("\nLecture : le flux signé des poids exacts suit le flux orienté du membre dans ζ comme dans le témoin, et aussi "
           "dans une Tour translatée (même hauteur) : l'orientation alternée est celle de la cosinusoïde de hauteur T, lue "
           "par la somme entière (formule explicite), pas portée par le poids d'un premier. Λ(p) est un scalaire positif ; "
           "il ne porte aucun sens local. Piste close.")
open(os.path.join(HERE, "e156_oriented_flux_check_output.md"), "w").write("\n".join(out) + "\n")
print("\n".join(out))
