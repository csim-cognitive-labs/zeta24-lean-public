#!/usr/bin/env python3
"""E158 — la fenêtre minimale de changement de régime, paquet complet ON contre cellule V-H-V synthétique.

Auteur, 2026-10-03 : la fermeture porte sur une fenêtre (pré-ON | entrée | horizontal | sortie | post-ON), lue d'un seul
tenant : mot premier exact (magnitudes, transitions, poids), lecture du mot par les Tours de la fenêtre (phases,
amplitudes), charge de cellule, réponse collective, côté premier. Question : quelle relation vraie dans toutes les
fenêtres ON cesse d'être vraie dans V-H-V, et à quel ordre en la profondeur d ?

Panneaux
  A. longueurs structurelles (comptage dérivé des théorèmes, pas choisi) ;
  B. la charge sur les mots premiers réels : signe, taille, dépendance aux canaux (p <= 1e7) ;
  C. la lecture côté premier d'une cellule synthétique : défaut de la formule explicite, part « fusion de hauteur »
     (ordre 1 en l'écart de hauteur) et part « profondeur » (ordre 2 en d), rapportées au reste des autres Tours,
     calculé exactement depuis psi (aucune troncature) ; horizon de lecture ;
  D. lecture orientée par le mot : fonctionnelles signées par la grammaire, exposant en d ;
  E. inventaire : relations vraies dans toutes les fenêtres ON, violées dans V-H-V, et leur statut.
Hors Lean ; zéros d'Odlyzko (5000 premiers).
"""
import os, time
import numpy as np

t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e158_regime_window_packet_output.md")
T = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")) if l.strip()])
out = []
P = lambda s="": out.append(s)

# ---------- crible et psi ----------
X = 10_000_000
sieve = np.ones(X + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(X ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i::i] = False
primes = np.nonzero(sieve)[0]
lam = np.zeros(X + 1)
for p in primes:
    lp = np.log(p); q = p
    while q <= X:
        lam[q] = lp; q *= p
psi = np.cumsum(lam)


def R_exact(x):
    """reste exact psi(x) - x + log 2pi + 1/2 log(1 - x^-2) = -2 Re sum_{T>0} x^rho/rho (x entier, non premier-puissance
    au bord : on prend x + 1/2 pour éviter les sauts)."""
    xi = np.floor(x).astype(int)
    return psi[xi] - x + np.log(2 * np.pi) + 0.5 * np.log(1 - x ** -2.0)


def term(x, beta, t):
    rho = beta + 1j * t
    return -2 * np.real(np.exp(rho * np.log(x)) / rho)


P("# E158 — fenêtre minimale de changement de régime : paquet complet ON contre V-H-V synthétique")
P()
P("Zéros d'Odlyzko 1..5000 (tous en ligne) ; premiers <= 1e7 ; reste exact lu sur psi, sans troncature spectrale.")
P()

# ---------- A ----------
P("## A. Longueurs structurelles (dérivées, pas choisies)")
P()
P("| fenêtre | membres | passages | premiers partagés (un par passage, consécutifs) | écarts entre eux |")
P("|---|---|---|---|---|")
P("| cellule a → e → l → b (a, b engagés ou non) | 4 | 3 | 3 | 2 |")
P("| + premier de a (événement d'entrée) | 4 | 3 | 4 (occurrence de a incluse) | 3 |")
P("| pré-ON vertical engagé + cellule + post-ON vertical engagé | 6 | 5 | 5 | 4 |")
P()
P("Le schéma « pré-ON | entrée | horizontal | sortie | post-ON » a cinq passages, six membres. Six passages ne sortent")
P("d'aucune contrainte compilée ; deux changements d'état mod 6 tiennent dans deux écarts, donc dans la cellule seule.")
P()

# ---------- B ----------
P("## B. La charge sur les mots premiers réels (triples consécutifs, p <= 1e7)")
P()
M1, M2, M3 = primes[:-2].astype(float), primes[1:-1].astype(float), primes[2:].astype(float)
M1, M2, M3 = M1[1:], M2[1:], M3[1:]  # sans 2
L = np.log(M2 / M1) - np.log(M3 / M2)  # log base de la charge (d = 1)
g1, g2 = M2 - M1, M3 - M2
pos = L > 0
P(f"- triples : {len(L)} ; base > 1 (charge amplifiante pour d > 0) : {pos.mean():.4f} ; égalité : 0 (compilé)")
P(f"- base > 1 ⟺ g' M₁ < g M₂ : vérifié sur {np.mean(pos == (g2 * M1 < g1 * M2)):.6f} des triples")
P(f"- g' <= g ⟹ base > 1 : {np.mean(pos[g2 <= g1]):.6f} ; g' > g et base > 1 : {np.sum(pos & (g2 > g1))} triples")
rel = g1 / M1 + g2 / M2
P(f"- |log base| / (somme des écarts relatifs) : max {np.max(np.abs(L) / rel):.4f} (borne compilée <= 1)")
for lo, hi in [(1e2, 1e3), (1e4, 1e5), (1e6, 1e7)]:
    m = (M2 >= lo) & (M2 < hi)
    P(f"- M₂ ∈ [{lo:.0e}, {hi:.0e}[ : médiane |log base| = {np.median(np.abs(L[m])):.2e}, "
      f"soit |log charge| ≈ {0.1 * np.median(np.abs(L[m])):.2e} à d = 0,1")
r1, r2 = (g1 % 6).astype(int), (g2 % 6).astype(int)
P()
P("Signe par couple de classes (canaux) :")
P()
P("| classes (g, g') | effectif | fraction base > 1 |")
P("|---|---|---|")
for a in (0, 2, 4):
    for b in (0, 2, 4):
        m = (r1 == a) & (r2 == b)
        P(f"| ({a}, {b}) | {m.sum()} | {pos[m].mean():.4f} |")
P()

# ---------- C ----------
P("## C. Lecture côté premier d'une cellule synthétique")
P()
P("Fenêtre au rang n : six membres n−1..n+4 ; e, l = n+1, n+2 remplacés par la paire 1/2 ∓ d à la hauteur moyenne T_c.")
P("Défaut de la formule explicite (côté premier inchangé) : Δ = Δ_fusion (double en ligne à T_c moins les deux membres")
P("réels) + Δ_prof (paire à profondeur d moins double en ligne). Rapporté au reste exact des autres Tours,")
P("R_hors = R_exact + termes des deux membres réels.")
P()
xs_long = np.unique(np.round(np.geomspace(100, X - 1, 400))) + 0.5
P("| n | T_c | x = mot (5 premiers) : RMS Δ_fusion / RMS R_hors | RMS Δ_prof(d=0,1) / RMS R_hors | "
  "Δ_prof(0,02)/Δ_prof(0,01) | horizon d=0,1 (x où |Δ_prof| > RMS R_hors local) |")
P("|---|---|---|---|---|---|")
rows = []
for n in [20, 100, 500, 1000, 2000, 4000]:
    i_e, i_l = n, n + 1  # indices 0-based des membres n+1, n+2
    Tc = 0.5 * (T[i_e] + T[i_l])
    word = primes[n - 1:n + 4].astype(float) + 0.5
    def pack(x):
        on = term(x, 0.5, T[i_e]) + term(x, 0.5, T[i_l])
        dbl = 2 * term(x, 0.5, Tc)
        Rh = R_exact(x) - on
        return on, dbl, Rh
    on, dbl, Rh = pack(word)
    pr = lambda x, d: term(x, 0.5 + d, Tc) + term(x, 0.5 - d, Tc)
    dfus = dbl - on
    dprof = pr(word, 0.1) - dbl
    rms = lambda v: np.sqrt(np.mean(v ** 2))
    ratio_f = rms(dfus) / rms(Rh)
    ratio_p = rms(dprof) / rms(Rh)
    q = (pr(word, 0.02) - dbl) / (pr(word, 0.01) - dbl)
    # horizon
    on_l, dbl_l, Rh_l = pack(xs_long)
    dp_l = pr(xs_long, 0.1) - dbl_l
    loc = np.array([rms(Rh_l[max(0, k - 10):k + 10]) for k in range(len(xs_long))])
    hit = np.nonzero(np.abs(dp_l) > loc)[0]
    hz = f"{xs_long[hit[0]]:.2e}" if len(hit) else "> 1e7"
    P(f"| {n} | {Tc:.2f} | {ratio_f:.3f} | {ratio_p:.2e} | {np.median(q):.3f} | {hz} |")
    rows.append((n, ratio_f, ratio_p))
P()
P("Δ_prof(0,02)/Δ_prof(0,01) ≈ 4 : la profondeur n'entre qu'à l'ordre deux (parité compilée).")
P()
P("Horizon à n = 20 (T_c ≈ 81) pour des profondeurs plus grandes (premier x <= 1e7 où |Δ_prof| dépasse le RMS local du reste) :")
P()
for dd in (0.2, 0.3, 0.4):
    Tc = 0.5 * (T[20] + T[21])
    dbl_l = 2 * term(xs_long, 0.5, Tc)
    Rh_l = R_exact(xs_long) - term(xs_long, 0.5, T[20]) - term(xs_long, 0.5, T[21])
    dp_l = term(xs_long, 0.5 + dd, Tc) + term(xs_long, 0.5 - dd, Tc) - dbl_l
    loc = np.array([np.sqrt(np.mean(Rh_l[max(0, k - 10):k + 10] ** 2)) for k in range(len(xs_long))])
    hit = np.nonzero(np.abs(dp_l) > loc)[0]
    P(f"- d = {dd} : " + (f"x ≈ {xs_long[hit[0]]:.2e}" if len(hit) else "> 1e7") + f" ; premiers du mot ≈ {primes[19]}..{primes[23]}")
P()

# ---------- D ----------
P("## D. Fonctionnelles orientées par le mot : exposant en d")
P()
P("Pour chaque fenêtre, orientation ε_i = signe de la différence seconde du mot (celle de la charge) ; fonctionnelle")
P("côté premier F(d) = Σ_i ε_i Δ(x_i) sur les 5 premiers du mot ; lecture individuelle C(d) = log de la charge.")
P()
P("| n | pente log|F(d) − F(0)| / log d | pente log|C(d)| / log d |")
P("|---|---|---|")
ds = np.array([1e-3, 3e-3, 1e-2, 3e-2])
for n in [100, 1000, 4000]:
    Tc = 0.5 * (T[n] + T[n + 1])
    word = primes[n - 1:n + 4].astype(float) + 0.5
    lw = np.log(primes[n - 1:n + 4].astype(float))
    sd = np.sign(np.diff(lw, 2)); eps = np.concatenate([[1.0], sd, [1.0, 1.0]])[:5]
    dbl = 2 * term(word, 0.5, Tc)
    F = np.array([np.sum(eps * (term(word, 0.5 + d, Tc) + term(word, 0.5 - d, Tc) - dbl)) for d in ds])
    Cd = np.array([abs(d * (lw[2] - 2 * lw[1] + lw[0])) for d in ds])
    s1 = np.polyfit(np.log(ds), np.log(np.abs(F)), 1)[0]
    s2 = np.polyfit(np.log(ds), np.log(Cd), 1)[0]
    P(f"| {n} | {s1:.3f} | {s2:.3f} |")
P()

# ---------- E ----------
P("## E. Relations vraies dans toutes les fenêtres ON, violées dans V-H-V")
P()
P("| relation | ON (5000 membres) | V-H-V | ordre en d | statut |")
P("|---|---|---|---|---|")
dh = np.diff(T)
P(f"| un membre par hauteur (écarts de hauteur > 0) | min écart {dh.min():.4f} | écart nul au centre | 0 | certificat (comptage) |")
P("| charge des trois transports = 1 | exacte (d = 0) | ≠ 1, signe fixé par le mot | 1 | certificat, d·écart relatif |")
P("| lectures d'amplitude plates | exactes | (q/p)^{±d} | 1 | certificat |")
P(f"| formule explicite (côté premier = somme des Tours) | exacte | violée : fusion {np.median([r[1] for r in rows]):.2f}, "
  f"profondeur {np.median([r[2] for r in rows]):.1e} × reste | 2 | identité globale (unicité spectrale) |")
P()
P("Lecture : toutes les relations violées à l'ordre 1 en d sont des lectures individuelles des Tours (certificats) ; le")
P("côté premier, sur les premiers du mot comme sur toute la plage, ne voit la profondeur qu'à l'ordre 2, très en dessous")
P("du reste des autres Tours ; il voit la fusion de hauteur, qui est le comptage. Aucune relation de fenêtre lisible")
P("depuis les seuls premiers n'est violée à l'ordre 1.")
P()
P(f"Durée : {time.time() - t0:.1f} s")
open(OUT, "w").write("\n".join(out) + "\n")
print("\n".join(out))
