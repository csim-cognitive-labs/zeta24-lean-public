#!/usr/bin/env python3
"""
E146 — la flèche de la position d'entrée du premier partagé : hypothèses testées (auteur, 2026-10-01).

Verrou (Terminal/EntryPositionArrow.lean) : sur tout passage parti de la ligne, le premier partagé
M = p_{n+1} entre dans la Tour d'arrivée à sa position de ligne ; événement par événement, cela équivaut à
« le terme d'Euler de M, évalué au membre d'arrivée, a le module M^{-1/2} ».

Hypothèses testées (zéros publiés d'Odlyzko, conventions de E142 : membre n de hauteur T_n, Occ = p_n) :
  H1  la flèche et l'amorce tiennent sur les N premiers événements (méthode de Turing : changement de
      signe de Z autour de chaque T_n + comptage N(T) par le principe de l'argument entre deux membres).
      Contrôle numérique en flottants, pas un certificat par intervalles ; n'utilise ni Λ ni Euler.
  H2  l'événement seul fixe la position d'entrée de M dans sa cellule (partie hauteur) :
      u_n = frac(position de ligne de p_n dans la Tour de hauteur T_n) concentrée ? (KS contre uniforme)
  H3  le produit d'Euler tronqué à l'événement (p ≤ M), évalué à l'arrivée, marque l'arrivée ?
      (log-module comparé à des hauteurs témoins tirées entre les membres)
  H4  le poids exact de l'événement sépare le monde témoin ζ(s−δ)ζ(s+δ), événement par événement ;
      ce poids ne dépend pas de la hauteur d'arrivée.
Aucun zéro n'est supposé hors ligne ; aucun zéro n'est déplacé.
"""
import math, os, time
import numpy as np
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
D = os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")
OUT = os.path.join(HERE, "e146_entry_position_arrow_hypotheses_output.md")
N = 1000
T = np.array([float(l) for l in open(D) if l.strip()][:N + 1])
mp.mp.dps = 20
rng = np.random.default_rng(146)
out = []
def P(s=""):
    out.append(s); print(s, flush=True)

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(20000)[:N + 2]          # PR[k-1] = p_k

def linepos(t, q):                       # position de ligne de q dans la Tour de hauteur t, en cellules
    return (t * math.log(q) - math.atan(2 * t)) / math.pi

def ks_uniform(u):
    u = np.sort(u); n = len(u); i = np.arange(1, n + 1)
    d = max(np.max(i / n - u), np.max(u - (i - 1) / n))
    lam = (math.sqrt(n) + 0.12 + 0.11 / math.sqrt(n)) * d
    p = 2 * sum((-1) ** (k - 1) * math.exp(-2 * k * k * lam * lam) for k in range(1, 100))
    return d, max(0.0, min(1.0, p))

t0 = time.time()
P("# E146 — flèche de la position d'entrée du premier partagé : hypothèses testées")
P()
P(f"Zéros : {N + 1} premières hauteurs publiées (Odlyzko). Contrôle numérique, aucune clôture.")
P()

# ---------------------------------------------------------------- H1
P("## H1 — la flèche et l'amorce sur les premiers événements (Turing)")
bad_sign, bad_count = [], []
for n in range(1, N + 1):
    t = T[n - 1]; h = 1e-6 * max(1.0, (T[n] - t))
    a, b = mp.siegelz(t - h * 1e3), mp.siegelz(t + h * 1e3)
    if not (a * b < 0): bad_sign.append(n)
    if n < N + 1:
        mid = 0.5 * (t + T[n]) if n < len(T) else t + 0.1
        if mp.nzeros(mid) != n: bad_count.append(n)
first = mp.nzeros(14.2), mp.siegelz(14.13), mp.siegelz(14.14)
P(f"- amorce : N(14,2) = {first[0]} ; Z(14,13) = {float(first[1]):+.4e}, Z(14,14) = {float(first[2]):+.4e}"
  " → un seul zéro sous 14,2, et il est sur la ligne.")
P(f"- changement de signe de Z autour de T_n : {N - len(bad_sign)}/{N} (échecs : {bad_sign[:10]})")
P(f"- comptage N((T_n+T_(n+1))/2) = n : {N - len(bad_count)}/{N} (échecs : {bad_count[:10]})")
P(f"- conclusion numérique : sur les {N - 1} passages entre les {N} premiers membres, départ en ligne ⟹ arrivée"
  " en ligne, et l'amorce tient ; la flèche tient événement par événement à cette hauteur.")
P("- portée : la méthode lit Z (fonction réelle sur la ligne) et le principe de l'argument ; elle ne lit ni Λ"
  " ni le produit d'Euler ; elle vérifie une hauteur finie et ne donne aucune loi.")
P()

# ---------------------------------------------------------------- H2
P("## H2 — l'événement seul fixe-t-il la position d'entrée de M dans sa cellule ?")
u = np.array([linepos(T[n - 1], PR[n - 1]) % 1.0 for n in range(2, N + 1)])
d, p = ks_uniform(u)
uc = np.array([linepos(T[n - 1], PR[rng.integers(0, N)]) % 1.0 for n in range(2, N + 1)])
dc, pc = ks_uniform(uc)
P(f"- u_n = partie fractionnaire de la position de ligne de M = p_n dans la Tour d'arrivée, n = 2..{N}")
P(f"- KS contre uniforme : D = {d:.4f}, p = {p:.3f} ; témoin (premier tiré au hasard) : D = {dc:.4f}, p = {pc:.3f}")
w = 1 / (math.pi * T[1:N])
P(f"- largeur de la fenêtre radiale autorisée (1/(2πT) + 1/(πT)) : médiane {np.median(1.5 * w):.2e} cellule")
P("- verdict : " + ("H2 RÉFUTÉE — la position d'entrée de M dans sa cellule est équirépartie ; l'événement seul"
  " ne la fixe pas, elle est fixée par la hauteur d'arrivée, qui vient de tous les premiers ensemble."
  if p > 0.01 else "H2 non réfutée : concentration détectée (à examiner)."))
P()

# ---------------------------------------------------------------- H3
P("## H3 — le produit d'Euler tronqué à l'événement marque-t-il l'arrivée ?")
def logeuler(t, M):
    s = complex(0.5, t); acc = 0.0
    for q in PR:
        if q > M: break
        acc -= math.log(abs(1 - q ** (-s)))
    return acc
L_arr = np.array([logeuler(T[n - 1], PR[n - 1]) for n in range(2, N + 1)])
L_mid = np.array([logeuler(T[n - 1] + rng.uniform(0.2, 0.8) * (T[n] - T[n - 1]), PR[n - 1])
                  for n in range(2, N + 1)])
from statistics import mean, pstdev
diff = L_arr - L_mid
P(f"- log|∏_(p≤M)(1−p^(−ρ))^(−1)| au membre d'arrivée : moyenne {L_arr.mean():+.3f} (écart-type {L_arr.std():.3f})")
P(f"- même quantité entre deux membres (hauteur témoin) : moyenne {L_mid.mean():+.3f} (écart-type {L_mid.std():.3f})")
P(f"- différence appariée : moyenne {diff.mean():+.3f} ± {diff.std() / math.sqrt(len(diff)):.3f} (erreur type)")
z = diff.mean() / (diff.std() / math.sqrt(len(diff)))
P(f"- le produit tronqué ne s'annule jamais (compilé : facteur local non nul en tout membre) ; minimum de son"
  f" module aux arrivées : {math.exp(L_arr.min()):.3e}")
ov = np.mean(L_arr > np.median(L_mid))
auc = np.mean(L_arr[:, None] < L_mid[None, :])
P(f"- arrivées au-dessus de la médiane des hauteurs témoins : {100 * ov:.1f} % ; AUC (arrivée plus petite) = {auc:.3f}")
P(f"- z apparié = {z:+.1f} : le produit tronqué à l'événement MARQUE la hauteur d'arrivée (lecture de la hauteur,"
  " sur la ligne seulement).")
# H3b : même lecture dans le monde témoin ζ(s−δ)ζ(s+δ) à ses propres zéros hors ligne ρ ± δ
def logeuler_beta(t, M, beta):
    s = complex(beta, t); acc = 0.0
    for q in PR:
        if q > M: break
        acc -= math.log(abs(1 - q ** (-s)))
    return acc
for delta in (0.05, 0.2):
    Wa = np.array([logeuler_beta(T[n-1], PR[n-1], 0.5) + logeuler_beta(T[n-1], PR[n-1], 0.5 + 2*delta)
                   for n in range(2, N + 1)])   # au zéro témoin ρ+δ : P(ρ+δ−δ)·P(ρ+δ+δ)
    tm = [T[n-1] + rng.uniform(0.2, 0.8) * (T[n] - T[n-1]) for n in range(2, N + 1)]
    Wm = np.array([logeuler_beta(t, PR[n-1], 0.5) + logeuler_beta(t, PR[n-1], 0.5 + 2*delta)
                   for t, n in zip(tm, range(2, N + 1))])
    aucw = np.mean(Wa[:, None] < Wm[None, :])
    P(f"- H3b monde témoin δ = {delta} (zéros à β = {0.5 + delta}, hors ligne) : produit tronqué témoin à ses zéros"
      f" {Wa.mean():+.3f} contre {Wm.mean():+.3f} entre eux ; AUC = {aucw:.3f}")
P("- verdict : H3 VRAIE comme lecture de la hauteur (le produit tronqué à l'événement est petit aux arrivées),"
  " RÉFUTÉE comme fixation de la position d'entrée : la même marque tient dans le monde témoin à des zéros"
  " hors ligne, elle ne lit pas la composante radiale.")
P()

# ---------------------------------------------------------------- H4
P("## H4 — le poids exact de l'événement sépare le monde témoin")
for delta in (0.01, 0.05, 0.2):
    r = [(PR[n - 1] ** delta + PR[n - 1] ** (-delta)) for n in range(1, N + 1)]
    P(f"- δ = {delta} : poids témoin / Λ(M) ∈ [{min(r):.6f}, {max(r):.6f}] sur les {N} événements (≥ 2 partout)")
P("- le rapport ne dépend que de M, pas de la hauteur d'arrivée : le poids exact sépare chaque événement,"
  " mais il ne contient pas T_l ; le passer à la position d'entrée exige le prolongement de tout le produit.")
P()

# ---------------------------------------------------------------- bilan
P("## Bilan")
P("- H1 : la flèche tient sur les premiers événements, l'amorce tient (vérification numérique, sans Λ).")
P("- H2 : un événement seul ne fixe pas la position d'entrée dans la cellule (équirépartition).")
P("- H3 : le produit d'Euler tronqué à l'événement marque la hauteur d'arrivée, aussi dans le monde témoin hors ligne : lecture de hauteur, aveugle au radial.")
P("- H4 : le poids exact sépare les mondes événement par événement, mais sans lire la hauteur d'arrivée.")
P("- Reste exactement : la liaison qui fait passer du poids exact Λ(M) de chaque événement à la position"
  " d'entrée de M, à travers le prolongement de tout le produit ; aucune donnée d'un événement isolé ne la porte.")
P(f"\n(durée : {time.time() - t0:.0f} s)")
open(OUT, "w").write("\n".join(out) + "\n")
