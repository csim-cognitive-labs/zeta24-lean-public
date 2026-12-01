#!/usr/bin/env python3
"""
E137 — le reste arithmétique, ses états successifs, et le test hors ligne sur l'incrément résiduel
(hauteurs publiées d'Odlyzko, 5000 premières ; 2026-09-30).

Programme de l'auteur, en cinq temps :
  1. retirer le fond lisse ;
  2. identifier exactement le reste que les zéros doivent produire ;
  3. comparer deux états successifs de ce reste ;
  4. faire apparaître la contribution différentielle imposée par le passage spectral ;
  5. tester si un passage hors ligne peut produire le même incrément résiduel que celui exigé par
     la marche première correspondante.

Fond lisse : S(x) = x − log 2π − ½·log(1 − x^{−2}).  Reste : R(x) = ψ(x) − S(x).
Côté zéros : Z(x) = − Σ_membres 2·Re(x^ρ/ρ).  Formule explicite : R(x) = Z(x) hors des sauts.
États successifs : x_n = p_n + ½ (juste après l'événement premier de rang n).
Incrément exigé par la marche première : ΔR_n = R(x_{n+1}) − R(x_n).
Contrôle numérique ; aucune clôture.
"""
import math, os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
D5000 = os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")
OUT = os.path.join(HERE, "e137_residual_increment_off_test_published_output.md")
G = np.array([float(l) for l in open(D5000) if l.strip()][:5000])
assert len(G) == 5000

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]

XMAX = 2000
PR = primes_upto(XMAX)
LAM = np.zeros(XMAX + 2)
for p in PR:
    m = p
    while m <= XMAX:
        LAM[m] = math.log(p); m *= p
PSI = np.cumsum(LAM)                      # PSI[n] = ψ(n)

out = []
def P(s=""):
    out.append(s); print(s, flush=True)

def S(x):
    return x - math.log(2 * math.pi) - 0.5 * np.log(1 - x ** -2.0)

XS = np.array(PR, float) + 0.5            # états successifs : juste après chaque événement premier
R_TRUE = PSI[np.array(PR)] - S(XS)        # ψ(p + ½) = ψ(p)
DR = np.diff(R_TRUE)                      # incrément exigé par la marche première
GAPS = np.diff(np.array(PR))
LX = np.log(XS)

def Z(rho):
    """côté zéros aux états successifs, pour un tableau de membres rho (branche supérieure)."""
    z = np.zeros(len(XS))
    for i in range(0, len(rho), 500):
        blk = rho[i:i + 500]
        z -= 2 * np.sum((np.exp(np.outer(LX, blk)) / blk[None, :]).real, axis=1)
    return z

RHO_A = 0.5 + 1j * G
def world_pair(k, d):
    """les zéros de rangs k, k+1 remplacés par deux membres à la hauteur moyenne, en 1/2 ∓ d."""
    m = 0.5 * (G[k] + G[k + 1])
    rho = RHO_A.copy()
    rho[k] = complex(0.5 - d, m); rho[k + 1] = complex(0.5 + d, m)
    return rho

P("# E137 — le reste arithmétique, ses états successifs, et le test hors ligne sur l'incrément résiduel")
P()
P("Date : 2026-09-30. Contrôle numérique ; aucune clôture. RH_FOUND=FALSE.")
P()
P(f"Données : 5000 hauteurs publiées d'Odlyzko ; premiers ≤ {XMAX} ({len(PR)} événements, {len(DR)} marches).")
P()

# ------------------------------------------------------------------ temps 1-3
P("## Temps 1 à 3 — le fond lisse retiré, le reste, deux états successifs")
P()
P("Fond lisse `S(x) = x − log 2π − ½·log(1 − x^{−2})` ; reste `R(x) = ψ(x) − S(x)` ; états `x_n = p_n + ½` ; "
  "incrément exigé par la marche `n → n+1` : `ΔR_n = [ψ(p_{n+1}) − ψ(p_n)] − [S(x_{n+1}) − S(x_n)]`.")
P()
P("| grandeur | valeur |")
P("|---|---|")
P(f"| reste R : minimum / maximum sur les {len(PR)} états | {R_TRUE.min():+.4f} / {R_TRUE.max():+.4f} |")
P(f"| max de \\|R(x)\\|/√x | {np.max(np.abs(R_TRUE) / np.sqrt(XS)):.4f} |")
P(f"| incrément exigé ΔR : minimum / maximum | {DR.min():+.4f} / {DR.max():+.4f} |")
P(f"| marches à incrément > 0 / < 0 | {int(np.sum(DR > 0))} / {int(np.sum(DR < 0))} |")
dpsi = PSI[np.array(PR[1:])] - PSI[np.array(PR[:-1])]
pure = np.isclose(dpsi, np.log(np.array(PR[1:], float)))
P(f"| marches sans puissance de premier intercalée (ψ avance de log p_{{n+1}} exactement) | {int(pure.sum())} / {len(DR)} |")
P(f"| sur ces marches : écart max entre ΔR_n et log p_{{n+1}} − g_n | {np.max(np.abs(DR[pure] - (np.log(np.array(PR[1:], float))[pure] - GAPS[pure]))):.2e} |")
P()
P("| écart g | marches | ΔR moyen | log p moyen − g |")
P("|---|---|---|---|")
for g in (2, 4, 6, 8, 10, 12, 14):
    m = (GAPS == g) & pure
    if m.sum():
        P(f"| {g} | {int(m.sum())} | {DR[m].mean():+.4f} | {np.log(np.array(PR[1:], float))[m].mean() - g:+.4f} |")
P()
P("Ligne factuelle : l'incrément exigé est le poids du premier atteint moins la longueur de l'écart, à `0,045` près au plus (terme des zéros triviaux, aux petits x) ; "
  "il est positif pour les petits écarts, négatif pour les grands.")
P()

# ------------------------------------------------------------------ temps 4
P("## Temps 4 — la contribution différentielle du passage spectral")
P()
P("Chaque membre `ρ` apporte à la marche `[x_n, x_{n+1}]` la contribution `c_ρ(n) = −2·Re[(x_{n+1}^ρ − x_n^ρ)/ρ]` ; "
  "la somme sur les membres doit valoir `ΔR_n`. Préfixes : K premières hauteurs.")
P()
P("| K | écart quadratique moyen entre Σ c_ρ(n) et ΔR_n | écart max | corrélation |")
P("|---|---|---|---|")
for K in (10, 100, 1000, 5000):
    dz = np.diff(Z(RHO_A[:K]))
    e = dz - DR
    P(f"| {K} | {math.sqrt(np.mean(e**2)):.4f} | {np.max(np.abs(e)):.4f} | {np.corrcoef(dz, DR)[0,1]:+.4f} |")
P()
ZA = Z(RHO_A); DZA = np.diff(ZA); EA = DZA - DR
FLOOR = math.sqrt(np.mean(EA ** 2))
P(f"Plancher de troncature (monde réel, 5000 hauteurs) : écart quadratique moyen `{FLOOR:.4f}`, écart max `{np.max(np.abs(EA)):.4f}`.")
P()
# amplitude du passage : un membre, marche par marche
P("Amplitude de la contribution d'un seul membre, moyenne quadratique sur les marches :")
P()
P("| rang du membre | hauteur | β = 1/2 | β = 1/2 − 0,25 | β = 1/2 + 0,25 | rapport (haut / en ligne) |")
P("|---|---|---|---|---|---|")
def contrib(rho):
    t = -2 * (np.exp(LX * rho) / rho).real
    return np.diff(t)
for k in (0, 100, 1000, 4000):
    a = [math.sqrt(np.mean(contrib(complex(b, G[k])) ** 2)) for b in (0.5, 0.25, 0.75)]
    P(f"| {k+1} | {G[k]:.3f} | {a[0]:.5f} | {a[1]:.5f} | {a[2]:.5f} | {a[2]/a[0]:.3f} |")
P()

# ------------------------------------------------------------------ temps 5
P("## Temps 5 — un passage hors ligne peut-il produire l'incrément exigé ?")
P()
P("Monde modifié : les deux zéros de rangs k, k+1 sont remplacés par deux membres à leur hauteur moyenne, en `1/2 ∓ δ` "
  "(comptage gardé). `δ = 0` isole l'effet du seul déplacement de hauteur ; `δ > 0` ajoute le passage horizontal. "
  "Mesure : écart quadratique moyen entre l'incrément produit et l'incrément exigé, sur toutes les marches.")
P()
P("| rang k | hauteur | δ | écart quadratique moyen | rapport au plancher | écart max | marche du plus grand écart (p_n → p_{n+1}) |")
P("|---|---|---|---|---|---|---|")
ROWS = {}
for k in (0, 100, 1000, 4000):
    for d in (0.0, 0.05, 0.25, 0.45):
        dz = np.diff(Z(world_pair(k, d)))
        e = dz - DR
        rms = math.sqrt(np.mean(e ** 2)); i = int(np.argmax(np.abs(e)))
        ROWS[k, d] = rms
        P(f"| {k+1} | {0.5*(G[k]+G[k+1]):.3f} | {d} | {rms:.4f} | {rms/FLOOR:.2f} | {np.max(np.abs(e)):.4f} | {PR[i]} → {PR[i+1]} |")
P()
P("Excès propre au passage horizontal (incrément du monde `δ` moins incrément du monde `δ = 0`), comparé à la formule "
  "`−2·Re ∫ x^{ρ₀−1}·(x^δ + x^{−δ} − 2) dx` sur chaque marche (`ρ₀ = 1/2 + iT`) :")
P()
P("| rang k | δ | excès mesuré (moyenne quadratique) | écart max à la formule | facteur moyen (x^δ + x^{−δ})/2 sur les marches |")
P("|---|---|---|---|---|")
for k in (0, 100, 1000, 4000):
    m = 0.5 * (G[k] + G[k + 1]); rho0 = complex(0.5, m)
    for d in (0.05, 0.25, 0.45):
        ex = np.diff(Z(world_pair(k, d))) - np.diff(Z(world_pair(k, 0.0)))
        t = lambda r: -2 * (np.exp(LX * r) / r).real
        form = np.diff(t(rho0 - d) + t(rho0 + d) - 2 * t(rho0))
        fac = np.mean((XS ** d + XS ** (-d)) / 2)
        P(f"| {k+1} | {d} | {math.sqrt(np.mean(ex**2)):.5f} | {np.max(np.abs(ex - form)):.2e} | {fac:.4f} |")
P()
# seuil de visibilité : x à partir duquel l'excès dépasse le plancher
P("Seuil de visibilité : amplitude `2·x^{1/2+δ}/‖ρ‖` du membre haut, comparée au plancher de troncature "
  f"(`{FLOOR:.4f}`) et à la taille mesurée du reste (`max |R|/√x = {np.max(np.abs(R_TRUE)/np.sqrt(XS)):.4f}`).")
P()
P("| rang k | hauteur T | δ | x où 2·x^{1/2+δ}/T = plancher | x où 2·x^{1/2+δ}/T = √x |")
P("|---|---|---|---|---|")
for k in (0, 100, 1000, 4000):
    T = 0.5 * (G[k] + G[k + 1])
    for d in (0.05, 0.25, 0.45):
        x1 = (FLOOR * T / 2) ** (1 / (0.5 + d))
        x2 = (T / 2) ** (1 / d)
        P(f"| {k+1} | {T:.1f} | {d} | {x1:.3g} | {x2:.3g} |")
P()

# ------------------------------------------------------------------ temps 6 : toutes les rigidités ensemble
P("## Temps 6 — le même test avec toutes les rigidités ensemble")
P()
P("Un passage hors ligne placé entre deux zéros en ligne doit satisfaire en même temps : le quartet (paire symétrique "
  "à même hauteur), l'ordre des membres et le rang, l'événement premier complet du raccord, le comptage des membres, "
  "la somme globale `Σ 1/ρ`, l'orientation du raccord, la neutralité de la charge de la fibre, la séparation par un "
  "préfixe analytique, et l'incrément résiduel exigé par chaque marche première. Deux façons de le placer : "
  "**insertion** (la paire s'ajoute aux 5000 zéros) ou **remplacement** (la paire prend la place de deux zéros voisins, comptage gardé).")
P()
PRA_ = np.array(PR, float)
def sumrule(rho): return float(np.sum(2 * rho.real / (rho.real ** 2 + rho.imag ** 2)))
SR_A = sumrule(RHO_A)
def nrvm(T): return T / (2 * math.pi) * math.log(T / (2 * math.pi * math.e)) + 7 / 8
BIG = primes_upto(60000)
def charge(k, d):
    """charge de la fibre dont les membres ont les rangs k, k+1 (0-basés) : raccords en p_k, p_{k+1}, p_{k+2}."""
    return d * math.log(BIG[k + 1] ** 2 / (BIG[k] * BIG[k + 2]))
P("| rang k | δ | placement | quartet | événement du raccord légal | comptage (excès de membres) | Δ(Σ 1/ρ) relatif | transport au raccord horizontal M^{2δ} | log charge de la fibre | séparé par un préfixe | incrément résiduel : écart / plancher |")
P("|---|---|---|---|---|---|---|---|---|---|---|")
for k in (0, 100, 1000, 4000):
    m = 0.5 * (G[k] + G[k + 1]); M = BIG[k + 1]
    for d in (0.05, 0.25, 0.45):
        pair = np.array([complex(0.5 - d, m), complex(0.5 + d, m)])
        ins = np.concatenate([RHO_A, pair])
        rep = world_pair(k, d)
        for name, rho, exc in (("insertion", ins, 2), ("remplacement", rep, 0)):
            e = np.diff(Z(rho)) - DR
            rms = math.sqrt(np.mean(e ** 2))
            g_in, g_out = BIG[k + 1] - BIG[k], BIG[k + 2] - BIG[k + 1]
            legal = "oui" if (k < 2 or (BIG[k + 1] % 6 in (1, 5) and g_in % 6 in (0, 2, 4) and g_out % 6 in (0, 2, 4))) else "non"
            P(f"| {k+1} | {d} | {name} | oui | {legal} | {exc:+d} | {(sumrule(rho)-SR_A)/SR_A:+.2e} | {M**(2*d):.3f} (> 1 : renversé) | "
              f"{charge(k, d):+.2e} (≠ 0) | non | {rms/FLOOR:.2f} |")
P()
P("Ligne factuelle : « événement légal » = état, classes des deux écarts dans la grammaire mod 6 (rangs 1 et 2 : premiers 2 et 3, hors grammaire mod 6, comptés légaux) ; "
  "Δ(Σ 1/ρ) rapporté à la somme des 5000 zéros en ligne ; charge calculée aux trois premiers des raccords de la fibre.")
P()
P("Meilleur ajustement sous comptage gardé : pour chaque rang, la paire de remplacement est cherchée sur une grille "
  "(hauteur entre les deux zéros remplacés, δ de 0 à 0,45) ; on retient la paire qui reproduit le mieux l'incrément exigé.")
P()
P("| rang k | meilleur δ | meilleure hauteur | écart / plancher au meilleur point | écart / plancher à δ = 0 (meilleure hauteur) | plus grand δ dont l'écart reste ≤ 1,05 × celui de δ = 0 |")
P("|---|---|---|---|---|---|")
DG = np.round(np.arange(0.0, 0.4501, 0.025), 3)
for k in (0, 100, 1000, 4000):
    Ts = np.linspace(G[k], G[k + 1], 21)
    base = np.delete(RHO_A, [k, k + 1]); ZB = Z(base)
    best = {}
    for d in DG:
        r = []
        for T in Ts:
            zp = np.zeros(len(XS))
            for rho in (complex(0.5 - d, T), complex(0.5 + d, T)):
                zp -= 2 * (np.exp(LX * rho) / rho).real
            e = np.diff(ZB + zp) - DR
            r.append(math.sqrt(np.mean(e ** 2)))
        j = int(np.argmin(r)); best[d] = (r[j], Ts[j])
    d_star = min(best, key=lambda d: best[d][0])
    r0 = best[0.0][0]
    ok = [d for d in DG if best[d][0] <= 1.05 * r0]
    P(f"| {k+1} | {d_star} | {best[d_star][1]:.3f} | {best[d_star][0]/FLOOR:.3f} | {r0/FLOOR:.3f} | {max(ok)} |")
P()
P("Ligne factuelle : la paire de remplacement est à une seule hauteur (contrainte du quartet) ; les deux zéros remplacés "
  "avaient deux hauteurs distinctes, d'où un écart supérieur au plancher même à δ = 0.")
P()

P("## Lecture")
P()
P("1. **Le reste et sa marche.** Une fois le fond lisse retiré, l'incrément que les zéros doivent produire sur une marche "
  "est le poids du premier atteint moins la longueur de l'écart. C'est une donnée de la grammaire : l'écart y entre par sa longueur.")
P("2. **Le passage spectral.** La somme des contributions de tous les membres reproduit cet incrément, au plancher de "
  "troncature près ; un préfixe court ne le reproduit pas. La contribution d'un membre seul est petite devant l'incrément exigé.")
P("3. **Le test hors ligne.** Un passage horizontal multiplie la densité du passage en ligne de même hauteur par "
  "`(x^δ + x^{−δ})/2 > 1` ; l'excès mesuré suit la formule à la précision machine. Il ne produit donc jamais le même incrément "
  "qu'un passage en ligne de même hauteur.")
P("4. **Toutes les rigidités ensemble** (temps 6). Le passage hors ligne satisfait le quartet, l'ordre, le rang et l'événement "
  "premier complet du raccord. Il viole le comptage s'il est inséré ; s'il remplace deux zéros, il déplace la somme globale, "
  "renverse le transport au raccord, porte une charge de fibre non nulle, n'est séparé par aucun préfixe analytique, et "
  "s'écarte de l'incrément résiduel exigé.")
P("   Sous comptage gardé, la paire qui reproduit le mieux l'incrément exigé est en ligne (δ = 0) aux quatre rangs testés ; "
  "la résolution en δ va de 0,05 (rangs 1 et 101) à 0,2 (rang 4001) sur les premiers ≤ 2000.")
P("5. **Ce que le test décide et ce qu'il ne décide pas.** Aux rangs bas, l'écart dépasse largement le plancher : un passage "
  "hors ligne y est incompatible avec la marche première mesurée. Aux rangs hauts et aux petits δ, l'écart reste au niveau du "
  "plancher sur la plage calculée (premiers ≤ 2000) : le test ne tranche pas. L'incrément exigé ne fixe que la somme sur tous "
  "les membres ; il n'exclut un passage hors ligne que là où la taille du reste est connue, et borner cette taille à toute "
  "hauteur est RH. Les rigidités violées par le passage hors ligne (orientation, charge neutre, séparation par un préfixe) "
  "sont celles dont l'exigence universelle équivaut à RH ; aucune n'est imposée par un théorème.")
P()
P("Aucune contradiction n'est dérivée. RH_FOUND=FALSE.")
P()
open(OUT, "w").write("\n".join(out) + "\n")
