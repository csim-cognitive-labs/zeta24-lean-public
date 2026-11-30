#!/usr/bin/env python3
"""
E085 — deux Tours de MÊME HAUTEUR, sans progression de T (ordre de l'auteur, 2026-09-23) :
« fais l'expérience : sans progression de T. utilise toute la démarche habituelle d'établissement des contacts
avec le pivot pour deux zéros de même hauteur. puis déduis-en la progression potentielle et si elle est
inférieure au rayon ou à la phase de la tour. » — « prends β = 0,4, 0,6 et 0,8 ».

Hauteurs : T = les 300 premiers zéros publiés Odlyzko (zeros1). Aucun zéro synthétique : les couples (β, T_j)
avec β ≠ 1/2 ne sont PAS présentés comme des zéros ; ce sont les formules exactes du maître mathématique
(φ = atan(T/β), C_k = exp((φ + kπ)/T), pivot k = ⌈(T log q − φ)/π⌉ − 1) évaluées aux β ordonnés par l'auteur,
à la hauteur d'un zéro publié. Aucun zéro hors ligne n'est calculé ni approché. Statut : VÉRIFICATION
indicative ; un résultat ne réfute jamais un maître, seulement la lecture testée.

Paire de même hauteur : z = (β, T), z* = (1 − β, T). Pour β = 0,4 le miroir est 0,6 (et réciproquement) ;
pour β = 0,8 le miroir est 0,2. La première Tour de la paire est celle du côté inférieur (β < 1/2, z ≺ z*),
la deuxième celle du côté supérieur. Convention de rang RHV3Lean : p_0 = 2 ; Occ(Z_j) = p_{j−1},
p_min(Z_j) = p_j. Sans progression de T, les deux Tours partagent T et ne diffèrent que par la phase :
Δφ = φ(β) − φ(1 − β), |Δφ| ≤ atan(1/T) < 1/T, donc les rayons de même indice diffèrent du facteur
exp(Δφ/T), |log| < 1/T², contre un anneau de largeur π/T.

Démarche habituelle (pivot) sur chaque Tour :
  première Tour  : référence p_min(z) = p_j ; cellule = premier anneau depuis l'origine atteignant p_j ;
  deuxième Tour  : même règle, (F) référence p_min(z) (orientation inchangée) ; (A) référence = le
                   précédent, Occ(z) = p_{j−1} (orientation inversée, lecture A de E084).
Progression potentielle : de l'occurrence au minimum attendu, Δ = log(p_j / p_{j−1}) (la deuxième Tour
consécutive a pour occurrence p_j). Comparée à : la largeur de l'anneau π/T (« rayon »), la part de phase du
rayon φ/T = log C_0 (« phase »), et le décalage de phase entre les deux Tours |Δφ|/T.
"""
import math, os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
D300 = os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")
OUT = os.path.join(HERE, "e085_same_height_two_towers_published_output.md")
pub = [float(l) for l in open(D300) if l.strip()]; assert len(pub) == 300

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(60000)
E071 = {1:4,2:10,3:14,4:22,5:26,6:33,7:37,8:42,9:50,10:53,11:60,12:66,13:70,14:74,15:81}

def phi(b, T): return math.atan(T / b)
def ray(b, T, k): return math.exp((phi(b, T) + k * math.pi) / T)
def coord(b, T, q): return math.ceil((T * math.log(q) - phi(b, T)) / math.pi) - 1
def cell(b, T, q):
    k = coord(b, T, q); return k, ray(b, T, k), ray(b, T, k + 1)
def counted(cp): return max(p for p in PR if p <= cp)

def analyse(beta):
    """Paire (β, 1−β) à chaque hauteur publiée T_j. Retourne une ligne par hauteur."""
    b1, b2 = min(beta, 1 - beta), max(beta, 1 - beta)     # première Tour = côté inférieur
    rows = []
    for j in range(1, 301):
        T = pub[j - 1]
        occ, pmin = PR[j - 1], PR[j]
        # première Tour (côté inférieur), pivot avant
        k1, cm1, cp1 = cell(b1, T, pmin)
        R1 = pmin <= cp1
        # deuxième Tour (côté supérieur), même règle, orientation inchangée (F) puis inversée (A)
        kF, cmF, cpF = cell(b2, T, pmin)
        VF = cpF < pmin
        kA, cmA, cpA = cell(b2, T, occ)
        VA = cpA < pmin
        # progression potentielle et grandeurs de la Tour
        delta = math.log(pmin / occ)
        ring = math.pi / T
        phase1 = phi(b1, T) / T
        dphi = abs(phi(b1, T) - phi(b2, T)) / T
        # progression des rayons terminaux entre les deux Tours (même hauteur)
        towerF = math.log(cpF / cp1)
        towerA = math.log(cpA / cp1)
        # (S) deuxième Tour au MÊME indice k que la première (même nombre de demi-tours) : rayon décalé par la phase seule
        cpS = ray(b2, T, k1 + 1)
        VS = cpS < pmin
        margin = math.log(cp1 / pmin)      # marge entre le rayon terminal de la première Tour et p_min
        rows.append(dict(cpS=cpS, VS=VS, margin=margin, j=j, T=T, occ=occ, pmin=pmin, k1=k1, cp1=cp1, R1=R1,
                         kF=kF, cpF=cpF, VF=VF, kA=kA, cmA=cmA, cpA=cpA, VA=VA, qA=counted(cpA),
                         delta=delta, ring=ring, phase1=phase1, dphi=dphi, towerF=towerF, towerA=towerA,
                         same_ring=(kA == kF)))
    return rows

out = []
def P(s=""):
    out.append(s); print(s, flush=True)

P("# E085 — deux Tours de même hauteur, sans progression de T : pivot sur chaque Tour, progression potentielle contre anneau et phase (Odlyzko zeros1, 300 hauteurs publiées ; β = 0,4 / 0,6 / 0,8 ordonnés par l'auteur)")
P()
P("Couples (β, T_j) : formules exactes évaluées aux β ordonnés, à la hauteur d'un zéro publié ; jamais présentés comme des zéros ; aucun zéro hors ligne calculé. Paire de même hauteur (β, 1−β) : première Tour = côté inférieur, deuxième = côté supérieur. Occ(Z_j) = p_{j−1}, p_min(Z_j) = p_j (p_0 = 2).")
P()
P("## A. Décalage de phase entre les deux Tours de même hauteur (formule, sans premier)")
P()
P("| β (paire) | max |φ(β) − φ(1−β)| sur les 300 T | max |Δφ|/T (décalage des rayons, log) | min π/T (anneau, log) | max du rapport décalage / anneau |")
P("|---|---|---|---|---|")
for beta in (0.4, 0.6, 0.8):
    b1, b2 = min(beta, 1 - beta), max(beta, 1 - beta)
    dp = [abs(phi(b1, T) - phi(b2, T)) for T in pub]
    dpt = [d / T for d, T in zip(dp, pub)]
    rr = [d / (math.pi / T) for d, T in zip(dpt, pub)]
    P(f"| {beta} ↔ {1-beta:.1f} | {max(dp):.3e} | {max(dpt):.3e} | {min(math.pi/T for T in pub):.3e} | {max(rr):.3e} |")
P()
P("Le décalage de phase entre les deux Tours est borné par atan(1/T)/T < 1/T² ; l'anneau a pour largeur π/T. Rapport au plus 1/(πT) : sous 1/44 à T₁, sous 1/1700 à T₃₀₀.")
P()

for beta in (0.4, 0.6, 0.8):
    b1, b2 = min(beta, 1 - beta), max(beta, 1 - beta)
    rows = analyse(beta)
    P(f"## B. β = {beta} (paire {b1:.1f} ↔ {b2:.1f}, première Tour côté {b1:.1f}, deuxième côté {b2:.1f})")
    P()
    P("### B.1 Démarche habituelle (pivot) sur chaque Tour")
    P()
    P("| mesure (300 hauteurs publiées) | valeur |")
    P("|---|---|")
    P(f"| R₁ : p_min ≤ C⁺ à la première Tour | {sum(r['R1'] for r in rows)}/300 |")
    P(f"| k de la première Tour = k_hist (15 états historiques, lus à β = 1/2) | {sum(rows[j-1]['k1'] == E071[j] for j in E071)}/15 |")
    P(f"| k de la deuxième Tour (F) = k de la première Tour (mêmes anneaux, même référence) | {sum(r['kF'] == r['k1'] for r in rows)}/300 |")
    P(f"| (F) deuxième Tour, orientation inchangée, référence p_min : V (C⁺(z*) < p_min) | {sum(r['VF'] for r in rows)}/300 |")
    P(f"| (A) deuxième Tour à rebours, référence = précédent Occ(z) : V (C⁺(z*) < p_min) | {sum(r['VA'] for r in rows)}/300 |")
    P(f"| (A) V sur les 15 hauteurs historiques | {sum(r['VA'] for r in rows[:15])}/15 |")
    P(f"| (A) E ∧ V (R₁ et V) | {sum(r['R1'] and r['VA'] for r in rows)}/300 |")
    P(f"| (A) V faux ⇔ précédent et minimum dans le même anneau de la deuxième Tour | {sum((not r['VA']) == r['same_ring'] for r in rows)}/300 |")
    P(f"| (A) cible comptée q_A < p_min | {sum(r['qA'] < r['pmin'] for r in rows)}/300 |")
    P(f"| (S) deuxième Tour au même indice k que la première (même nombre de demi-tours), rayon décalé par la phase seule : V (C_{{k+1}}(z*) < p_min) | {sum(r['VS'] for r in rows)}/300 |")
    P(f"| (S) V ⇔ marge log(C⁺(z)/p_min) < décalage |Δφ|/T (vérification) | {sum(r['VS'] == (r['margin'] < r['dphi']) for r in rows)}/300 |")
    P(f"| (S) cas où V est vrai (j, T, p_min, C⁺(z), C_{{k+1}}(z*)) | {[(r['j'], round(r['T'],3), r['pmin'], round(r['cp1'],4), round(r['cpS'],4)) for r in rows if r['VS']] or '—'} |")
    P()
    P("### B.2 Progression potentielle Δ = log(p_min / Occ) contre le rayon et la phase")
    P()
    d = np.array([r['delta'] for r in rows]); rg = np.array([r['ring'] for r in rows])
    ph = np.array([r['phase1'] for r in rows]); dp = np.array([r['dphi'] for r in rows])
    P("| comparaison (300 hauteurs) | nombre | min / médiane / max du rapport |")
    P("|---|---|---|")
    P(f"| Δ < π/T (progression sous la largeur de l'anneau) | {int((d < rg).sum())}/300 | {np.min(d/rg):.3f} / {np.median(d/rg):.3f} / {np.max(d/rg):.3f} |")
    P(f"| Δ < φ/T (progression sous la part de phase du rayon, log C_0) | {int((d < ph).sum())}/300 | {np.min(d/ph):.3f} / {np.median(d/ph):.3f} / {np.max(d/ph):.3f} |")
    P(f"| Δ < |Δφ|/T (progression sous le décalage de phase entre les deux Tours) | {int((d < dp).sum())}/300 | {np.min(d/dp):.1f} / {np.median(d/dp):.1f} / {np.max(d/dp):.1f} |")
    mg = np.array([r['margin'] for r in rows])
    P(f"| marge log(C⁺(z)/p_min) < |Δφ|/T (le décalage de phase seul fait passer le rayon sous p_min) | {int((mg < dp).sum())}/300 | {np.min(mg/dp):.2f} / {np.median(mg/dp):.1f} / {np.max(mg/dp):.1f} |")
    P(f"| marge log(C⁺(z)/p_min) < π/T (toujours, par construction du pivot) | {int((mg < rg).sum())}/300 | {np.min(mg/rg):.4f} / {np.median(mg/rg):.3f} / {np.max(mg/rg):.3f} |")
    P()
    P("| bloc | Δ < π/T | (A) V vrai | (A) V faux et Δ < π/T | (A) V vrai et Δ < π/T |")
    P("|---|---|---|---|---|")
    for a, b in [(1, 50), (51, 100), (101, 150), (151, 200), (201, 250), (251, 300)]:
        sub = rows[a-1:b]
        P(f"| Z{a}..Z{b} | {sum(r['delta'] < r['ring'] for r in sub)}/{len(sub)} | {sum(r['VA'] for r in sub)}/{len(sub)} | {sum((not r['VA']) and r['delta'] < r['ring'] for r in sub)} | {sum(r['VA'] and r['delta'] < r['ring'] for r in sub)} |")
    P()
    P("### B.3 Progression des rayons terminaux entre les deux Tours (même hauteur)")
    P()
    tf = np.array([r['towerF'] for r in rows]); ta = np.array([r['towerA'] for r in rows])
    P("| grandeur | min / médiane / max (log) |")
    P("|---|---|")
    P(f"| log C⁺(z*)/C⁺(z), orientation inchangée (F) | {tf.min():.3e} / {np.median(tf):.3e} / {tf.max():.3e} |")
    P(f"| log C⁺(z*)/C⁺(z), à rebours (A) | {ta.min():.4f} / {np.median(ta):.4f} / {ta.max():.4f} |")
    P(f"| (A) recul de la deuxième Tour en anneaux (k_F − k_A) : min / médiane / max | {min(r['kF']-r['kA'] for r in rows)} / {int(np.median([r['kF']-r['kA'] for r in rows]))} / {max(r['kF']-r['kA'] for r in rows)} |")
    P()
    P("Exemples :")
    P()
    P("| j | T | Occ | p_min | Δ | π/T | |Δφ|/T | k₁ | C⁺(z) | k_A | C⁺_A(z*) | V(A) |")
    P("|---|---|---|---|---|---|---|---|---|---|---|---|")
    ex = [1, 2, 3, 15, 19, 50, 100, 200, 300] + [r['j'] for r in rows if not r['VA']][:3]
    for j in sorted(set(ex)):
        r = rows[j-1]
        P(f"| {j} | {r['T']:.3f} | {r['occ']} | {r['pmin']} | {r['delta']:.4f} | {r['ring']:.4f} | {r['dphi']:.2e} | {r['k1']} | {r['cp1']:.3f} | {r['kA']} | {r['cpA']:.3f} | {'oui' if r['VA'] else 'non'} |")
    P()

P("## C. Lecture")
P()
P("- Sans progression de T, les deux Tours ont les mêmes anneaux au décalage de phase près, et ce décalage est au plus 1/T², soit moins d'un millième de l'anneau dès Z₁₀. La démarche habituelle (même référence p_min) donne à la deuxième Tour la même cellule qu'à la première : V est faux partout, quel que soit β (fait compilé `pivotCell_mirror_reaches_expected`, ici vérifié aux β ordonnés).")
P("- La progression potentielle Δ = log(p_min/Occ) est toujours très supérieure au décalage de phase entre les deux Tours : la phase ne peut jamais, à elle seule, faire franchir un premier à un rayon. Elle est inférieure à la largeur de l'anneau dans une part croissante des hauteurs (voir blocs) : c'est exactement là que la deuxième Tour à rebours (A) ne donne pas V (précédent et minimum dans le même anneau), et l'égalité V faux ⇔ même anneau est exacte. Δ < π/T est nécessaire mais non suffisant à l'échec de V (la position des deux premiers dans l'anneau décide).")
P("- Lecture (S), même nombre de demi-tours pour les deux Tours : la deuxième Tour (côté supérieur, φ plus petit) a tous ses rayons sous ceux de la première, du facteur exp(−|Δφ|/T) ; V y est vrai exactement quand p_min tombe dans cette bande sous le rayon terminal de la première Tour, de largeur relative au plus 1/(πT) de l'anneau : 0/300 pour la paire (0,4 ; 0,6), 1/300 pour la paire (0,2 ; 0,8) (Z₃, T = 25,011, p_min = 7, C⁺(z) = 7,005, C₁₅(z*) = 6,998). La marge entre le rayon terminal et p_min est en médiane plusieurs centaines de fois le décalage de phase.")
P("- Le résultat de (A) ne dépend pas de β : la cellule à rebours ne dépend que de T et de l'ordre des deux premiers dans les anneaux ; les comptes V sont identiques pour 0,4, 0,6 et 0,8 aux cas de frontière près.")
P()
P("Rien n'est installé ; aucun maître n'est modifié ; RH_FOUND = FALSE.")

open(OUT, "w").write("\n".join(out) + "\n")
print("WROTE", OUT)
