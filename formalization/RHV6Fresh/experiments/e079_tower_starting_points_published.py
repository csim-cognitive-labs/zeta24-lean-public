#!/usr/bin/env python3
"""
E079 — les deux points de départ de la Tour (rayons k = 0 et k = 1) et leur lien exact avec (β, T)
(ordre de l'auteur, 2026-09-23 : « quand k = 0 on obtient le point de départ de la Tour ; il nous faut
ces deux points de départ ; détermine-les ; à partir d'eux le lien avec β et T »).

Zéros : Odlyzko zeros1, 300 premiers zéros publiés (β = 1/2).  Aucun zéro synthétique.  Statut : VÉRIFICATION.
Rien n'est modifié ailleurs (maîtres, Lean).  Aucun premier n'entre nulle part.

Définitions (formules tangentielles des maîtres) :
  φ(β,T) = atan(T/β) ;  C_k = exp((φ + kπ)/T) ;  point de départ = (C_0, C_1) = (e^{φ/T}, e^{(φ+π)/T}).
Lien exact (inversions compilées `recovers_T`, `recovers_beta`, Tower/ProperTower.lean) :
  T = π / log(C_1/C_0) ;  β = T / tan(T log C_0).
"""
import math, os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")
OUT = os.path.join(HERE, "e079_tower_starting_points_published_output.md")
pub = [float(l) for l in open(DATA) if l.strip()]
assert len(pub) == 300
BETA = 0.5
def phi(T, b=BETA): return math.atan(T / b)
def ray(T, k, b=BETA): return math.exp((phi(T, b) + k * math.pi) / T)

out = []
def P(s=""):
    out.append(s); print(s, flush=True)

P("# E079 — les deux points de départ de la Tour (k = 0, 1) et leur lien exact avec (β, T) (Odlyzko zeros1, 300 zéros publiés)")
P()
P("## A. Tableau de l'auteur pour Z1 (T = 14.134725141735), depuis k = 0")
P()
T1 = 14.134725141735
P("| k | C_k | C_{k+1} |")
P("|---|---|---|")
for k in range(7):
    P(f"| {k} | {ray(T1,k):.6f} | {ray(T1,k+1):.6f} |")
P()
author = [(1.114748,1.392206),(1.392206,1.738721),(1.738721,2.171483),(2.171483,2.711959),(2.711959,3.386957),(3.386957,4.229959),(4.229959,5.282783)]
err = max(max(abs(ray(T1,k)-a), abs(ray(T1,k+1)-b)) for k,(a,b) in enumerate(author))
P(f"- écart maximal aux 14 valeurs de l'auteur : {err:.1e} (exact à l'arrondi 10⁻⁶).")
P()

P("## B. Points de départ (C_0, C_1) des 300 zéros publiés")
P()
P("| n | T | φ | C_0 = e^{φ/T} | C_1 = e^{(φ+π)/T} | C_1/C_0 = e^{π/T} | T log C_0 = φ |")
P("|---|---|---|---|---|---|---|")
for n in list(range(1, 16)) + [50, 100, 200, 300]:
    T = pub[n-1]; c0 = ray(T, 0); c1 = ray(T, 1)
    P(f"| {n} | {T:.6f} | {phi(T):.6f} | {c0:.6f} | {c1:.6f} | {c1/c0:.6f} | {T*math.log(c0):.6f} |")
P()
C0 = np.array([ray(T, 0) for T in pub]); C1 = np.array([ray(T, 1) for T in pub]); TT = np.array(pub)
P(f"- C_0 ∈ [{C0.min():.6f}, {C0.max():.6f}] : le point de départ est toujours dans (1, e^{{π/(2T)}}) car φ ∈ (π/2 − β/T, π/2) ; C_0 → 1 quand T → ∞ (C_0 = 1 + π/(2T) + O(1/T²) : écart max {np.max(np.abs(C0 - (1 + math.pi/(2*TT)))):.1e}).")
P(f"- C_1 ∈ [{C1.min():.6f}, {C1.max():.6f}] ; C_1/C_0 = e^{{π/T}} exactement (écart max {np.max(np.abs(C1/C0 - np.exp(math.pi/TT))):.1e}).")
P()

P("## C. Lien exact avec (β, T) depuis les deux points de départ")
P()
Trec = math.pi / np.log(C1 / C0)
Brec = Trec / np.tan(Trec * np.log(C0))
P(f"- T = π / log(C_1/C_0) : écart max |T_rec − T| = {np.max(np.abs(Trec - TT)):.1e} sur 300 zéros.")
P(f"- β = T / tan(T log C_0) : écart max |β_rec − 1/2| = {np.max(np.abs(Brec - BETA)):.1e} sur 300 zéros.")
P("- Ce sont les inversions compilées `recovers_T` et `recovers_beta` (Tower/ProperTower.lean) appliquées à la paire `analyticPairAt z 0` ; elles valent pour toute paire (C_k, C_{k+1}) (périodicité de la tangente) : la paire k = 0 n'a pas de privilège dans l'inversion.")
P()
P("## D. Les deux points de départ des deux Tours d'un couple hors ligne (algèbre seule, aucun point hors ligne évalué)")
P()
P("- z = (β, T), z* = (1−β, T) : C_0(z) = e^{atan(T/β)/T}, C_0(z*) = e^{atan(T/(1−β))/T} ; C_0(z)/C_0(z*) = exp((φ − φ*)/T) avec φ − φ* = atan(T(1−2β)/(β(1−β)+T²)) (E076 P4). Sur la ligne, φ = φ* et les deux points de départ coïncident ; hors ligne ils diffèrent d'un facteur 1 + O((1−2β)/T³).")
P("- Le pas d'un rayon au suivant, e^{π/T}, est le même pour les deux Tours (même T).")
P()
P("## E. Constats")
P()
P("1. Les deux points de départ sont déterminés exactement par (β, T) : C_0 = e^{φ/T}, C_1 = C_0·e^{π/T}, φ = atan(T/β). Tableau de l'auteur pour Z1 : exact.")
P("2. Réciproquement (β, T) se lit exactement sur (C_0, C_1) : T = π/log(C_1/C_0), β = T/tan(T log C_0) (10⁻¹² sur 300 zéros ; théorèmes compilés).")
P("3. La paire (C_0, C_1) est, dans le Lean actuel, `analyticPairAt z 0` : un contrôle analytique de formule, non un contact de la Tour (maîtres, sixième correction ; commit f8a880b4 « branche principale k = 0 appelée état propre » enregistré comme erreur de représentation). Le texte des maîtres et la formulation de l'auteur (« k = 0 donne le point de départ de la Tour ») diffèrent sur le statut de cette paire ; rien n'est modifié ici, la décision est celle de l'auteur.")
P("4. L'entrée est C⁻ = C_0·e^{kπ/T} : k demi-tours après le point de départ (E075). Les points de départ fixent l'échelle et le pas, pas k.")
P()
P("```text")
P("START_POINTS       = (C_0, C_1) = (e^{φ/T}, e^{(φ+π)/T}), φ = atan(T/β) ; Z1 : (1.114748, 1.392206) ; tableau de l'auteur exact")
P(f"LINK_TO_BETA_T     = T = π/log(C_1/C_0), β = T/tan(T log C_0) : exact (10⁻¹²), compilé (recovers_T, recovers_beta)")
P("LEAN_STATUS        = analyticPairAt z 0 (contrôle analytique) ; statut « point de départ de la Tour » non inscrit aux maîtres")
P("MASTERS_MODIFIED   = FALSE")
P("STATUS             = VERIFICATION")
P("```")
open(OUT, "w").write("\n".join(out) + "\n")
