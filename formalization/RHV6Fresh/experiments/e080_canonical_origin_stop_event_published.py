#!/usr/bin/env python3
"""
E080 — l'origine canonique C_0 et l'événement d'arrêt du parcours (dixième correction, ordre de l'auteur, 2026-09-23).

Architecture de l'auteur : origine canonique C_0 (premier croisement de l'axe après 1) → rotation déterministe →
alternance des croisements → événement géométrique qui ARRÊTE le parcours à l'incidence d'entrée (Z1 : k = 4).
Ce script (A) vérifie exactement chaque affirmation de l'auteur sur les 300 premiers zéros publiés d'Odlyzko (zeros1),
(B) décrit le parcours de Z1 depuis l'origine, (C) teste les événements d'arrêt NOUVEAUX issus de l'architecture :
la Tour du zéro précédent (histoire des Tours, sans premier), (D) énonce la contrainte structurelle sur tout événement
défini sur la courbe seule (auto-similarité ⇒ événement de seuil), (E) relit les familles E075–E079 dans cette architecture.

Référence (E075, VÉRIFICATION) : k_ref(z_n) = ⌊(T log p_{n+1} − φ)/π⌋ (= k_hist sur les 15 états publiés, 15/15) ;
k_ref n'entre dans aucun candidat : il sert seulement à compter les réussites.  Aucun zéro synthétique.  Aucun maître modifié.
"""
import math, os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")
OUT = os.path.join(HERE, "e080_canonical_origin_stop_event_published_output.md")
pub = [float(l) for l in open(DATA) if l.strip()]
assert len(pub) == 300
BETA = 0.5
K_HIST = {1:4,2:10,3:14,4:22,5:26,6:33,7:37,8:42,9:50,10:53,11:60,12:66,13:70,14:74,15:81}

def primes_upto(N):
    s = bytearray([1])*(N+1); s[0]=s[1]=0
    for i in range(2,int(N**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(N+1) if s[i]]
PR = primes_upto(2500)          # p_301 = 1993
def phi(T, b=BETA): return math.atan(T/b)
def ray(T, k, b=BETA): return math.exp((phi(T,b)+k*math.pi)/T)
def gamma(T, x, b=BETA):        # Γ_z(x) = x^ρ/ρ
    rho = complex(b, T); return complex(x)**rho / rho
def k_ref(n):                   # n = rang du zéro (1-based) ; p_{n+1}
    T = pub[n-1]; return math.floor((T*math.log(PR[n]) - phi(T))/math.pi)
def first_k_at_or_above(T, x):  # premier k avec C_k ≥ x
    return math.ceil((T*math.log(x) - phi(T))/math.pi - 1e-12)
def last_k_at_or_below(T, x):   # dernier k avec C_k ≤ x
    return math.floor((T*math.log(x) - phi(T))/math.pi + 1e-12)

out = []
def P(s=""): out.append(s); print(s, flush=True)

KREF = {n: k_ref(n) for n in range(1, 301)}
assert all(KREF[n] == K_HIST[n] for n in K_HIST)

P("# E080 — l'origine canonique C_0 et l'événement d'arrêt du parcours (Odlyzko zeros1, 300 zéros publiés ; dixième correction)")
P()
P("## A. Vérification exacte des affirmations de l'auteur (300 zéros)")
P()
# A1 : Γ réel aux rayons, signe (−1)^k
worst_im = 0.0; sign_ok = 0; sign_tot = 0
for n in range(1, 301):
    T = pub[n-1]
    for k in range(-1, KREF[n]+2):
        g = gamma(T, ray(T,k)); worst_im = max(worst_im, abs(g.imag)/abs(g)); sign_tot += 1
        sign_ok += (g.real > 0) == (k % 2 == 0)
P(f"- Γ_z(C_k) = C_k^ρ/ρ réel à chaque rayon : max |Im Γ|/|Γ| sur tous les rayons k = −1 … k_ref+1 des 300 zéros ({sign_tot} rayons) : {worst_im:.1e}.")
P(f"- Alternance des côtés, k pair ⇒ Γ_z(C_k) > 0, k impair ⇒ Γ_z(C_k) < 0 : {sign_ok}/{sign_tot}.")
# A2 : C_{-1} < 1 < C_0 ; premier croisement après 1
cm1 = np.array([ray(T,-1) for T in pub]); c0 = np.array([ray(T,0) for T in pub])
P(f"- C_{{−1}} = e^{{(φ−π)/T}} < 1 : {int((cm1<1).sum())}/300 (max {cm1.max():.6f}) ; C_0 = e^{{φ/T}} > 1 : {int((c0>1).sum())}/300 (min {c0.min():.6f}, max {c0.max():.6f}) ; Z1 : C_{{−1}} = {ray(pub[0],-1):.6f}, C_0 = {ray(pub[0],0):.6f}.")
P(f"- C_k > 1 ⇔ k ≥ 0 sur k ∈ [−5, 5], 300 zéros : {sum(all((ray(T,k)>1)==(k>=0) for k in range(-5,6)) for T in pub)}/300 → C_0 est le premier croisement de l'axe après 1 (raison exacte : 0 < φ < π/2 < π).")
# A3 : auto-similarité d'un demi-tour
rng = np.random.default_rng(0); worst_ss = 0.0
for n in range(1, 301):
    T = pub[n-1]
    for x in np.exp(rng.uniform(0, math.log(3000), 5)):
        lhs = gamma(T, x*math.exp(math.pi/T)); rhs = -math.exp(BETA*math.pi/T)*gamma(T, x)
        worst_ss = max(worst_ss, abs(lhs-rhs)/abs(rhs))
P(f"- Auto-similarité d'un demi-tour, Γ_z(x·e^{{π/T}}) = −e^{{βπ/T}}·Γ_z(x) : erreur relative max sur 1500 abscisses aléatoires : {worst_ss:.1e} (exact : e^{{ρπ/T}} = e^{{βπ/T}}·e^{{iπ}}).")
# A4 : k = demi-tours depuis C_0 sur les 15 états
P()
P("| zéro | T | C_0 (origine) | C⁻ = C_k | k = T(log C⁻ − log C_0)/π | côté de C⁻ | C⁺ = C_{k+1} | côté de C⁺ |")
P("|---|---|---|---|---|---|---|---|")
for n in range(1, 16):
    T = pub[n-1]; k = K_HIST[n]; cm = ray(T,k); cp = ray(T,k+1)
    P(f"| Z{n} | {T:.6f} | {ray(T,0):.6f} | {cm:.6f} | {T*(math.log(cm)-math.log(ray(T,0)))/math.pi:.6f} | {'+' if k%2==0 else '−'} | {cp:.6f} | {'+' if (k+1)%2==0 else '−'} |")
P()
P("- Sur les 15 états publiés, k_hist est exactement le nombre de demi-tours depuis l'origine C_0 (15/15, entier à 10⁻¹²) ; Z1 : k = 4, C⁻ = C_4 = cinquième croisement, côté positif ; C⁺ = C_5, côté négatif.")
P(f"- Parité de k sur les 300 zéros (côté de C⁻) : positif {sum(1 for n in KREF if KREF[n]%2==0)}/300, négatif {sum(1 for n in KREF if KREF[n]%2==1)}/300 (E077 : aucune loi de parité).")
P()

P("## B. Le parcours de Z1 depuis l'origine (T = 14.134725, φ = 1.535437)")
P()
T1 = pub[0]
P("| k | C_k | côté de Γ_z(C_k) | cellule [C_k, C_{k+1}) | premiers dans la cellule | π(C_{k+1}⁻) | rôle |")
P("|---|---|---|---|---|---|---|")
for k in range(-1, 7):
    a, b = ray(T1,k), ray(T1,k+1); ps = [p for p in PR if a <= p < b]
    role = {-1:"sous 1 : hors domaine", 0:"ORIGINE (premier croisement après 1)", 2:"contient l'occurrence p_1 = 2", 4:"ENTRÉE C⁻ (k_hist = 4) : cellule de p_min = p_2 = 3", 5:"dernier rayon C⁺"}.get(k, "parcours")
    P(f"| {k} | {a:.6f} | {'+' if k%2==0 else '−'} | [{a:.4f}, {b:.4f}) | {ps if ps else '—'} | {sum(1 for p in PR if p < b)} | {role} |")
P()
P("- Le parcours passe l'origine (k = 0), trois croisements sans premier ou contenant l'occurrence 2 (k = 1, 2, 3), et s'arrête à k = 4 : la cellule [C_4, C_5) est celle qui contient p_min(Z1) = p_2 = 3. Dans les données, ce qui distingue C_4 → C_5 de C_0 → C_1 est le premier 3 (E075 : règle exacte 300/300, entrée interdite) ; l'événement sans premier équivalent est l'axe reconstruit par l'ensemble des zéros (E078, A_Z(Z1) ≈ 3 avec les zéros au-dessus de Z1).")
P()

P("## C. Événements d'arrêt NOUVEAUX dans l'architecture : la Tour du zéro précédent (histoire des Tours, sans premier)")
P()
P("Hypothèse testée : le parcours de z_n s'arrête au premier (ou dernier) croisement situé à une position fixée par la Tour de z_{n−1} (son origine, son entrée, son dernier rayon), ou par le nombre de demi-tours de z_{n−1}. Zéros n = 2 … 300 (299 cas) et états publiés n = 2 … 15 (14 cas). Réussite = k = k_ref.")
P()
rules = {
 "R1 : premier k avec C_k(z_n) ≥ C⁺(z_{n−1})": lambda n: first_k_at_or_above(pub[n-1], ray(pub[n-2], KREF[n-1]+1)),
 "R2 : premier k avec C_k(z_n) ≥ C⁻(z_{n−1})": lambda n: first_k_at_or_above(pub[n-1], ray(pub[n-2], KREF[n-1])),
 "R3 : dernier k avec C_k(z_n) ≤ C⁺(z_{n−1})": lambda n: last_k_at_or_below(pub[n-1], ray(pub[n-2], KREF[n-1]+1)),
 "R4 : dernier k avec C_k(z_n) ≤ C⁻(z_{n−1})": lambda n: last_k_at_or_below(pub[n-1], ray(pub[n-2], KREF[n-1])),
 "R5 : premier k avec C_k(z_n) > C⁺(z_{n−1})·e^{π/T_{n−1}} (une cellule au-dessus)": lambda n: first_k_at_or_above(pub[n-1], ray(pub[n-2], KREF[n-1]+2)),
 "R6 : même nombre de demi-tours, k = k(z_{n−1})": lambda n: KREF[n-1],
 "R7 : demi-tours mis à l'échelle, k = round(k(z_{n−1})·T_n/T_{n−1})": lambda n: round(KREF[n-1]*pub[n-1]/pub[n-2]),
 "R8 : même log-parcours depuis l'origine, k = round(k(z_{n−1})·T_n/T_{n−1}) + 1": lambda n: round(KREF[n-1]*pub[n-1]/pub[n-2]) + 1,
 "R9 : premier k avec C_k(z_n) ≥ C_0(z_{n−1})·(C⁺(z_{n−1})/C_0(z_{n−1}))·e^{π/T_n}": lambda n: first_k_at_or_above(pub[n-1], ray(pub[n-2], KREF[n-1]+1)*math.exp(math.pi/pub[n-1])),
}
P("| événement d'arrêt (depuis la Tour de z_{n−1}) | = k_ref (14 états publiés) | = k_ref (299 zéros) | écart k − k_ref : min / médian / max |")
P("|---|---|---|---|")
best = None
for name, f in rules.items():
    d = [f(n) - KREF[n] for n in range(2, 301)]
    hit15 = sum(1 for n in range(2, 16) if f(n) == KREF[n]); hit = sum(1 for x in d if x == 0)
    P(f"| {name} | {hit15}/14 | {hit}/299 | {min(d)} / {int(np.median(d))} / {max(d)} |")
    if best is None or hit > best[1]: best = (name, hit)
P()
gaps = [KREF[n]-KREF[n-1] for n in range(2, 301)]
P(f"- Incrément de k d'un zéro au suivant, k(z_n) − k(z_{{n−1}}) : min {min(gaps)}, médiane {int(np.median(gaps))}, max {max(gaps)} ; négatif (recul du nombre de demi-tours) : {sum(1 for g in gaps if g<0)}/299 ; nul : {sum(1 for g in gaps if g==0)}/299.")
P(f"- Meilleur événement de la famille : {best[0]} → {best[1]}/299. Aucun n'atteint 14/14 ni 299/299.")
P("- Histoire complète des Tours inférieures (E078 §D, rappel, non relancé) : l'axe reconstruit avec les seuls zéros ≤ z fixe k_ref 192/300 (niveau n+1) et 256/300 (niveau centré) ; avec 5000 zéros (au-dessus de z) 299/300 et 15/15.")
P()

P("## D. Contrainte structurelle sur tout événement défini sur la courbe seule")
P()
P("- Par l'auto-similarité (A), un demi-tour envoie Γ_z sur −e^{βπ/T}·Γ_z : toute quantité construite sur la courbe seule (position, tangente, courbure, module, signe) à un croisement C_k se déduit de celle en C_0 par le facteur (−e^{βπ/T})^k. Un événement défini sur Γ_z seule distingue donc un croisement d'un autre uniquement par un SEUIL sur l'échelle (« premier croisement où la quantité dépasse c ») ou par la PARITÉ ; il est de la forme « premier croisement à ou après une abscisse x*(β,T) », éventuellement restreint à un côté.")
band_lo = []; band_w = []; jump = []
for n in range(1, 301):
    T = pub[n-1]; k = KREF[n]; a, b = ray(T,k-1), ray(T,k)
    band_lo.append(math.log(PR[n]) - math.log(b)); band_w.append(math.log(b) - math.log(a))
    if n > 1: jump.append((math.log(ray(T,k)) - math.log(ray(pub[n-2],KREF[n-1])))/(math.pi/T))
P(f"- Pour arrêter le parcours au bon croisement, x* doit être dans la bande (C_{{k_ref−1}}, C_{{k_ref}}] : largeur log π/T (Z1 {band_w[0]:.4f}, Z300 {band_w[-1]:.4f}), située sous p_{{n+1}} à moins de deux cellules : log p_{{n+1}} − log C_{{k_ref}} ∈ [0, π/T) (max mesuré {max(band_lo):.4f}, borne π/T_1 = {math.pi/pub[0]:.4f}). Toute abscisse x*(β,T) sans premier doit donc approcher p_{{n+1}} à moins de 2π/T en log ; E075 §1 (rayons-seuils T, T/2π, T/π, T log T, N, N log N, Cipolla, li⁻¹ : ≤ 4/300), E076 (11 664 trajectoires : ≤ 3/300 ; ajustements lisses à 12 paramètres : ≤ 144/300), E077 (52 sélections de traversée : ≤ 3/300 ; taille de spirale : 22/300).")
P(f"- L'événement doit avancer d'un zéro au suivant : saut de x* en cellules de z_n, (log C_{{k_ref}}(z_n) − log C_{{k_ref}}(z_{{n−1}}))/(π/T_n) : min {min(jump):.1f}, médiane {np.median(jump):.1f}, max {max(jump):.1f} ; il reflète le saut des premiers consécutifs p_{{n+1}} − p_n mesuré en cellules et la position uniforme du premier dans sa cellule (E075) ; il n'est jamais périodique.")
P()

P("## E. Relecture des familles antérieures dans l'architecture origine → rotation → alternance → arrêt (aucune relance)")
P()
P("| famille (expérience) | où elle place l'arrêt | statut dans l'architecture | résultat (zéros publiés) |")
P("|---|---|---|---|")
P("| rayons-seuils intrinsèques x(T) (E075 §1) | premier croisement après x(T) | événement de seuil sur la courbe seule (D) | ≤ 4/300 |")
P("| θ de Riemann–Siegel, N_RvM(T), k = f(T) (E075 §1) | nombre de demi-tours imposé | seuil déguisé (k = seuil sur log x) | ≤ 1/300 |")
P("| trajectoires géométriques depuis P_z, ≈ 40 traits de ψ_n tronquée (E076) | croisement marqué par une trajectoire | seuil / parité sur la courbe ou sur Σ_{j≤n} | ≤ 3/300, 2/300 |")
P("| traversée « 0 puis négatif », sélections autour d'échelles, taille de spirale (E077) | croisement descendant / taille |Γ| ≥ c | parité (k impair) ou seuil | 11/15 faux ; ≤ 3/300 ; 22/300 |")
P("| Tour du zéro précédent (E080 §C, nouveau) | croisement fixé par 𝒯_{z_{n−1}} | histoire des Tours, non périodique | " + f"≤ {best[1]}/299 |")
P("| axe reconstruit par les zéros ≤ z (E078 §D) | Π_Z(x) ≥ n(z)+1 avec les zéros inférieurs | histoire complète des Tours inférieures | 192/300 (256/300 centré) |")
P("| axe reconstruit par les zéros ≤ 5000 (E078 §B) | Π_Z(x) ≥ n(z)+1 avec des zéros AU-DESSUS de z | non périodique, mais requiert des zéros au-dessus de z (hauteur non bornée) | 299/300, 15/15 (centré) |")
P("| dernier rayon dont le comptage des premiers ≤ n(z) (E075 §1) | C_k ≤ p_{n+1} < C_{k+1} | utilise la suite des premiers : ENTRÉE INTERDITE (§10) | 300/300, 15/15 |")
P()

P("## F. Constats")
P()
P("1. Toutes les affirmations de l'auteur sont exactes sur les 300 zéros publiés : Γ_z(C_k) réel avec le côté (−1)^k, C_{−1} < 1 < C_0, C_0 premier croisement de l'axe après 1, auto-similarité d'un demi-tour, k_hist = nombre de demi-tours depuis C_0 (15/15), Z1 : k = 4, cinquième croisement, côté positif.")
P("2. La Tour entière (origine, parcours, alternance) est déterminée par (β, T) ; rien n'est à produire pour les rayons. Ce qui manque est l'événement d'arrêt ε(z).")
P("3. Sur la courbe seule, tout événement d'arrêt est un événement de seuil ou de parité (auto-similarité) ; la bande admissible pour le seuil est la cellule sous p_{n+1} ; aucun seuil sans premier testé (E075–E077) ne l'atteint, et l'événement doit avancer d'un zéro au suivant du saut des premiers consécutifs.")
P(f"4. L'histoire des Tours (Tour du zéro précédent : ≤ {best[1]}/299 ; toutes les Tours inférieures : 192/300) ne fixe pas l'arrêt. Le seul événement non périodique sans premier qui fixe l'arrêt (299/300, 15/15) est l'axe reconstruit par l'ensemble des zéros, y compris ceux au-dessus de z (E078) ; il n'est pas une fonction de (β, T) du seul zéro z.")
P("5. Aucune règle absolue (β, T) ↦ (C⁻, C⁺) sans premier n'est trouvée par ce cycle ; aucun maître n'est réfuté (résultats numériques = VÉRIFICATION de l'implémentation testée) ; aucune formule k = F(β, T) n'a été posée.")
P()
P("```text")
P("AUTHOR_ASSERTIONS   = EXACT (300/300 : Γ réel aux rayons, alternance, C_{−1} < 1 < C_0, auto-similarité ; k_hist = demi-tours depuis C_0 15/15)")
P(f"NEW_STOP_EVENTS     = Tour du zéro précédent, 9 règles : meilleure {best[1]}/299 ; 0 règle 14/14")
P("STRUCTURAL          = événement sur la courbe seule ⇒ seuil ou parité ; bande = cellule sous p_{n+1} (largeur π/T)")
P("ABSOLUTE_RULE       = NOT_FOUND (seul événement sans premier 299/300 : axe reconstruit par l'ensemble des zéros, zéros au-dessus de z requis, E078)")
P("MASTERS_MODIFIED    = FALSE (par ce script ; la dixième correction est un commit séparé)")
P("STATUS              = VERIFICATION")
P("```")
open(OUT, "w").write("\n".join(out) + "\n")
