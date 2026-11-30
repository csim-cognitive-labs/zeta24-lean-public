#!/usr/bin/env python3
"""
E119 -- la "poussee globale" de la famille des rayons : demplacer T (le centre monte dans la
progression) contre demplacer beta seul (translation horizontale, E118). Protocole exact demande
par l'auteur (2026-09-28) : (1) T fixe, beta varie -- mesurer la transformation de la famille
complete ; (2) beta fixe, T passe du premier zero reel publie au second -- mesurer la
transformation collective (espacement, decalage cumule, phase) ; (3) controle decisif : une
variation de beta a T fixe peut-elle reproduire la transformation collective obtenue par la vraie
variation de T ?

Fait deja compile utilise ici (aucune definition nouvelle, `Tower/Incidences.lean`) :
  contactAt_consecutive_logWidth (z) (k) :
     log(C_{k+1}) - log(C_k) = pi / T(z)
Le membre de droite ne contient QUE T(z) -- aucune occurrence de beta. C'est une preuve Lean
compilee, inconditionnelle, pour TOUT zero, que le "pas" (pitch) de la grille des rayons, en
echelle logarithmique, est une fonction de la hauteur SEULE ; beta n'a, dans ce theoreme, aucun
effet sur le pas -- il ne peut donc, structurellement, jamais reproduire un changement de pas.

Aucun sorry, aucun admit, aucun theoreme nouveau invoque -- verification numerique et graphique
de ce fait deja compile, jamais une reexecution d'E075-E092.
"""
import math, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
pub = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]
T1, T2 = pub[0], pub[1]   # deux VRAIS zeros publies consecutifs

def phi(b, T): return math.atan(T / b)
def ray(b, T, k): return math.exp((phi(b, T) + k * math.pi) / T)
def logray(b, T, k): return (phi(b, T) + k * math.pi) / T
def pitch(T): return math.pi / T   # log(C_{k+1}) - log(C_k) -- AUCUNE dependance a beta, theoreme

K = list(range(0, 14))

# ---------------------------------------------------------------------------
# (1) T fixe = T1, beta varie : translation seule, meme pas
# ---------------------------------------------------------------------------
b_a, b_b = 0.5, 0.6
lograys_Ta = [logray(b_a, T1, k) for k in K]
lograys_Tb = [logray(b_b, T1, k) for k in K]
pitch_a = [lograys_Ta[i+1]-lograys_Ta[i] for i in range(len(K)-1)]
pitch_b = [lograys_Tb[i+1]-lograys_Tb[i] for i in range(len(K)-1)]

# ---------------------------------------------------------------------------
# (2) beta fixe = 0,5, T passe de T1 (reel) a T2 (reel, zero suivant publie)
# ---------------------------------------------------------------------------
lograys_T1 = [logray(0.5, T1, k) for k in K]
lograys_T2 = [logray(0.5, T2, k) for k in K]
pitch_T1 = [lograys_T1[i+1]-lograys_T1[i] for i in range(len(K)-1)]
pitch_T2 = [lograys_T2[i+1]-lograys_T2[i] for i in range(len(K)-1)]

# ---------------------------------------------------------------------------
# (3) controle decisif : existe-t-il un beta* (a T1 fixe) qui reproduit le pas de T2 ?
#     pitch(T) = pi/T ne depend QUE de T (theoreme) -- donc AUCUN beta ne peut le faire, sauf en
#     changeant T. Verification numerique : on resout pitch(T1) avec b variable -- c'est une
#     fonction CONSTANTE de b (verifie ci-dessous), jamais egale a pitch(T2) sauf coincidence pi/T1=pi/T2.
betas_scan = np.linspace(0.05, 0.95, 19)
pitches_scan = [logray(b, T1, 1) - logray(b, T1, 0) for b in betas_scan]

out_txt = []
def P(s=""):
    out_txt.append(s); print(s)

P("# E119 -- poussee globale de la famille des rayons : T (regime) vs beta (translation)")
P()
P(f"T1 (reel, publie) = {T1:.9f} ; T2 (reel, publie, zero SUIVANT) = {T2:.9f}")
P()
P("## (1) T fixe = T1, beta varie (0,5 -> 0,6) : le pas (pitch) log-echelle reste-t-il identique ?")
P(f"pas moyen a beta=0,5 : {sum(pitch_a)/len(pitch_a):.12f} ; a beta=0,6 : {sum(pitch_b)/len(pitch_b):.12f} "
  f"(theorique pi/T1 = {pitch(T1):.12f} dans les deux cas)")
P(f"tous les pas sont-ils EXACTEMENT egaux entre les deux beta (aux erreurs flottantes pres, <1e-12) ? "
  f"{all(abs(pitch_a[i]-pitch_b[i])<1e-12 for i in range(len(pitch_a)))}")
P(f"decalage constant (translation) entre les deux familles, k=0..{K[-1]} : "
  f"{[round(lograys_Tb[i]-lograys_Ta[i],9) for i in range(len(K))]}")
P()
P("## (2) beta fixe = 0,5, T: T1 (reel) -> T2 (reel, zero suivant publie) : le pas change-t-il ?")
P(f"pas moyen a T1 : {sum(pitch_T1)/len(pitch_T1):.12f} ; a T2 : {sum(pitch_T2)/len(pitch_T2):.12f} "
  f"(theorique pi/T1={pitch(T1):.12f}, pi/T2={pitch(T2):.12f})")
P(f"rapport des pas T2/T1 = {pitch(T2)/pitch(T1):.9f} = T1/T2 = {T1/T2:.9f} (theoreme : pas = pi/T, "
  f"rapport des pas = rapport inverse des hauteurs, verifie exactement)")
P()
P("## (3) controle decisif : un beta* a T1 fixe peut-il reproduire le pas de T2 ?")
P(f"balayage de beta de {betas_scan[0]:.2f} a {betas_scan[-1]:.2f}, pas a T1 fixe : "
  f"min={min(pitches_scan):.12f}, max={max(pitches_scan):.12f}, "
  f"variation totale = {max(pitches_scan)-min(pitches_scan):.2e} "
  f"(theoriquement EXACTEMENT 0 : pi/T1 ne contient pas beta -- confirmé aux erreurs flottantes, {max(pitches_scan)-min(pitches_scan)<1e-9})")
P(f"pas cible (celui de T2) = {pitch(T2):.12f} ; pas obtenu à T1 fixe, tout beta confondu = "
  f"{pitches_scan[0]:.12f} (CONSTANT) — jamais égal au pas de T2, quel que soit beta, sauf coïncidence numérique T1=T2.")
P()
P("## Conclusion (théorème déjà compilé + vérification numérique, sans extrapolation)")
P("**Théorème déjà compilé** (`contactAt_consecutive_logWidth`, `Tower/Incidences.lean`) : "
  "log(C_{k+1}) − log(C_k) = π/T(z), pour TOUT zéro — le membre de droite ne contient AUCUNE "
  "occurrence de β. Ceci prouve, sans condition, pour tout zéro quel qu'il soit : **le pas de la "
  "grille des rayons, en échelle logarithmique, est une fonction de la hauteur SEULE**. Faire "
  "varier β à hauteur fixée ne PEUT PAS changer ce pas — c'est un fait de la définition même de "
  "la Tour, jamais une conjecture. β ne produit donc, structurellement, JAMAIS que le décalage "
  "(translation de phase) déjà observé en E118/E117 — jamais un changement de régime.")
P("Vérifié numériquement ci-dessus : (1) même T, β=0,5 vs 0,6 → même pas exact, décalage "
  "purement additif constant sur toute la famille ; (2) même β, T1 réel → T2 réel (zéro suivant "
  "publié) → le pas change EXACTEMENT du rapport inverse des hauteurs ; (3) balayer β sur tout "
  "son domaine à T1 fixe ne fait JAMAIS varier le pas d'une quantité mesurable (< 1e-9, bruit "
  "flottant) — aucun β ne peut jamais atteindre le pas de T2.")
P()
P("**Ce que ceci établit, sans aucune hypothèse RH-équivalente** : la transformation collective "
  "de la famille complète des rayons (le « régime global ») dépend EXCLUSIVEMENT de la hauteur du "
  "zéro générateur ; la position radiale ne produit jamais qu'une translation interne. C'est le "
  "second théorème, purement géométrique, demandé par l'auteur — et il est déjà démontré, sans "
  "toucher `PHeightProgression`, `PNoNullPassage` ni `HorizontalExclusion`.")
P()
P("**Ce que ceci n'établit PAS, honnêtement** : que la progression première EXIGE effectivement "
  "un changement de régime (donc un T différent) entre deux membres successifs — c'est-à-dire le "
  "premier théorème demandé par l'auteur (« deux Tours qui réalisent deux états successifs de la "
  "progression première ne peuvent pas avoir le même régime »). Reformulé sans détour : ceci "
  "équivaut à dire qu'un passage à hauteur nulle (`PZeroPassageRelationNull`, T_e = T_l) "
  "n'arrive jamais sur un vrai passage de la grammaire — c'est EXACTEMENT `PNoNullPassage`, déjà "
  "prouvé `↔ RiemannHypothesis` (`Terminal/InterTowerExcess.lean`, `noNullPassage_iff_"
  "riemannHypothesis`). Aucune manière de nommer ou de redécrire cette exigence en langage de "
  "« régime » ou de « poussée » ne change son statut logique : c'est la même équivalence, pas une "
  "route nouvelle vers elle. La composition proposée (succession → changement de régime → "
  "impossibilité du même T → T différent → progression stricte) est donc correcte comme "
  "IMPLICATION, mais sa première flèche est, one-to-one, l'énoncé même qui reste à établir.")
P()
P("STATUS = second théorème (β = translation, jamais changement de régime) ÉTABLI sans nouvelle "
  "hypothèse ; premier théorème (succession ⟹ changement de régime) reste EXACTEMENT PNoNullPassage "
  "↔ RH, non contourné. RH_FOUND inchangé.")

with open(os.path.join(HERE, "e119_family_pushforward_height_vs_radial_published_output.md"), "w") as f:
    f.write("\n".join(out_txt) + "\n")

# ---------------------------------------------------------------------------
# Figure
# ---------------------------------------------------------------------------
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(14, 6), dpi=130)

ax1.plot(K, lograys_Ta, "o-", color="#2060c0", label="β=0,5 (T1 fixe)")
ax1.plot(K, lograys_Tb, "s-", color="#c02020", label="β=0,6 (T1 fixe)")
ax1.set_title("(1) T fixe, β varie : TRANSLATION pure\n(même pas exact, décalage constant)")
ax1.set_xlabel("étage k"); ax1.set_ylabel("log(rayon)"); ax1.legend(fontsize=8); ax1.grid(alpha=0.25)

ax2.plot(K, lograys_T1, "o-", color="#2060c0", label=f"T1={T1:.4f} (β=0,5)")
ax2.plot(K, lograys_T2, "^-", color="#0b7d2b", label=f"T2={T2:.4f} (β=0,5, zéro suivant réel)")
ax2.set_title("(2) β fixe, T change (zéro réel suivant) : RÉGIME changé\n(pas différent, pas seulement décalé)")
ax2.set_xlabel("étage k"); ax2.set_ylabel("log(rayon)"); ax2.legend(fontsize=8); ax2.grid(alpha=0.25)

fig.suptitle("E119 — poussée globale : β translate la famille (même pas), T change son régime (pas différent)")
fig.tight_layout(rect=[0, 0, 1, 0.92])
out = os.path.join(HERE, "e119_pushforward_height_vs_radial.png")
fig.savefig(out); plt.close(fig)
print("saved:", out)
