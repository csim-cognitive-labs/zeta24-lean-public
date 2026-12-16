# Attaque 2/6 — Enroulement, horizon prisonnier, hiérarchie des raccords

Charles, 16 décembre 2026. Local, aucun push, RH non revendiquée.
Question : enchaîner les raccords donne-t-il une prison globale ou un
plafond sur la somme des autres Tours ?

## Verdict

Non. L'enchaînement donne au mieux une prison **individuelle**
conditionnelle (transitivité de ≤, si aucun pas intérieur ne regonfle et
si tous les raccords avancent en hauteur). Il ne donne ni prison globale
uniforme en x, ni plafond somme/RMS. Quatre fuites indépendantes, chacune
suffisante, chacune avec contre-modèle explicite satisfaisant toutes les
contraintes locales auditées. La hiérarchie à tous les raccords équivaut
à RH (`raccordHierarchy_iff_RH`, audit antérieur) : supposer que la chaîne
tient partout, c'est supposer la conclusion.

Limite d'audit : les sources Lean privées (FirstZeroField,
FirstTowerHorizon, TowerHierarchy, LocalRaccordCaptivity) ne sont pas
dans le workspace ; les énoncés ci-dessous sont ceux rapportés par
`~/workspace/zeta24-tower-wrap-caps/docs/tower_wrap_caps_audit.md`,
non re-compilés ici. Le Lean livré ici est du bookkeeping abstrait neuf,
compilé sans sorry, qui teste l'implication logique entre contraintes.

## Audit des six théorèmes

| Théorème | Ce qu'il donne | Ce qu'il ne donne pas |
|---|---|---|
| `inside_field_of_onLine` | Zéro ON plus haut : amplitude ≤ celle du 1er zéro ON. Prison individuelle, conditionnelle ON. | Rien si OFF ; rien sur la somme ; l'extension à tous les zéros = RH (`first_field_iff_RH`). |
| `prime_axis_nesting_any_depth` | Contacts enroulés à toute profondeur si écart de hauteur assez grand, toutes positions radiales. | Ne lit ni le poids `zeroMult`, ni les amplitudes, ni leur somme. Ordre géométrique, pas budget. |
| `mirror_pair_has_prisoner` | Membre bas (β<1/2) prisonnier toujours. | Le membre haut n'est prisonnier que jusqu'à son horizon ; la paire entière n'est jamais prisonnière. |
| `upper_member_escapes_iff` | Évasion du membre haut β=1/2+δ exactement quand x^δ dépasse le rapport des supports : horizon fini x* = s^{1/δ} pour tout δ>0. | Aucun horizon uniforme en δ : δ→0 donne x*→∞. Prison en fenêtre finie compatible avec OFF proche ligne. |
| `raccordHierarchy_of_height_advance` | Hauteur avance ⇒ énergie d'arrivée ≤ départ au raccord. | ≤, pas < : égalité permise, aucun taux de décroissance, donc rien de sommable. Et rien entre raccords (pas intérieur ≥ 1). |
| `sameHeight_breaks_hierarchy` | À hauteur égale, énergie renversée, captivité fausse. | Or la paire miroir est à hauteur égale : la hiérarchie ne s'applique pas dans la paire, exactement là où vit le danger OFF. |

## Les quatre fuites, contre-modèles testés

Script `wrap_horizon_hierarchy.py`, chiffres `results.json`.

**1. Renouvellement entre raccords.** Hiérarchie au raccord
(arrivée ≤ départ) + pas intérieur r_k ≥ 1
(`chain_interior_steps_ge_one`) : a_{k+1} ≤ r_k·a_k. Avec
r_k = 1 + 1/k → 1, on obtient a_n = n exactement (vérifié n=10…10^5) :
chaque raccord obéit, la chaîne s'échappe linéairement. Seuil net :
produit borné ⟺ Σ log r_k converge ; r_k = 1 + 1/k² donne produit
→ sinh(π)/π ≈ 3,676. Il faudrait donc prouver la sommabilité des pas
intérieurs — hypothèse nouvelle, absente des six théorèmes.
`captivity_renewed_along_chain` disait déjà : loi répétée ≠ décroissance
cumulée.

**2. Égalité permise ⇒ pas de plafond somme.** Prison individuelle
parfaite a_k = a_1 pour tout k satisfait la hiérarchie (≤) : somme des
200 autres = 200× la première, RMS = √200 ≈ 14,14×. Même avec
décroissance stricte sans taux, a_k = k^{−1/4} : Σa_k² = 26,9 à n=200,
199,9 à n=10^4, 1998,5 à n=10^6, diverge. a_k = 1/k sépare les caps :
somme diverge, somme des carrés → π²/6. Le vrai plafond RMS ON vient de
la loi d'amplitude 1/γ_k + comptage des hauteurs (FrequencyCap), pas de
la hiérarchie des raccords. Données réelles ON déjà falsifiantes pour
« somme ≤ première » : max autre/première = 0,452 (prison individuelle
vraie), mais somme amplitudes autres 200/première = 3,208 et RMS
autres/première = 1,903. L'enroulement borne chacune, pas l'ensemble.

**3. Horizon prisonnier non uniforme.** Rapport de supports Tour 2 /
Tour 1 : s = 1,4868. Horizon d'évasion x* = s^{1/δ} : δ=0,25 → 4,89 ;
δ=0,1 → 52,8 ; δ=0,05 → 2785 ; δ=0,01 → 1,7×10^17 ; δ=0,001 →
10^172,2. Pire cas δ→1/2 : s² = 2,210, cohérent avec l'horizon garanti
audité 2,209 (écart 0,06 %, définition de support légèrement différente
probable). Chaque OFF finit par échapper, mais aucun x fini ne teste
tous les δ : une prison observée en fenêtre finie ne falsifie jamais un
OFF assez proche de la ligne. Réciproquement, prison globale uniforme
en x pour le membre haut ⟺ δ=0, c'est RH reformulée.

**4. Même hauteur + multiplicité, invisibles aux contacts.** La paire
miroir partage sa hauteur : un seul raccord à hauteur égale injecte un
facteur x^{Δβ} non borné (Δβ=0,2 : ×3,98 à x=10^3, ×15,8 à 10^6,
×251 à 10^12, ×10^6 à 10^30). Et m copies au même contact laissent
l'enroulement inchangé en multipliant la somme par m : le poids
`zeroMult` n'est pas lu par le canal contacts (arête manquante déjà
consignée dans CLAUDE.md selon l'audit antérieur ; FrequencyCap borne
la multiplicité par comptage log local, pas par enroulement, avec
constantes existentielles non explicites).

## Ce que la chaîne donne quand même (partie positive)

Si (a) comparaison à x fixé sans regonflement intérieur, (b) tous les
raccords avancent strictement en hauteur, (c) zéros ON : transitivité
⇒ chaque Tour ≤ première, prison individuelle globale. C'est exactement
le contenu de `inside_field_of_onLine` + ordre des hauteurs. Mais (b)
partout ⟺ RH, (c) est RH, et même alors la somme reste non capée par
la chaîne seule (fuite 2, données réelles 3,208 / 1,903).

## Falsification / ce qu'il faudrait ajouter

La route « chaîne de raccords ⇒ plafond somme » est falsifiée comme
implication logique par les contre-modèles 1, 2, 4 et comme énoncé
numérique ON par somme/première = 3,208 > 1. Pour la ressusciter il
faudrait au moins une hypothèse nouvelle mesurable, aucune n'étant dans
les six théorèmes : (H1) Σ log(pas intérieurs) bornée le long de la
chaîne ; (H2) taux de décroissance sommable au raccord (remplacer ≤ par
≤ ρ_k avec Σρ_k² bornée) ; (H3) lecture du poids `zeroMult`/sélection
des porteurs par les contacts ; (H4) borne δ ≥ δ_0 > 0 ou horizon
uniforme — de force RH. Test décisif proposé : mesurer les pas
intérieurs réels le long d'une chaîne de raccords et tester H1
directement ; si Σ log r_k diverge sur les données, la route est close
empiriquement, pas seulement logiquement.

## Livrables

- `wrap_horizon_hierarchy.py` + `results.json` : contre-modèles,
  horizons, injections même hauteur, données ON reprises.
- `lean/WrapHorizonHierarchyBookkeeping.lean` : transitivité positive,
  renouvellement non borné, prison individuelle sans cap somme,
  multiplicité, même hauteur sans borne, pas d'horizon uniforme,
  égalité permise. Compilé avec lean (elan), aucun sorry.
