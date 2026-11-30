# Priorité centrale — compositions des quatre transitions vers la stabilité globale

Ajout du 24 octobre 2026 à partir de `07f1b105`. Conserve intégralement les plans, preuves et expériences précédents. Ce cadrage précise la priorité scientifique ; ses calculs nouveaux sont des déductions sur papier à formaliser, pas des résultats Lean déjà compilés.

## 1. Décision et critère de réussite

**L'objet central est la succession authentique des quatre transitions, avec ses positions, ses poids et ses compositions.** Il n'existe pas de cinquième couple d'états modulo 6 pour des premiers supérieurs à 3. Les routes des diviseurs, des excursions, des potentiels et de l'énergie sont des moyens de comprendre quantitativement cette succession, et non des programmes concurrents qui l'abandonnent.

La fermeture de l'alphabet et la stabilité orientée sont acquises dans leurs cadres. La conservation du régime ON reste le but : elle ne sera pas assimilée à la fermeture de l'alphabet. « Rien ne peut entrer ou sortir du régime » est une conclusion à démontrer pour le transport spectral admissible, pas une hypothèse supplémentaire.

Ne pas affirmer que toutes les autres méthodes sont nécessairement locales : les identités multiplicatives et les transformées intégrales sont également universelles. Elles doivent ici être mobilisées au service de la grammaire authentique. Aucun échantillon ni nouvelle campagne numérique. Toute longueur finie est une variable universelle ; les limites requièrent leurs propres preuves.

Chaîne recherchée : quatre transitions authentiques → compositions et retours → contraintes de masses → borne globale centrée → restriction spectrale, puis conservation ON lorsque la borne ou une rigidité indépendante la permet.

## 2. Premier travail : composition exhaustive, sans indépendance fictive

**Complément vérifié :** lire [E359_SEVEN_VS_EIGHT_COMPOSITION_AUDIT_20261024.md](E359_SEVEN_VS_EIGHT_COMPOSITION_AUDIT_20261024.md). Les sept compositions d'E359 sont des couples de classes d'écarts, images des huit chemins d'états ; les deux chemins constants fusionnent. Aucune huitième interdiction n'est révélée par ce chiffre. La nouvelle tâche est le relèvement universel des mots de classes avec leur état d'ancrage, puis son raccord aux masses. Les sept couples autorisés ne suffisent pas à caractériser tous les mots longs : conserver la mémoire d'état à travers les maintiens.

Coder les états par + et −. Dans l'ordre (++,+−,−+,−−), la matrice d'adjacence des **transitions** est

```
       ++  +-  -+  --
++      1   1   0   0
+-      0   0   1   1
-+      1   1   0   0
--      0   0   1   1
```

Une arête (a,b) peut précéder (c,d) exactement quand b=c. Parmi les seize couples formels, huit sont composables. Pour ℓ transitions, il existe 2^(ℓ+1) mots abstraits composables, contre 4^ℓ suites arbitraires d'arêtes. Démontrer la bijection avec les mots de ℓ+1 états, plutôt qu'énumérer des longueurs jusqu'à un seuil.

Cela ne prouve pas que tous ces mots sont réalisés par les premiers : ajouter séparément les restrictions arithmétiques et les résultats de réalisation effectivement disponibles. Les maintiens exigent g=6k>0, donc k≥1 ; dans les changements k≥0 suffit à la positivité.

Pour les unités matricielles T_ab=e_b e_aᵀ : T_cd T_ab=δ_cb T_ad. Sur un chemin admissible, le produit donne le transport des extrémités. **Il oublie les durées et les masses intérieures** : conserver en parallèle les observables additives de chemin. Ce produit n'est pas une loi d'évolution physique ou spectrale déjà démontrée.

Construire ensuite les lois de concaténation pour tous les mots, les boucles et les retours avec maintiens. Un retour comporte un nombre pair de changements. Une partition canonique en excursions doit fixer l'ancre et les conventions d'extrémité ; les excursions imbriquées ne doivent pas être comptées deux fois dans la masse.

## 3. Nouvelle réduction prioritaire : bilan pondéré aux sommets

Pour un chemin s_m,…,s_N et des poids w_m,…,w_(N−1), poser

M_ab = Σ_{n=m}^{N−1} w_n 1_{s_n=a,s_(n+1)=b}.

Pour chaque état b, définir le flux sortant moins entrant

B_b = Σ_c M_bc − Σ_c M_cb.

La sommation par parties donne exactement, pour m<N,

B_b = w_m 1_{s_m=b} − w_(N−1) 1_{s_N=b}
      + Σ_{n=m+1}^{N−1}(w_n−w_(n−1))1_{s_n=b}.

Pour b=+, B_+=M_+−−M_−+. Avec w constant, le bilan se réduit aux extrémités. Avec les vrais poids, il contient la redistribution intérieure des poids. Réutiliser `GrammarChannelAudit.weighted_coboundary` avec la fonction indicatrice ; ne pas redémontrer G1.

**Cible de recherche précise :** exploiter le membre intérieur avec les vrais écarts et les identités multiplicatives pour contraindre aussi la somme des quatre masses. Ne pas supprimer ce membre sous prétexte que l'alphabet est fermé.

Pour w_X(p)=log(p)(X−p), si 3<p<p+g≤X,

w_X(p+g)−w_X(p)
 = (X−p−g)log(1+g/p) − g log p.

Substituer g=6k+3a²+a dans cette identité. Elle relie exactement le bilan aux magnitudes des écarts, aux positions et aux orientations. Au franchissement de X, utiliser le poids à partie positive, avec son terme de bord propre. Le successeur du dernier premier pondéré peut dépasser X : son état reste nécessaire pour classer la transition.

Comparer trois traitements du terme intérieur : variation totale G1, regroupement par séjours, regroupement par excursions complètes. Pour chacun, publier la borne obtenue et son exposant. La présence de k et de log(1+g/p) identifie des contraintes authentiques à rechercher, pas des paramètres arbitraires à ajuster.

## 4. Oscillation exacte : conserver l'hypothèse, préciser son contenu

Définir K_m(n)=Σ_{j=m}^{n−1} a_j², nombre de changements. Alors, par récurrence,

s_n=s_m (−1)^K_m(n)=s_m cos(π K_m(n)).

Cette représentation trigonométrique est exacte aux événements. Elle décrit une phase de changement qui s'arrête pendant les maintiens. Elle n'affirme aucune fréquence constante dans n, p_n ou log p_n ; prolonger cette phase entre les événements est un choix tant qu'une loi indépendante n'est pas démontrée.

Trois travaux distincts :

1. Relier le nombre de changements aux longueurs de séjour, aux longueurs arithmétiques et logarithmiques, pour tous les indices.
2. Rechercher une contrainte indépendante sur la progression de K dans ces coordonnées. Ne pas appeler « fréquence spectrale de zêta » le compteur K.
3. Étudier si les poids et les durées imposent une loi de phase et une compensation quantitative. Une formule cosinus obtenue en définissant sa phase depuis les signes ne constitue pas encore cette loi.

L'alternance des orientations non nulles est automatique ; leur infinité demande en plus que les deux classes de premiers apparaissent indéfiniment. Réutiliser le théorème arithmétique approprié avec ses dépendances, sans déduire cette infinité du seul alphabet.

## 5. Ne perdre aucune coordonnée des quatre masses

Définir C=ΣM_ab, S=Σa M_ab, T=Σb M_ab, P=Σab M_ab, où a,b valent ±1. Alors

M_ab=(C+aS+bT+abP)/4,
M_orienté=(S−T)/2,
M_croisé=(C−P)/2,
M_maintien=(C+P)/2.

Ce changement de coordonnées conserve toute l'information. Le bilan pondéré contraint S−T. Rechercher les relations authentiques supplémentaires sur C, P et S+T depuis les compositions ; ne pas traiter les quatre masses comme quatre variables indépendantes dans la preuve principale.

Utiliser `primePart_four_transitions`, `primeMass_split`, `primeMass_goal_split`, `powerPart_le` et `boundaryPart_le`. Le `goalError` historique exclut les puissances et les petits premiers : il n'est pas E complet. Garder les conventions de `transitionOf` et `transitionSum`.

Pour un séjour I, conserver simultanément B_I=Σ log p, P_I=Σ p log p et W_I(X)=XB_I−P_I lorsque tous ses premiers sont ≤X. Apparier des excursions ne supprime ni W_I+W_J, ni leurs défauts centrés. Décomposer séparément le séjour terminal incomplet.

## 6. Programme de bornes, par priorité

**Raffinement complémentaire :** lire [CONSECUTIVITY_WEIGHT_VARIATION_REFINEMENT_20261024.md](CONSECUTIVITY_WEIGHT_VARIATION_REFINEMENT_20261024.md). Il concilie le quotient de cellules avec le quotient euclidien des écarts, précise la couverture des composites par leurs plus petits facteurs et démontre sur papier une amélioration G4 : pour des poids non négatifs unimodaux, le déséquilibre orienté est borné par un seul maximum du poids. L'ordre O(X log X) reste inchangé ; aucune borne du canal commun n'en est déduite sans preuve. La route des certificats et de l'inclusion-exclusion complète P2 sans remplacer les campagnes précédentes.

### P1 — Bilan pondéré + masses et moments d'excursions

Dériver le bilan de §3, l'instancier et sommer les excursions sans perdre de bord. Comparer les différences de masses et de moments de séjours voisins. Chercher une majoration de la combinaison centrée, avec une constante indépendante du nombre d'événements. Première sortie utile : une inégalité qui exploite effectivement l'ordre authentique et améliore la majoration par valeurs absolues.

### P2 — Injecter la contrainte multiplicative dans le même bilan

Conserver intégralement R2 du cadrage précédent : Σ_{d|n}Λ(d)=log n, inversion factorielle de Möbius, A(X)=Σ_{k≤X}μ(k)kB(X/k). Recomposer avec les masses et moments de P1, puissances comprises. L'identité intégrée comporte le facteur k ; le résidu majoré naïvement est O(X²), pas une borne critique. Chercher une annulation démontrable entre les contributions avant de prendre les valeurs absolues.

Le registre doit préciser quelle contrainte de divisibilité ou de consécutivité exclut chaque modèle abstrait testé. Toutes les identités de diviseurs fixent déjà Λ : ne pas prétendre les conserver avec des poids librement modifiés.

### P3 — Énergie collective des secteurs et excursions

Écrire E=C+H−X²/2, où H est exactement la correction de bord et de puissances. Développer

E²=Σ_τ M_τ²+2Σ_{τ<σ}M_τM_σ+2(C)(H−X²/2)+(H−X²/2)².

Les M_τ sont non négatives ; les produits M_τM_σ aussi. Ne pas leur attribuer une anticorrélation négative sans introduire explicitement un centrage et en prouver les propriétés. Rechercher l'annulation dans la combinaison centrée complète, avec les noyaux K_X,H_X du cadrage précédent.

La cible ∫_X^{2X}|E(t)|²dt=O_ε(X^(4+2ε)) reste ouverte. Le transport Mellin direct de R3 est conservé ; une estimation universelle sur ces intervalles symboliques n'est pas une campagne de fenêtres empiriques.

### P4 — Potentiels enrichis, phase et composition

Construire les candidats depuis P1–P3 : masse et moment de séjour, aire d'excursion, résidu multiplicatif, énergie centrée. Essayer les formes linéaires, quadratiques, logarithmiques et multiplicatives ; combiner les mécanismes seulement en gardant chaque terme exact.

Pour ΔE_n=V(q_n)−V(q_(n+1))+R_n, exiger deux preuves séparées : contrôle des valeurs de V et contrôle global de ΣR_n. Définir V comme la primitive du défaut ne résout rien. Si q contient la position strictement croissante, l'absence de cycles n'implique pas que V est borné. Si l'on projette sur un graphe fini, prouver que les récompenses et contraintes utilisées descendent réellement à ce graphe.

Conserver l'essai de phase : rechercher une observable arithmétique qui couple le compteur de changements, les durées et les masses au transport réel, avant toute utilisation des contacts calculés depuis un zéro.

## 7. Toutes les branches restent actives, avec critères de relance

| Branches demandées | Premier objet exact | Critère de relance après échec |
|---|---|---|
| A alternance, B cycles, C appariement | bilan pondéré, somme d'excursions | garder le résidu de masse non annulé et rechercher sa contrainte authentique |
| D séjours, E redistribution | B_I,P_I, différences exactes de poids | ajouter moments et contraintes de consécutivité |
| F familles, G méta-patterns | compositions canoniques vérifiées | établir le raccord historique/actif avant usage |
| H primalité, I diviseurs/Möbius | contraintes multiplicatives complètes | identifier la somme signée perdue par la majoration absolue |
| J aires, K énergie | intégrales exactes et termes croisés | traiter centrage, puissances et bords ensemble |
| L trigonométrie, M phase | cos(πK), horloges distinctes | rechercher une loi sur K et les poids, sans phase choisie pour conclure |
| N potentiel, O invariant, P combinaison | observable enrichie et résidu explicite | contrôler séparément potentiel et résidu, mesurer le gain |

Un contre-modèle abstrait réfute seulement la suffisance des hypothèses qu'il satisfait. Il ne réfute pas une stabilité des vrais premiers. Inversement, ne pas ignorer le degré de liberté qu'il révèle : indiquer la propriété authentique ajoutée pour le traiter. Ne qualifier aucune exploration d'exhaustive avant inventaire des compositions et des déclarations pertinentes.

## 8. Réemploi précis et transport final

Réutiliser la table des théorèmes de `ASTRA_GLOBAL_STABILITY_WORKPACKETS_20261024.md`, les deux TDD de potentiel/canaux, les décompositions de transitions/blocs et les identités de cellule. Vérifier les axiomes de chaque composition réellement utilisée.

Expériences à relire, sans réexécution : E355 pour les indices, E358 pour la distinction canonique/expérimentale, E359 pour les graphes et compositions candidats, E363 pour les règles et statuts ; `grammar_channel_validation.md` pour le diagnostic effectifs/masses. Elles fournissent conventions et pistes, pas des preuves universelles. Consulter les autres expériences seulement pour les objets utiles avec cette même distinction. Le module historique `SemanticGrammarHierarchy.lean` n'est pas automatiquement un import actif : établir l'accord des définitions.

Pour une borne ponctuelle indépendante, composer `remainder_growth_of_blocks` et `RemainderExponent` ; pour L², établir convergence, holomorphie et exclusion de pôles dans le raccord Mellin. `compensation_closure_verdict` sert à la fin : il n'établit pas la borne opposée à celle imposée par OFF.

La conservation J_E=0 ⇒ J_L=0 doit être prouvée indépendamment ou déduite d'une restriction spectrale déjà établie. Une récurrence exige aussi ancre, couverture exhaustive, fibres et multiplicités. Aucun schéma miroir ne décharge automatiquement l'admissibilité réfléchie.

## 9. Livraison et statut

Créer `FOUR_TRANSITION_GLOBAL_STABILITY_RESULTS.md` et un registre des essais : identifiant A–P, énoncé, sources exactes, hypothèses, preuve/contre-modèle, résidu, prochaine contrainte authentique, statut Lean, exposant et restriction spectrale. Séparer stabilité arithmétique démontrée et root cause spectrale complète.

Compiler les nouveaux modules individuellement et vérifier leurs axiomes, puis lancer le build global si Lean est modifié. Documenter séparément les erreurs historiques. Aucun `sorry`, `admit`, nouvel axiome ou prémisse RH déguisée.

Cet ajout documentaire ne revendique aucune nouvelle borne ni conservation ON compilée. Le dernier build effectivement exécuté à `07f1b105` échouait à `DemonstrationChain.lean:854:39` ; voir le journal du cadrage précédent. Ce n'est pas un nouveau test de HEAD. Aucun processus Luna n'est lancé par la publication de ce fichier.
