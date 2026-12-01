# Luna — exécution autonome ciblée après audit causal

Lire intégralement le plan global §§1–16 et les trois audits voisins. Toutes ses voies sont conservées. Ce document ordonne les travaux lourds ; les petits tests déjà exécutés sont dans les deux nouveaux TDD. Travailler exclusivement sur main, sans reset, branche ni effacement. Ne pas relancer de campagne numérique de fenêtres.

## Priorité 0 — partir du besoin des premiers, résultat disponible

Réutiliser `RootCause.arithmetic_frequencies_unbounded`. Vérifier ses axiomes, puis tracer la preuve jusqu'à `explicitIndex_infinite`, `finiteSpectralExtension_real` et les poids de Mangoldt. Le besoin global est acquis, pas seulement postulable à partir de l'ordre. Ne pas le redémontrer par une infinitude de zéros citée sans examiner sa cause.

Livrer un diagramme **poids arithmétiques → obstruction analytique à un support fini → support non borné en fréquence → nécessité dans toute représentation admissible**. Les signes, fonds, puissances et hypothèses de sommabilité doivent rester explicites.

## Priorité 1 — isoler le besoin d'une fréquence nouvelle, sans confondre rang et création

1. Définir depuis la fonction arithmétique exacte une observable ou un résidu et la classe précise de représentations que l'on cherche à exclure. Aucun β ON supposé dans la définition.
2. Tester trois classes distinctes : support fini ; support en fréquences bornées avec radial libre ; ajout de points à fréquence déjà présente. La première obstruction existe ; la deuxième doit conserver localité finie et bande radiale ; la troisième est la difficulté réelle pour une propagation à chaque membre.
3. Chercher une identité issue des diviseurs / masses / aires qui distingue la troisième classe. L'absence d'un mode connu n'est pas un certificat. Un coefficient ou complément non calculé ne doit pas contenir implicitement le spectre désiré.
4. Employer `prime_gap_joint_synchronization` comme contrainte de la famille entière, jamais comme affectation d'un écart à un zéro unique.
5. Sortie obligatoire : un énoncé universel non circulaire, sa première obligation Lean, et le scénario abstrait qu'il exclut. Si la propriété équivaut à ON, la classer comme but et revenir à l'observable arithmétique.

## Priorité 2 — voie arithmétique productive en parallèle

Achever / réutiliser G1–G3 et la redistribution exacte, puis privilégier l'aire signée des excursions (§13) avec bord incomplet et puissances. Chercher les identités de diviseurs de Mathlib avant réimplémentation. Distinguer le bilan orienté du canal commun.

Premier sous-but : décomposition complète de l'aire commune en termes multiplicatifs avec résidu explicite. Deuxième : gain uniforme sur ce résidu, sans remplacer l'aire par un nouveau nom. Troisième : transporter seulement le gain réellement prouvé par `remainder_growth_of_blocks`.

Pistes maintenues : (a) aires/diviseurs ; (b) potentiel enrichi en positions et séjours ; (c) bilan quadratique avec tous les croisés ; (d) énergie arithmétique indépendante. Les budgets de §13.7 restent des conjectures, pas des prémisses acquises. Une amélioration vers α<1 est publiable même si α>1/2.

## Priorité 3 — incidences et bornes de fréquence causées par les premiers

Instancier `cell_span_bounds` sur les cellules authentiques et prouver les conversions r,v,T. Cela ne ferme rien seul. Rechercher une observable définie **avant la Tour** qui borne le nombre d'incidences d. Vérifier que le nombre n'a pas été obtenu en insérant la hauteur cherchée.

Comparer les bornes inférieure et supérieure qui en résulteraient ; prouver existence/cohérence de la chaîne, pas seulement la non-vacuité de chaque intervalle. Un budget d'incidences conservé par compositions serait un progrès ; une capacité supposée de cellule ne l'est pas. Les fréquences non bornées peuvent laisser des passages à hauteur égale : traiter les fibres.

## Priorité 4 — phase, miroir et lieu invariant

Ne pas reprendre l'unicité canonique : elle est prouvée. L'équivariance depuis ON est exactement la conclusion locale selon le nouveau TDD. Il faut la déduire d'un résultat des priorités 1–3, ou d'une nouvelle observable indépendante de phase absolue.

Pour toute proposition de donnée de raccord, remplir : définition depuis les premiers ; action du miroir ; conservation des données source ; admissibilité de la sortie réfléchie ; unicité utilisée ; traitement des fibres et multiplicité. Si la donnée dépend du zéro via η ou via ses contacts, rechercher son équation arithmétique indépendante avant d'invoquer la symétrie.

Tester la forme homogène |J_L|≤A|J_E| sans résidu, et garder seulement la conservation du lieu nul comme cible minimale. Tout ajout de R impose sa propre preuve d'annulation. Les analogies de stabilité ne remplacent ni la loi ni son exhaustivité.

## Boucle de travail et critères d'arrêt

Pour chaque piste : formulation → source indépendante → tentative Lean effective → modèle insuffisant → raffinement → conséquence sur la cible. Conserver les tentatives échouées. Après une reformulation équivalente sans nouvelle contrainte, passer à une route arithmétique ; ne pas produire dix noms pour le même but. Un contre-modèle abstrait n'est pas un zéro de zêta.

Avant toute induction finale : ancre, tous successeurs, couverture, même hauteur, multiplicités, passage aux zéros conjugués et bords 2,3. Ne pas confondre infinité d'une chaîne ON et exhaustivité.

## Audit terminal et livraison

Le build de cette itération échoue toujours à `DemonstrationChain.lean:854:39`. Le but False contient le gel de la cascade, l'historique ON et la reconstruction ; aucune loi indépendante ne transforme encore ce gel en contradiction arithmétique. `riemannHypothesis_terminal` et l'équivalence terminale de domination portent `sorryAx` dans la sortie. Ne pas les utiliser comme preuves.

Compiler les TDD individuellement, contrôler chaque axiome, puis le build global. Publier sur main les vrais résultats, les logs, les hypothèses restantes et le gain réel. Ne pas cacher l'échec historique. Pour un audit exhaustif, étendre le registre déclaration par déclaration : celui livré ici est une première tranche ciblée, pas un comptage certifié de tous les théorèmes.

## Avant / après cette itération

- Avant : schéma miroir abstrait non testé ; après : lemme prouvé, détermination réutilisée, équivariance restante identifiée comme équivalente à ON locale.
- Avant : demande de cause de fréquence ; après : besoin arithmétique global de fréquences non bornées formalisé à partir des acquis.
- Avant : budget de place vague ; après : inégalité exacte de cellule, nombre d'incidences indépendant encore manquant.
- Prémisses terminales éliminées : zéro. Meilleur majorant indépendant du reste : inchangé, exposant un. Aucune conservation ON nouvelle prouvée.

## Cadrage d'exécution Astra après le complément f106522c

Exécuter [ASTRA_LUNA_CAUSAL_WORKPACKETS_20261023.md](ASTRA_LUNA_CAUSAL_WORKPACKETS_20261023.md), qui fournit les calculs et obligations pour chaque route : poids et résidus, quotient de représentations, transformée exacte du reste intégré, identités de diviseurs, corrélations, contre-modèles des incidences et de la phase, puis conservation ON. Ce complément préserve toutes les priorités antérieures et précise l'ordre des tentatives. La première livraison attendue est une correction du registre et une tentative de preuve effective sur les poids ou les masses, accompagnée de ses axiomes ; pas un nouveau plan général.
