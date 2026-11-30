# LUNA — exécuter les preuves causales préparées par Astra

Travaille dans `/opt/NeuroSymbolicModel`, exclusivement sur main. Préserve l'état local, récupère main par avance rapide compatible avec cet état. Aucun reset, branche, effacement ou force-push. Ce fichier est un prompt d'exécution ; sa publication ne lance aucun processus.

## Mandat et lectures

Exécute les démonstrations et leurs instanciations. Ne rédige pas un autre programme général. Lis les sept documents de cette livraison :

1. `GRAMMAR_STABILITY_ADVANCED_CAUSAL_AUDIT_20261024.md`
2. `GRAMMAR_DIRICHLET_ANALYTIC_STABILITY.md`
3. `GRAMMAR_DWELL_CAUSALITY_THEOREMS.md`
4. `GRAMMAR_EXCURSION_MASS_COMPENSATION.md`
5. `GRAMMAR_COMMON_CHANNEL_COUPLING.md`
6. `GRAMMAR_RADIAL_ON_CONSERVATION.md`
7. `ON_REGIME_INFINITE_CAUSALITY_RESULTS.md`

Ils complètent intégralement le plan global et les prompts historiques cités par l'utilisateur, notamment `LUNA_FOUR_TRANSITION_GLOBAL_STABILITY_EXECUTION_20261024.md`, `ASTRA_GLOBAL_STABILITY_WORKPACKETS_20261024.md`, le protocole causal et la matrice maîtresse. Termine leur lecture et l'inventaire des déclarations pertinentes avant toute prétention d'audit exhaustif. Réutilise les expériences historiques uniquement pour les conventions, sources et erreurs identifiées. Aucune nouvelle campagne de fenêtres ou ajustement numérique.

## Priorité 1 — Fermer le raccord réel G4

Réutilise `weighted_orientation_variation_bound`. Formalise la variation exacte d'une suite non négative unimodale ; ne la laisse pas comme hypothèse de l'instanciation finale. Prouve l'unimodalité des poids authentiques, puis identifie la somme ordonnée avec la différence des `transitionSum`. Vérifie le cas vide et le successeur hors support. Résultat attendu : borne X log X du vrai canal croisé. Gain de constante seulement ; ne pas l'appeler gain sur θ*.

## Priorité 2 — Formaliser T1 puis T2 sans renforcer illégitimement leurs conclusions

T1 : utilise la version complexe finie existante, puis le majorant de queue explicite du document analytique. Prouve pₙ→∞, la convergence localement uniforme et l'holomorphie. L'original n'est pas une série supposée normalement convergente. Instancie les coefficients depuis les vrais états premiers ; un lemme abstrait non instancié ne termine pas cette tâche.

T2 : traite la double série, sa domination normale et l'holomorphie. Inclus les puissances de 2 et 3. Raccorde l'identité à la convention exacte du logarithme dérivé et à C_D. Distingue continuation méromorphe acquise par ζ et continuation holomorphe arithmétique encore recherchée.

Avant de créer un module, recherche les lemmes de Mathlib et du projet : convergence uniforme, séries holomorphes, sommation par parties, séries de Dirichlet. Publie les signatures et axiomes réellement utilisés.

## Priorité 3 — Nouvelle recherche commune, à commencer même si l'API analytique ralentit

Formalise Y1 avec plus petit facteur premier, puis les versions sur excursions et avec poids log n, n log n et log n(X−n). Prouve la bijection plutôt qu'un simple recouvrement. Ne pas injecter une contrainte spectrale dans ces définitions.

Vérifie Y2 sur papier avant Lean, notamment le −1 dans R_d, la condition m≥d, le signe de la dérivée, les domaines de convergence et les deux termes de la partie principale. Formalise la domination de la queue d>Y dans Re z>1 ; elle identifie exactement la perte du contrôle absolu.

Exécute ensuite les trois essais Y4 : excursions avec moments ; comparaison des produits de petits facteurs ; raccord à Möbius intégré avec son facteur k. Pour chaque essai, conserve le résidu exact et tente effectivement une estimation. Une nouvelle identité sans budget ne suffit pas : poursuivre vers le premier terme non contrôlé.

## Priorité 4 — Excursions, énergie et potentiel : mesurer les deux budgets

Formalise X1 sous une convention unique, idéalement partition de [0,X), avec bloc initial et terminal. Un retour grammatical n'annule ni δ ni μ. Un potentiel construit comme primitive du défaut n'a aucun budget indépendant.

Construis les candidats depuis les certificats minimaux et les moments ; prouve séparément la borne du potentiel et celle du résidu. Dans la voie quadratique R3, conserve les termes croisés et le centrage. Les contre-modèles abstraits ne réfutent que les prémisses qu'ils satisfont ; nomme la propriété authentique qui doit les exclure.

## Priorité 5 — Transport vers les zéros seulement après une estimation indépendante

Réutilise `primeMass_split`, `primePart_four_transitions`, `powerPart_le`, `remainder_growth_of_blocks`, `RemainderExponent` et `compensation_closure_verdict`. Les imports terminalement contaminés ne sont pas des preuves.

Si une borne nouvelle apparaît, donne son exposant et la région effectivement exclue. Si la voie L² est utilisée, termine le transport Mellin sans supposer une borne ponctuelle. Ne redémontre pas la caractérisation ON ou la non-compensation déjà acquise.

La voie radiale finie Z1 n'est prioritaire que si un raccord manque dans l'existant : sa borne uniforme n'est pas une propriété déjà démontrée de la somme infinie. L'exclusion globale à droite suivie du miroir fournit ON ; la voie locale exige, en plus, ancre et couverture exhaustive des fibres et multiplicités.

## Contrat obligatoire pour CHAQUE progrès

Remplis une fiche : source arithmétique ; quantificateurs ; hypothèses indépendantes ; loi d'évolution ; preuve ; quantité contrôlée ; liberté éliminée ; liberté restante ; conséquence analytique ; conséquence spectrale ; effet ON ; statut Lean et axiomes ; contre-modèle des prémisses insuffisantes ; prochaine inégalité exacte.

Ne compte pas une caractérisation ou un outil conditionnel comme cause spectrale indépendante. Ne recompte pas la même chaîne sous tous ses lemmes. Étends la matrice déclaration par déclaration et corrige explicitement les classements trop forts, sans supprimer l'historique.

Conserve R1–R4 et A–Z. Pour chaque branche non active, indique le lemme qui permettrait sa reprise. Prioriser les branches qui réduisent une obligation ; ne pas multiplier les noms d'une même prémisse RH.

## Validation et livraison autonome

Après chaque groupe significatif de preuves : compile les modules ciblés, imprime les axiomes et contrôle l'absence de sorry/admit/nouvel axiome ; lance `lake build RHV6Fresh`. Garde l'erreur terminale et les codes de sortie réels. Ne pas effacer `DemonstrationChain.lean:854:39` sans une preuve indépendante.

Publie les preuves, journaux, registre avant/après et bilan des exposants. Committe et pousse sur main sans force. Si aucun gain commun n'est obtenu, livre les preuves indépendantes terminées et la première inégalité encore manquante, pas une équivalence rebaptisée. Ne prétends pas avoir résolu toutes les causalités ni lancé un agent sans preuve d'exécution.

## Complément de priorité — audit du 25 octobre 2026

Lire `ASTRA_D1012_BUILD_CAUSAL_CHALLENGE_20261025.md` avant exécution : G4 unimodal et Z1 sont maintenant implémentés dans main ; réutiliser ces preuves et terminer leurs raccords. Le complément vérifie le nouveau build, corrige le support des puissances dans E373, précise les limites des conclusions et maintient toutes les routes précédentes.

## Complément — transport authentique et absence de source radiale

Le plan additif `ASTRA_AUTHENTIC_TRANSPORT_CAUSAL_PLAN_20261025.md` et le prompt `LUNA_AUTHENTIC_TRANSPORT_EXECUTION_20261025.md` donnent désormais priorité à la provenance du transport, à l'admissibilité, au miroir et à la couverture. Les routes sur les masses, T1/T2, R1–R4 et A–Z restent conservées. Le cahier `ASTRA_AUTHENTIC_TRANSPORT_FIGURES_20261025.md` précise les huit planches et les expériences symboliques autorisées. Aucun processus Luna n'est lancé par ces documents.
