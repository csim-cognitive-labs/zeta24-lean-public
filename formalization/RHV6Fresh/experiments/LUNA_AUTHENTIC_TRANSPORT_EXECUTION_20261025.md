# LUNA — exécution : porteur arithmétique, transport authentique et conservation ON

Travaille dans `/opt/NeuroSymbolicModel`, exclusivement sur main. Vérifie HEAD et l'état local ; avance rapide seulement si elle préserve tout travail. Aucun reset, branche, force-push ni suppression. La base du cadrage est `6a8cfef9` ; utiliser le main courant contenant ce prompt. Ce document ne lance aucun agent.

## Lectures et cap

Lis intégralement :

1. `formalization/RHV6Fresh/experiments/ASTRA_AUTHENTIC_TRANSPORT_CAUSAL_PLAN_20261025.md`
2. `formalization/RHV6Fresh/experiments/ASTRA_AUTHENTIC_TRANSPORT_FIGURES_20261025.md`
3. `formalization/RHV6Fresh/experiments/ASTRA_D1012_BUILD_CAUSAL_CHALLENGE_20261025.md`
4. Les documents directeurs et preuves antérieures référencés par `LUNA_ADVANCED_CAUSAL_EXECUTION_20261024.md`.

Préserve R1–R4, A–Z et les acquis. Priorité nouvelle : **quelle donnée arithmétique détermine le transport et quelle loi empêche la création d'un défaut radial depuis ON ?** La grammaire est universelle, pas locale. Ne pas supposer que ses invariants déjà prouvés contrôlent toutes les coordonnées spectrales.

Ne suppose ni l'admissibilité d'une insertion OFF, ni son impossibilité. Distingue l'unicité du spectre à signal fixé, la production de ses paramètres et la preuve qu'il est ON. Les masses restent une route complémentaire ; n'y ramène pas automatiquement toute tentative.

## Travail autonome, dans cet ordre

1. **P0 : retracer les dépendances réelles.** Auditer passage, occurrence, rang, producteur et reconstruction. Identifier chaque paramètre provenant d'un zéro. Livrer une relation candidate R(Q,e,l), ou l'obstruction exacte à sa définition depuis les premiers. Ne pas inventer une règle locale si la seule donnée disponible est globale.
2. **P1/P4/P6 : tenter les trois raccords.** Miroir et détermination ; phase absolue ; reconstruction à signal fixé. Réutiliser `TDD_RootCauseMirrorTransport.lean`. Son équivalence `mirrored_successor_iff_on` interdit de présenter l'admissibilité réfléchie comme hypothèse indépendante. Tester les variantes du plan, produire les équations et les résidus.
3. **P2/P3/P5/P7 : chercher une loi non créatrice.** Homogénéité de J, deux échelles, composition des générateurs enrichis, certificats de consécutivité. Chaque tentative doit établir la provenance de ses coefficients. Une source additive petite ne conserve pas zéro. Un bilan de cycle ne conserve pas chaque étape.
4. **Tâches de base en parallèle.** Réutiliser G4/Z1 ; terminer le raccord aux véritables transitionSum si encore manquant. Formaliser T1/T2 et les raccords analytiques préparés s'ils ne sont pas déjà achevés. Conserver la distinction entre convergence localement uniforme et convergence normale.
5. **P8/P10 : extraction et couverture.** Ne pas extrapoler Z1 fini au spectre infini. Traiter fibres, multiplicités, ordre, miroir et couverture exhaustive. Ne pas ajouter la simplicité des zéros.
6. **P9/P11 et routes complémentaires.** Tester le couplage commun depuis les certificats signés et les moments. Explorer l'énergie arithmétique conservée seulement comme conjecture : construire sa positivité et son action indépendamment avant de parler d'isométrie spectrale.

## Méthode pour chaque variante

Énoncé mathématique et quantificateurs → preuve ou contre-modèle → audit de circularité → sélection des théorèmes existants → TDD minimal utile → instanciation authentique → axiomes → effet réel sur le but terminal.

Ne livre pas seulement des implications conditionnelles. Essaie de décharger chaque nouvelle hypothèse depuis les données premières. Si cela échoue, nomme la première information manquante et poursuis une autre variante. Une prémisse unique n'est pas automatiquement faible. Ne crée aucun sorry/admit/axiome et n'importe pas une conclusion contaminée par sorryAx.

Expériences uniquement symboliques selon le plan. Pas de nouvelles fenêtres, échantillonnages de premiers/zéros ou ajustements. Réutilise les expériences historiques pour leur provenance et leurs conventions ; respecte l'invalidation partielle des résidus E373. Les graphes de fonctions exactes sont illustratifs, jamais des causes arithmétiques.

## Livrer des résultats, pas un nouveau plan

Dans `experiments/authentic_transport_causality/`, produire RESULTS, CAUSAL_MATRIX, ATTEMPTS, SOURCE_DEPENDENCIES, les huit planches avec sources, les preuves utiles et leurs journaux, puis LUNA_HANDOFF selon le plan.

Pour chaque résultat, indiquer cause, loi, quantité contrôlée, liberté éliminée, liberté restante, conséquence analytique/spectrale, statut Lean et contribution ON. Ne qualifier l'inventaire d'exhaustif que lorsque toutes les déclarations pertinentes sont recensées.

Compiler les modules modifiés individuellement, imprimer leurs axiomes, puis exécuter `lake build RHV6Fresh`. Archiver commandes, HEAD, codes de sortie et erreurs. Le dernier build vérifié échoue à `DemonstrationChain.lean:856:39` ; repérer le nom du théorème plutôt que présumer le numéro inchangé. L'absence du mot sorry dans le source n'exclut pas sorryAx dans un but non fermé.

Committer et pousser les résultats vérifiés sur main sans écraser les travaux existants. Ne modifier la chaîne terminale qu'après obtention d'une contrainte indépendante. Dans le bilan final, distinguer preuve nouvelle, outil conditionnel, raccord, obstruction et absence de gain.

Astra auditera la livraison suivante. Critère central : une loi authentique interdisant de créer J depuis zéro, ou une réduction vérifiée de la donnée arithmétique nécessaire à cette loi. Si cette loi n'est pas obtenue, livrer les preuves indépendantes et les buts exacts restants ; ne déclarer ni RH ni l'impossibilité définitive de la voie grammaticale.
