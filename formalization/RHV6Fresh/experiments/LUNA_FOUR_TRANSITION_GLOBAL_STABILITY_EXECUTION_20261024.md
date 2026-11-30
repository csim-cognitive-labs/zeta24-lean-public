# LUNA — Exécution prioritaire : quatre transitions authentiques → stabilité globale

Travaille dans `/opt/NeuroSymbolicModel`, exclusivement sur `main`. Inspecte l'état local puis récupère `main` par avance rapide compatible avec cet état. Aucune branche, aucun reset, aucune suppression ni force-push.

Lis intégralement, depuis `formalization/RHV6Fresh/experiments/` :

1. `FOUR_TRANSITION_GLOBAL_STABILITY_PRIORITY_20261024.md` — directive scientifique prioritaire et calculs à vérifier.
2. `ASTRA_GLOBAL_STABILITY_WORKPACKETS_20261024.md` et `LUNA_GLOBAL_STABILITY_EXECUTION_20261024.md` — routes R1–R4 intégralement conservées.
3. Le plan global `LUNA_GLOBAL_GRAMMAR_COMPENSATION_PLAN_20261023.md`, y compris son ajout sur les quatre transitions ; les protocoles causaux, la matrice et les audits qu'il référence.

## Mission centrale

Découvre et démontre comment l'enchaînement des quatre transitions des premiers authentiques contraint les masses communes et le défaut centré complet, puis transporte toute borne indépendante vers les zéros et la conservation ON.

L'alphabet est fermé ; la stabilité orientée est démontrée. Ne les redémontre pas inutilement. Explore leurs conséquences de composition, de poids et de phase. La stabilité globale recherchée n'est pas admise comme prémisse. Aucun échantillon, nouvelle fenêtre expérimentale, ajustement numérique ou extrapolation. Les sommes finies universelles et les intégrales symboliques restent autorisées.

## Exécution, dans cet ordre

**Vérification documentaire préalable effectuée par Astra :** lire `E359_SEVEN_VS_EIGHT_COMPOSITION_AUDIT_20261024.md`. Ne cherche pas une huitième composition manquante dans E359 : ses sept classes composées sont l'image exacte des huit chemins d'états. Formalise plutôt le relèvement : les lettres non nulles alternent, le relèvement est unique sauf pour le mot tout nul, et une ancre lève cette dernière ambiguïté. Raccorder à la signature historique des familles sans perdre positions et poids. Les bornes de boucles de `meta_graph` omettent un couple et un triplet terminaux par liste : ne pas utiliser les effectifs comme exhaustifs, ni relancer une campagne numérique pour la présente mission théorique.

**1. Composition universelle.** Réutilise les définitions canoniques. Formalise la relation de composition des arêtes, les huit couples composables parmi seize, puis la caractérisation pour toute longueur. Conserve les maintiens, les magnitudes des écarts et les contraintes authentiques. Ne prétends pas que tous les mots abstraits sont réalisés par les premiers. Retrouve les familles et méta-patterns historiques et prouve leur raccord aux définitions actives.

**2. Premier raccord quantitatif à implémenter.** À partir de `weighted_coboundary`, démontre le bilan pondéré des flux entrants/sortants du §3 du cadrage. Instancie aux poids de `transitionSum`. Démontre la différence exacte des poids consécutifs en fonction de g et p, puis utilise g=6k+3a²+a. Traite le dernier successeur hors support, les puissances premières, 2 et 3. Vérifie chaque attribution de théorème avant usage.

**3. Séjours et excursions.** Décompose sans double comptage, avec les bords et le dernier bloc incomplet. Transporte masses ET moments. Compare trois bornes : variation totale, appariement de séjours, excursions complètes. Écris la première combinaison centrée que ces bornes ne contrôlent pas, puis recherche une contrainte authentique supplémentaire. Ne conclus pas que le retour d'état annule la masse.

**4. Oscillation et phase.** Étudie la représentation exacte s_n=s_m cos(πK_m(n)), où K compte les changements. Distingue cette phase, l'indice des premiers, la position entière, log p et les fréquences de zêta. Recherche une loi indépendante de progression de K et de transport des poids. Une représentation cosinus par définition de phase n'est pas une loi de fréquence constante. Réutilise l'infinité arithmétique des deux classes lorsqu'elle est nécessaire, avec ses hypothèses.

**5. Couplage multiplicatif.** Exécute R2 : diviseurs, factorielle, Möbius, intégration avec facteur k. Raccorde le résidu aux masses et moments des excursions. Cherche une compensation AVANT les valeurs absolues. Ne suppose pas de borne critique sur Möbius. Distingue identité exacte et nouvelle estimation.

**6. Énergie et potentiel.** Exécute R3–R4 avec les quatre secteurs et leurs termes croisés. Ne qualifie pas de négatifs les produits de masses positives ; traite le centrage explicitement. Essaie les potentiels enrichis issus des séjours, moments, aires et résidus multiplicatifs. Prouve séparément la borne du potentiel et celle du résidu cumulé. Conserve toutes les branches A–P et le registre de relance du cadrage.

**7. Transport réel du gain.** Pour toute borne indépendante obtenue, calcule l'exposant et la région spectrale exclue. Réutilise les raccords ponctuels existants ou termine le raccord Mellin L², avec holomorphie et convergence. Ne redémontre pas le non-effacement OFF. N'affirme la conservation ON que lorsqu'une preuve la donne ; vérifie couverture, fibres et multiplicités avant une récurrence terminale.

## Discipline de recherche

**Travaux complémentaires cadrés :** lire intégralement `CONSECUTIVITY_WEIGHT_VARIATION_REFINEMENT_20261024.md`. Commencer par la courte amélioration G4 (sommation par parties symétrique + variation unimodale ⇒ borne par le maximum), sans redémontrer G1. Vérifier la conversion `k_cell=k_rem+1_{a=1}`. Puis formaliser le certificat de consécutivité par facteurs premiers et sa partition sans double comptage ; examiner l'identité pondérée d'inclusion-exclusion avec les masses grammaticales. Conserver distincts `A_prime/D_prime` et `A_full/E_full`. Les nouvelles formules sont à vérifier et formaliser, non des acquis Lean. Le gain G4 est une constante, pas un nouvel exposant collectif.

Pour chaque tentative : formule, quantificateurs, signatures Lean, origine arithmétique, composition effective, estimation, résidu et gain. Si échec, fournis un contre-modèle des SEULES hypothèses testées et identifie la contrainte authentique à ajouter. Un modèle abstrait ne réfute pas une stabilité des vrais premiers ; il ne doit pas non plus être ignoré comme diagnostic des hypothèses insuffisantes.

Ne réduis pas l'événement à son symbole, ne transforme pas les quatre arêtes en événements indépendants, ne conclus pas à l'insuffisance définitive de la grammaire. Ne suppose pas davantage que quatre arêtes imposent déjà une borne sur toutes les masses. La flèche composition → contrôle global est précisément à découvrir.

Réutilise les expériences existantes uniquement pour conventions, objets canoniques, candidats et échecs documentés. Aucun calcul empirique nouveau. Ne revendique pas un audit exhaustif sans inventaire correspondant.

## Livrables et publication

Produis `FOUR_TRANSITION_GLOBAL_STABILITY_RESULTS.md`, le registre des essais A–P, les preuves utiles, les journaux et la matrice causale mise à jour. Distingue résultat sur papier, résultat compilé, stabilité arithmétique et cause spectrale complète.

Compile chaque nouveau module, contrôle `#print axioms`, puis exécute `lake build RHV6Fresh`. Aucun `sorry`, `admit`, nouvel axiome ou prémisse équivalente à RH présentée comme indépendante. N'utilise pas de résultat contaminé par `sorryAx`. Vérifie le verrou historique `authentic_engaged_cascade_forbids_insertion` au lieu d'en présumer le statut actuel.

Committe et pousse les résultats vérifiés sur `main`. Rapporte les exposants réellement démontrés et les obligations réellement éliminées. Si la fermeture n'est pas obtenue, livre les réductions prouvées, l'inégalité précise encore ouverte et les essais suivants justifiés. Ne termine pas par un nouveau plan général ni une équivalence renommée.
