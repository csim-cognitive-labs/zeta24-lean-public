# Mission autonome Luna — oscillation grammaticale, compensation pondérée et couplage global

Date : 23 octobre 2026. Dépôt : `csim-cognitive-labs/neuro-symbolic-consensus`.
Répertoire de travail : `formalization/RHV6Fresh/`.
Branche obligatoire : **main**. Aucun reset, aucune nouvelle branche, aucune suppression des travaux précédents.

> **Complément prioritaire du 23 octobre : lire aussi la section 12 avant exécution.** Elle précise le statut acquis du non-effacement spectral, la permanence de l’oscillation et le programme prioritaire de redistribution arithmétique. Toutes les pistes précédentes sont conservées ; leur objectif est de borner le reste, jamais d’effacer un OFF.

## 1. Instruction de lancement et résultat recherché

Exécuter ce plan de manière autonome, dans l'ordre des priorités ci-dessous. Faire les preuves accessibles, puis attaquer les raccords ouverts. Ne pas s'arrêter à une implication conditionnelle vers RH, à un tableau expérimental ou à une reformulation de la borne critique.

Point de départ : les transitions premières constituent une oscillation à deux états avec des maintiens. Cette structure fournit un bilan signé borné. La première tâche est de démontrer son effet quantitatif sur les poids authentiques. La seconde est de chercher une propriété arithmétique supplémentaire qui couple ce bilan au canal commun centré.

Objectif final de recherche :

> Événements premiers authentiques → loi exacte de composition → compensation pondérée démontrée → contrôle indépendant du reste collectif.

Le succès intermédiaire attendu est une majoration sectorielle universelle formalisée, avec ses limites exactes. Une amélioration du reste collectif est un objectif supplémentaire à démontrer, pas un résultat présupposé.

## 2. Autorité scientifique et protocole de départ

1. Vérifier `git status --short`, `git branch --show-current` et le commit. Préserver tout travail non committé. Passer sur main seulement sans écrasement et exécuter `git pull --ff-only origin main` si compatible avec l'état local.
2. Lire les instructions applicables et les sources ci-dessous. Les signatures, preuves et compilations du commit testé priment sur les mentions historiques de compilation.
3. Consigner le commit initial, la toolchain, les imports et les résultats réellement vérifiés.
4. Ne pas importer un terminal élaboré après erreur comme preuve. Les axiomes standard n'éliminent pas les hypothèses explicites d'un théorème.
5. Ne pas introduire `sorry`, `admit`, nouvel axiome, instance contenant une obligation ouverte, ni modifier les définitions fondamentales pour obtenir une fermeture.

Lectures indispensables, chemins relatifs au projet :

- `experiments/GRAMMAR_CHANNEL_CLOSURE_REFINEMENT_20261023.md` ; `experiments/grammar_channel_validation.md`.
- `experiments/TDD_GrammarChannelObstructions.lean`.
- `experiments/COLLECTIVE_STABILITY_PHYSICAL_DIRECTION_AUDIT_20261023.md`.
- `experiments/PROJECT_CLOSURE_AUDIT_20261022.md` et ses preuves dans `experiments/project_audit/`.
- `experiments/AUDIT_CLAUDE_AND_CRITICAL_REMAINDER_20261022.md` ; `CLAUDE.md` à la racine du dépôt, traité comme document historique.
- `RHV6Fresh/Grammar/Mod6Rigidity.lean`.
- `RHV6Fresh/Terminal/PrimeTransitionDecomposition.lean`, `PrimeBlockDecomposition.lean`, `PrimeGrammarQuantitative.lean`.
- `RHV6Fresh/Terminal/RemainderExponent.lean`, `RemainderEnergy.lean`, `RemainderRepresentation.lean`, `CompensationRigidity.lean`, `PairInteraction.lean`.
- Pour les familles : les maîtres sémantique, mathématique et Lean, puis `experiments/E358_CANONICAL_GRAMMAR_AUDIT.md`. Ne pas remplacer une famille canonique par une classe modulaire.

État historique à revérifier, pas à recopier comme résultat courant : borne indépendante d'exposant un ; borne critique équivalente à RH ; build global bloqué dans `DemonstrationChain.lean` sur `authentic_engaged_cascade_forbids_insertion` (anciennement ligne 854). Des déclarations terminales élaborées après cet échec dépendaient de `sorryAx`.

## 3. Priorités : probabilité de produire un résultat démontré

Ces priorités évaluent l'accessibilité des lemmes, pas la probabilité de résoudre RH. Aucun pourcentage de réussite n'est attribué.

| Ordre | Travail | Résultat raisonnablement accessible | Risque principal |
|---|---|---|---|
| P0 | Oscillation à deux états et sommation par parties | Identités et borne G1 universelles | Confondre oscillation et périodicité |
| P1 | Poids authentiques, variation et G2–G3 | Majorations sectorielles indépendantes | Mauvais raccord source/cible ou bord |
| P2 | Modulo 4, 6, 12 et redistribution exacte au seuil | Théorèmes arithmétiques et équations exactes | Prendre une identité pour une borne |
| P3 | Potentiels enrichis et compositions canoniques | Critères précis, contre-exemples, possibles lemmes nouveaux | Recréer le reste sous un autre nom |
| P4 | Couplage au canal commun et énergie | Recherche centrale, résultat non garanti | Déduire le commun de différences seules |
| P5 | Raccord analytique et exclusion générique OFF | Réutilisation des acquis si une borne indépendante émerge | Introduire implicitement RH |

Ne pas consacrer les premières itérations à refaire les équivalences critiques ou les mesures de Fourier.

## 4. P0 — Démontrer la stabilité exacte de l'oscillation

Pour les premiers p > 3, poser s(p)=+1 dans la classe 1 modulo 6 et s(p)=−1 dans la classe 5. Conserver `state6` comme représentation canonique et démontrer sa conversion vers cette notation.

Les quatre transitions sont les quatre couples de deux états : deux maintiens et deux changements. Le mot d'états peut avoir des maintiens de longueurs variables. Après effacement des maintiens, les orientations des changements alternent nécessairement.

**Sens exact de « stabilité » acquis ici :** le déséquilibre cumulé entre les deux orientations croisées vaut 0, +1 ou −1. Cela ne fixe ni une période, ni une fréquence en position première ou logarithmique, ni une amplitude pondérée constante. La structure est une oscillation binaire avec temps de séjour variables ; ne pas lui attribuer sans preuve un signal sinusoïdal.

Deux preuves complémentaires à développer :

1. Sur une suite abstraite de deux états : filtrer les changements, prouver l'alternance, puis borner toute somme partielle des orientations.
2. Sans filtration : poser a_i=(s_i−s_{i+1})/2. Les maintiens valent zéro, les changements valent ±1 ; la somme télescope exactement en (s_0−s_n)/2. Cette voie est probablement la plus simple à formaliser en premier.

Pour les orientations croisées a_j et S_j=Σ_{i=1}^j a_i, démontrer, pour tous poids réels et tout M≥1 :

\[
H_M=\sum_{j=1}^M a_jw_j
=S_Mw_M+\sum_{j=1}^{M-1}S_j(w_j-w_{j+1}),
\]

\[
\tag{G1}|H_M|\le |w_M|+\sum_{j=1}^{M-1}|w_{j+1}-w_j|.
\]

Traiter M=0 séparément. Réutiliser `weighted_coboundary` au lieu d'en dupliquer la preuve si les conventions le permettent. Formaliser également une version avec constante K lorsque les sommes partielles sont bornées par K : elle sera réutilisable pour les compositions enrichies.

Livrable : `experiments/TDD_WeightedTransitionCompensation.lean`, sans prémisse RH. Après validation, placer les lemmes réutilisables dans un module propre, sans doublons.

## 5. P1 — Appliquer la compensation aux vrais poids

Définitions actuelles vérifiées lors de la rédaction :

- `transitionOf p = (state6 p, state6 (nextPrimeOf p))`.
- `transitionSum N τ` somme sur les premiers sources 3<p<N, de type τ, le poids Λ(p)(N−p).
- Pour p premier, Λ(p)=log p.
- `primePart_four_transitions` conserve le bord p∈{2,3}.
- `primeMass_split` et `powerPart_le` conservent les puissances de premiers.

Attention : le premier cible peut être au-delà de N ; le critère de troncature porte sur la source. Ne pas changer cette convention. Vérifier le lemme qui identifie `nextPrimeOf` au vrai successeur avant d'appliquer l'alternance.

Pour P>3 et 3≤t≤P, étudier w_P(t)=log(t)(P−t). Démontrer : positivité, dérivée P/t−1−log t, dérivée seconde −P/t²−1/t<0. En déduire une forme discrète de variation bornée sur toute suite croissante de positions. Un poids entièrement décroissant est inclus dans l'unimodalité.

Utiliser le supremum sur le domaine ouvert, ou le maximum sur le compact [3,P]. Démontrer sup w_P≤P log P.

Premières cibles suffisantes, sans optimisation prématurée des constantes :

\[
\tag{G2}|H_M|\le 3P\log P.
\]

Lorsque le nombre de changements est pair, apparier leurs orientations et démontrer :

\[
\tag{G3}|H_{2m}|\le 2\sup w_P\le 2P\log P.
\]

La borne ne dépend pas du nombre d'événements, mais dépend de P. Rechercher une constante plus fine seulement après avoir compilé ces cibles et le raccord aux sommes authentiques.

Le résultat attendu contrôle `transitionSum N (true,false) − transitionSum N (false,true)`. Il ne borne pas la somme des quatre masses ni son écart au fond quadratique. Ne pas annoncer une amélioration de l'exposant du reste à ce stade.

Alternative de preuve si l'analyse différentielle ralentit Lean : démontrer d'abord le lemme discret pour une suite non négative croissante puis décroissante ; établir ensuite que les poids authentiques satisfont ses hypothèses. Ne pas laisser cette dernière étape comme hypothèse dans le résultat arithmétique final.

## 6. P2 — Causes arithmétiques et équation de redistribution

### 6.1 Modulo 4, modulo 6, puis modulo 12

Réutiliser `prime_goodMod6` et les lemmes sur `gapClass6`. Démontrer les correspondances :

| Module | Premiers concernés | États | Types ordonnés | Résidus des changements |
|---|---|---|---|---|
| 4 | p>2 | 1,3 | quatre | 2 dans les deux sens |
| 6 | p>3 | 1,5 | quatre | 4 pour 1→5 ; 2 pour 5→1 |
| 12 | p>3 | 1,5,7,11 | seize couples possibles au niveau de l'alphabet | à décomposer par projection |

Quatre types signifie cardinal de l'alphabet des couples, pas preuve que tout couple est réalisé arbitrairement loin. Pour modulo 12, ne pas confondre couples d'états et assertion d'occurrence entre premiers consécutifs.

Expliquer par preuve : modulo 6 combine l'exclusion des multiples de 2 et de 3 ; modulo 4 apporte une autre information sur les impairs. L'alternance abstraite et G1 sont communes aux deux codages binaires. La séparation des orientations par les écarts est un apport du modulo 6.

Formaliser les projections compatibles modulo 12 → modulo 4 et modulo 6. Ne pas inférer de cette compatibilité un contrôle spectral. Ensuite seulement, généraliser à un produit arbitraire de premiers exclus et distinguer admissibilité et primalité.

Livrable : `experiments/TDD_ModularGrammarComparison.lean`.

### 6.2 Redistribution exacte lorsque le seuil augmente

Priorité à une équation, avant tout correcteur supposé borné. Pour un type τ fixé, définir la masse logarithmique non intégrée A_τ(N) sur les mêmes premiers sources p<N. Déduire directement de la somme existante :

\[
M_\tau(N+1)-M_\tau(N)=A_\tau(N)+b_\tau(N),
\]

où b_τ(N)=log N si N>3 est premier de transition τ, et zéro sinon. Vérifier les petits N et toutes les coercitions Lean. La définition du successeur ne dépend pas du seuil.

Étudier également l'équation pour la somme commune et la différence croisée. Conserver la variation du fond N²/2, du bord et des puissances. Cette identité dit comment les anciens poids évoluent et comment un événement entre dans la somme ; elle ne majore pas automatiquement l'écart centré.

Livrable : `experiments/TDD_TransitionMassRedistribution.lean`.

## 7. P3 — Compositions, potentiels et contre-exemples prioritaires

Explorer dans cet ordre :

1. **Potentiels sur états et transitions.** Caractériser les récompenses qui sont des différences de potentiel ; leurs sommes sont contrôlées par les extrémités. Sur un graphe fini, tester les sommes autour des cycles pour détecter les récompenses qui ne sont pas de cette forme. Raccorder ce contrôle aux variations des poids par G1 généralisé.
2. **Compositions canoniques du projet.** Utiliser les véritables patterns, familles et méta-patterns. Identifier les retours qui forcent un bilan signé borné. Une règle observée doit devenir un énoncé exact, puis être prouvée ou réfutée.
3. **Enrichissement par positions et écarts.** Introduire uniquement une information définie depuis les vrais événements, indépendante de l'écart centré à contrôler. Chercher son équation de transport exacte avant de proposer sa borne.
4. **Contraintes modulaires raffinées.** Tester si elles excluent un contre-modèle précédent sans simplement déplacer le degré de liberté commun. Conserver la consécutivité réelle des premiers comme obligation distincte des congruences.

Contre-tests obligatoires : longues séries de maintiens, alternances rapides, mêmes orientations à positions différentes, masses communes ajoutées aux quatre cases, cycles abstraits compatibles avec les règles retenues. Ces objets sont des contre-modèles des prémisses abstraites, pas des suites alternatives de vrais premiers.

Réutiliser `common_shift` et `positive_common_unbounded`. Une borne sur un potentiel d'état n'interdit pas un accroissement commun. Ne pas définir le potentiel comme le reste lui-même.

Livrable : `experiments/GRAMMAR_COMPENSATION_CANDIDATE_LEDGER.md`, une fiche par candidat : formule, source, hypothèses, contre-exemple, raffinement, preuve, conséquence exacte.

## 8. P4 — Couplage indépendant au canal commun

Conserver quatre masses M++, M+−, M−+, M−−. Séparer :

- H=M+−−M−+ : différence croisée à contrôler par P1.
- Les autres coordonnées différentielles, sans leur attribuer la même borne sans preuve.
- C : somme des quatre masses ; `primePart = boundaryPart + C`.
- Le fond analytique et les corrections nécessaires au reste effectivement utilisé.

La cible exploratoire est une identité de C−B avec des quantités contrôlables indépendamment. Une information grammaticale supplémentaire G doit avoir une définition qui ne contient pas implicitement C−B. Pour chaque identité candidate, prouver séparément la borne de chacun de ses termes.

Trois voies conservées, par ordre de travail :

1. **Redistribution / correcteur arithmétique.** Partir des équations P2, chercher une compensation des accroissements avec un budget prouvé. Les correcteurs d'état seuls sont déjà insuffisants ; exploiter les contraintes supplémentaires réellement démontrées.
2. **Compensation quadratique.** Développer exactement le carré de la quantité centrée, y compris les termes croisés et les bords. La diagonale positive ne borne pas automatiquement le carré de la somme. Rechercher l'inégalité qui contrôle effectivement les corrélations.
3. **Transfert énergétique.** Réutiliser la borne indépendante sur ΣΛ(n)² de `RemainderEnergy`. Tester une comparaison du carré du reste lissé avec cette énergie. La comparaison est une obligation nouvelle, pas une conséquence de Cauchy–Schwarz sans perte. Respecter la normalisation exacte du reste et les termes du fond.

Garder comme voie analytique secondaire la décomposition des séries sectorielles : déterminer les domaines de convergence et de continuation. Le canal d'adjacence n'est pas automatiquement la série de Dirichlet tordue par χ3. Une borne différentielle ne rend pas le canal commun régulier ; les résidus communs et les zéros communs éventuels doivent être traités.

Les pistes géométriques, d'opérateur ou de forme quadratique des audits précédents restent archivées et disponibles. Les remonter en priorité seulement si un nouveau lemme fournit leur raccord indépendant. Une analogie physique de stabilité ne remplace pas cette inégalité.

## 9. P5 — Portée infinie et conséquences spectrales

Toutes les assertions arithmétiques centrales doivent être quantifiées pour tout seuil, avec constantes uniformes appropriées. Un seuil variable dans une preuve universelle n'est pas une fenêtre empirique privilégiée. Aucun nombre d'événements fixé n'est une prémisse de fermeture.

Tout passage à une somme infinie exige un théorème de convergence, une domination ou une justification de limite. Ne pas manipuler la série spectrale complète comme une somme absolument convergente si la formule utilisée ne le permet pas.

Si une borne arithmétique indépendante apparaît :

1. Identifier le canal et la normalisation exacte.
2. Ajouter bord et puissances via les identités existantes.
3. Déduire l'exposant effectivement obtenu, avec les logarithmes et quantificateurs epsilon.
4. Réutiliser `mirror_pair_exponent_le_remainderExponent` et les raccords de `ClosureRoutes`, sans refaire l'anti-compensation déjà démontrée.
5. Examiner un zéro arbitraire et sa constellation complète. La symétrie est compatible avec une constellation OFF ; elle ne l'exclut pas seule.
6. Déduire éventuellement le caractère ON du premier et des suivants d'une loi générique. Ne pas utiliser le comptage du premier zéro comme mécanisme de stabilité recherché.

Interdictions logiques : supposer la domination universelle du premier zéro, `PNoRegimeChange`, un budget collectif équivalent à RH, la borne critique ou l'absence universelle de défaut, puis présenter leur conséquence comme nouvelle preuve indépendante.

Les certificats de comptage historiques sont conservés ; ils ne sont pas l'axe prioritaire de cette mission générique. La voie cofinale reste documentée, sans refaire des comptages bornés comme argument de fermeture.

## 10. Expériences autorisées et boucles de raffinement

Priorité aux preuves et aux contre-exemples exacts. Ne pas lancer une nouvelle campagne de fenêtres 12/24/36/5000/20000 ou de Fourier pour justifier une assertion universelle.

Expériences utiles, dans cet ordre :

1. Énumération exhaustive de petits chemins abstraits pour détecter une erreur de signe, de bord ou un contre-exemple minimal à une identité proposée.
2. Recherche de cycles et résolution exacte des équations de potentiel sur un graphe canonique ; fournir le certificat algébrique, pas seulement une sortie numérique.
3. Vérification symbolique des équations de redistribution et de variation ; retranscrire les résultats utiles en Lean.
4. Diagnostics sur données premières existantes uniquement pour localiser un échec ou départager deux formules candidates. Les logarithmes flottants ne certifient pas une inégalité universelle. Ne pas utiliser ces diagnostics comme fondement du résultat.

Pour chaque candidat : formuler → tenter la preuve → chercher le contre-exemple → identifier l'hypothèse manquante → raffiner → retester → compiler → vérifier les axiomes → mesurer la conséquence réelle. Si le candidat échoue, conserver l'énoncé et son témoin dans le registre. Un TDD conditionnel est un outil intermédiaire ; continuer à attaquer sa condition, ou expliquer précisément pourquoi elle reste ouverte.

Ne pas multiplier les TDD qui reformulent simplement RH. Ne pas passer indéfiniment sur une conjecture bloquée : après les tentatives distinctes documentées, poursuivre les autres voies indépendantes et revenir avec les nouveaux acquis.

## 11. Validation Lean, publications et livraison

Nouveaux noms suggérés, à adapter pour éviter les doublons :

- `experiments/TDD_WeightedTransitionCompensation.lean`.
- `experiments/TDD_ModularGrammarComparison.lean`.
- `experiments/TDD_TransitionMassRedistribution.lean`.
- Un TDD supplémentaire seulement pour un candidat arithmétique nouveau et précis.
- `experiments/GRAMMAR_COMPENSATION_CANDIDATE_LEDGER.md`.
- `experiments/LUNA_GLOBAL_GRAMMAR_COMPENSATION_RESULTS.md`.
- Journaux de compilation, sorties d'axiomes, scripts de contre-tests et données nécessaires à leur reproduction.

Compiler chaque fichier réel avec `lake env lean experiments/<fichier>.lean`, depuis `formalization/RHV6Fresh`. Ajouter `#print axioms` pour chaque nouveau résultat et ses auxiliaires critiques. Vérifier les signatures, les hypothèses et l'absence de `sorryAx`. Ajouter les modules à la bibliothèque après compilation locale.

Pour chaque itération significative modifiant Lean, exécuter `lake build RHV6Fresh`, enregistrer la sortie complète et le code de retour. Distinguer les erreurs nouvelles du verrou historique ; ne pas supprimer ou masquer celui-ci. Une itération documentaire ne nécessite pas de prétendre avoir recompilé la bibliothèque.

Avant publication : vérifier le diff, ne committer que les fichiers concernés et conserver tous les travaux précédents. Committer puis pousser directement avec `git push origin main`. Si main distant a avancé, intégrer sans reset ni écrasement, revalider les fichiers concernés puis pousser sans force. Vérifier l'égalité du commit local avec la référence distante après publication. Consigner les hashes dans le rapport de livraison.

Le rapport final doit distinguer explicitement :

1. Identités et inégalités nouvelles prouvées depuis les états, puis depuis les premiers.
2. Compensations sectorielles et leurs constantes, séparées des bornes collectives.
3. Contre-exemples, règles réfutées et raffinements survivants.
4. Raccords encore ouverts et éventuelles équivalences à RH.
5. Meilleur exposant effectivement démontré pour le reste.
6. Résultats de compilation locaux, axiomes, build global et commits publiés.

**Premier jalon obligatoire : rendre la stabilité de l'oscillation quantitative par G1, puis G2–G3 pour les transitions authentiques. Prochain verrou : découvrir et démontrer ce qui couple cette compensation au canal commun centré.**


## 12. Raffinement prioritaire — rigidité acquise, stabilité arithmétique à construire

### 12.1 Correction de cible et portée exacte des acquis

Ce complément conserve intégralement les sections 1–11. Il précise leur interprétation et l'ordre opérationnel : **un correcteur grammatical doit contrôler une observable arithmétique ; il ne doit pas absorber, supprimer ou réorganiser un OFF pour le faire disparaître.** La recherche de cet effacement n'est plus une tâche ouverte.

Source relue : `RHV6Fresh/Terminal/CompensationRigidity.lean`. Le théorème exact est :

```lean
theorem compensation_closure_verdict {z : TrueZero} (hOff : PIsOffCriticalLine z.1) :
    (∀ (ι : Type) (Rep : SpectralRepresentation ι),
      ∃ i, Rep.weight i ≠ 0 ∧ (Rep.point i).re ≠ 1 / 2) ∧
      1 / 2 < remainderExponent
```

Luna doit réutiliser cette conclusion, sans reconstruire son argument de Mellin. Lire aussi la structure `SpectralRepresentation` dans `Terminal/SpectralUniqueness.lean` : « toute représentation » désigne celles qui satisfont ses champs d'admissibilité, pas toute somme formelle ni tout ajustement fini. La première conclusion garantit la persistance d'un support OFF non nul ; ne pas lui attribuer, sans consulter les résultats plus précis, l'identification de chaque indice d'une représentation arbitraire.

Deux mécanismes distincts restent simultanément valides :

| Mécanisme | Source | Conséquence utilisable |
|---|---|---|
| Non-effacement dans une représentation admissible du même reste | `compensation_closure_verdict` | OFF authentique implique support OFF non nul et exposant supercritique |
| Interactions compensatrices entre contributions finies | `stepCross_forced_by_demand`, `stepCross_neg_iff`, `stepCross_nonneg_of_aligned` | Les croisés peuvent être négatifs ; leur signe exige des hypothèses précises |
| Conservation de la lecture individuelle par les contacts | ancien `formalization/rh_gap_criterion/RiemannHypothesisProof/NonCompensation.lean` | Identité individuelle récupérable ; ce fichier historique ne prouve pas à lui seul la borne collective |

L'ancien fichier indique explicitement que sa portée est la lecture des contacts et laisse ouverte sa propre obligation sur l'observable. Ne pas confondre cette ancienne étape avec le résultat plus récent de RHV6Fresh.

La chaîne à viser est donc :

> Oscillation et contraintes authentiques de positions → inégalité arithmétique indépendante → borne quantitative du reste lissé → exclusion OFF par rigidité déjà disponible.

L'étape nouvelle difficile est l'inégalité sur le canal commun. Une compensation sectorielle prouvée reste un acquis réel, même si elle ne fournit pas encore cette étape.

### 12.2 Deux propriétés infinies à distinguer et démontrer séparément

**A. Bilan de toute portion d'histoire.** Pour tous indices m<N dans l'énumération des premiers strictement supérieurs à 3, établir

\[
N_{15}(m,N)-N_{51}(m,N)=(s(p_m)-s(p_N))/2,
\qquad |N_{15}(m,N)-N_{51}(m,N)|\le1.
\]

Préciser que les arêtes comptées ont indices m≤i<N. Cette identité universelle découle des deux états, même pour une suite finalement constante. Elle ne dépend d'aucune taille choisie expérimentalement.

**B. Permanence des changements pour les vrais premiers.** Prouver séparément que chacune des classes 1 et 5 modulo 6 contient des premiers arbitrairement grands. Réutiliser d'abord un résultat existant du dépôt ou de Mathlib sur les progressions arithmétiques ; relever sa signature et ses axiomes. À défaut, rechercher une preuve arithmétique adaptée à ces deux classes. Ne pas postuler cette infinitude dans le théorème final sur les premiers.

Déduire ensuite : si les changements étaient en nombre fini, la suite des états serait constante à partir d'un certain rang, ce qui contredirait cette infinitude dans l'autre classe. Les changements sont donc infinis ; leur alternance force séparément la divergence des deux compteurs croisés.

**Ne pas sauter cette justification.** L'infinitude des premiers seule et l'alternance conditionnelle des changements ne suffisent pas à établir B. A+B donnent une oscillation permanente avec déséquilibre signé borné ; elles ne donnent ni fréquence minimale de changement, ni durée de séjour bornée, ni contrôle des poids ou de la densité commune.

Contre-test exact à conserver : construire des mots binaires avec des séjours croissants arbitrairement longs, où les deux orientations apparaissent infiniment souvent. Ils satisfont A+B. Ils montrent quelles conclusions quantitatives exigent une information supplémentaire. Ce ne sont pas des contre-exemples sur les premiers authentiques.

### 12.3 Meilleure piste opérationnelle : redistribution exacte, puis contrôle de son terme libre

Cette piste est prioritaire parce qu'elle part des sommes arithmétiques effectivement utilisées par le projet, fournit des étapes prouvables et expose le défaut de contrôle sans introduire une nouvelle prémisse spectrale. Il ne s'agit pas d'une promesse de fermeture.

**Ordre effectif, plus précis que le tableau général :** vérification de la rigidité → P0/G1 → P1/G2–G3 → équations exactes P2.2 → comparaison de ces équations dans les canaux → recherche ciblée P3/P4. P2.1 et la permanence B sont des tâches de fond conservées ; elles ne doivent pas retarder une identité de redistribution accessible. La comparaison modulaire seule n'est pas prioritaire sur le raccord des masses.

#### Étape R1 — Fixer l'objet et ses unités

Employer exactement

\[
A(N)=\operatorname{primeMass}(N)=\sum_{n<N}\Lambda(n)(N-n),
\qquad E(N)=A(N)-N^2/2.
\]

Ne pas substituer le reste non lissé ψ(N)−N à `smoothedRemainder`. Le lemme existant `remainder_natCast_le` donne une majoration par |E(N)|/N plus le fond borné ; `remainder_growth_of_blocks` transporte une borne universelle aux entiers vers tous les réels x>1. Ici « blocks » est le nom du théorème existant, pas une expérience sur une fenêtre de taille choisie.

Décrire explicitement les unités : un gain sur E est divisé par N pour atteindre le reste lissé. Une borne sectorielle en N log N n'est pas une borne sur E tant que l'identité de couplage manque.

#### Étape R2 — Fermer les équations de différences sans hypothèse analytique

Depuis les sommes finies, prouver pour tout entier N dans le domaine précisé :

\[
A(N+1)-A(N)=\sum_{n\le N}\Lambda(n),
\]
\[
E(N+1)-E(N)=\sum_{n\le N}\Lambda(n)-N-\tfrac12,
\]
\[
E(N+2)-2E(N+1)+E(N)=\Lambda(N+1)-1.
\]

Ces identités exposent la source arithmétique commune ; elles ne bornent pas ses accumulations. Vérifier N=0 et les conventions Λ(0), Λ(1), puis formaliser le domaine retenu. La dernière identité montre que les différences finies seules restituent l'obligation de compensation de Λ−1 : ne pas annoncer une amélioration pour avoir renommé cette obligation.

Établir les versions sectorielles de P2.2 et leur recomposition exacte vers ces identités, avec les premiers 2 et 3 et toutes les puissances. Identifier ce que G1–G3 contrôle effectivement dans ce système et quel terme libre demeure.

#### Étape R3 — Construire le premier raccord candidat, sans le présupposer

Pour chaque composition canonique enrichie, rechercher une décomposition de la source commune en :

1. une différence de potentiel défini indépendamment depuis les événements ;
2. des termes sectoriels dont la majoration est déjà démontrée ;
3. un résidu explicite à contrôler et les corrections de bord.

Commencer par les potentiels d'état, puis de transition, puis des compositions canoniques les plus courtes : vérifier les sommes de cycle et exhiber leur insuffisance si nécessaire. Les cycles de maintien sont un test indispensable. Ajouter ensuite les positions, les écarts et les poids authentiques, avec leur loi exacte de mise à jour.

**Interdiction de fermeture tautologique :** définir le potentiel comme une somme cumulée de Λ−1 donne une identité, pas un contrôle. Définir le résidu comme « ce qui manque » n'est utile que si sa structure apporte une majoration indépendante. Afficher toutes les dépendances et démontrer leur budget séparément.

Pour chaque décomposition, consigner la taille démontrée de chaque terme après sommation et après la division par N. Un résidu encore d'ordre N² laisse l'exposant un inchangé, même si tous les termes sectoriels sont petits.

#### Étape R4 — Critères chiffrés de progression et raccord final

- Une borne |E(N)|≤C N^(1+α) avec α<1 améliore réellement la borne indépendante actuelle, après application du raccord existant ; elle ne ferme pas nécessairement RH.
- Une famille |E(N)|≤Cε N^(3/2+ε), pour tout ε>0 et tout N≥2, suffit au seuil critique de l'exposant. Les constantes doivent être indépendantes de N.
- Une borne |E(N)|≤C N^(3/2)(log N)^k avec k fixé et non négatif donne cette famille, après preuve de l'absorption des logarithmes.
- Si seul `primePart` est contrôlé, conserver `powerPart_le` : son terme N^(3/2) log N est compatible avec la cible epsilon mais ne doit pas être supprimé. Conserver également `boundaryPart`.

Ces cibles sont des critères de validation, **pas des hypothèses indépendantes acquises**. Auditer toute équivalence à RH avant d'utiliser le mot « fermeture ». Une fois la cible réellement déduite des premiers, réutiliser `compensation_closure_verdict` pour un zéro arbitraire : la contradiction se situe entre les deux bornes sur l'exposant. Inutile d'inventer un ordre dynamique des choix des zéros.

### 12.4 Branches de raffinement si le transport ne ferme pas

Préserver toutes les voies antérieures, mais les ouvrir selon le défaut identifié :

1. **Résidu de position non contrôlé :** rechercher une contrainte démontrable sur les écarts et leur pondération, qui ne découle pas de la seule suite des états. Tester d'abord si un déplacement des positions compatible avec les prémisses conservées réfute la borne candidate.
2. **Sommes de cycles non nulles :** enrichir la composition par une quantité arithmétique indépendante ; démontrer pourquoi cette quantité contraint le cycle. Ajouter seulement des états modulaires ne supprime pas automatiquement la liberté du canal commun.
3. **Défaut quadratique :** utiliser les identités de croisés de `CompensationRigidity`. Une négativité observée ne suffit pas ; chercher un bilan uniforme prouvé qui conserve tous les termes croisés. Ne pas remplacer le carré d'une somme par la somme des carrés.
4. **Transport énergétique :** réutiliser la borne sur ΣΛ², puis isoler et attaquer la comparaison effective avec le carré du reste lissé. Si cette comparaison est équivalente à RH, la présenter comme obligation à prouver, jamais comme invariant déjà disponible.

Luna doit publier les contre-exemples et les gains partiels même si aucune branche n'atteint le seuil critique. Ne pas rechercher une compensation qui annulerait un OFF : rechercher ce qui rend impossible, arithmétiquement, la croissance globale qu'il imposerait.

### 12.5 Garde-fous et livrables supplémentaires

Ajouter au registre des candidats les colonnes suivantes : objet exact ; propriété universelle ; origine arithmétique ; contrôle sectoriel ou commun ; terme libre ; exposant avant/après normalisation ; hypothèses non démontrées ; dépendances à RH ; contre-modèle abstrait ; axiomes ; prochain raffinement.

Livrables supplémentaires, sans retirer ceux de la section 11 :

- Preuve de l'identité de bilan pour tous m<N et, séparément, de la permanence des changements authentiques ; intégrer aux modules existants si possible.
- Identités R2 et versions sectorielles dans le TDD de redistribution déjà prévu, sans multiplier les fichiers pour des variantes équivalentes.
- Diagramme de dépendances reliant chaque nouveau lemme à `primeMass`, au reste lissé et à `compensation_closure_verdict`.
- Une fiche par obstruction où apparaissent précisément la première majoration manquante et la raison pour laquelle les acquis disponibles ne la fournissent pas encore.

**Critère anti-dérive :** après chaque itération, répondre à « Avons-nous obtenu une nouvelle contrainte sur le canal commun, ou seulement une propriété supplémentaire de ses différences ? ». Une réponse sectorielle n'annule pas le résultat ; elle interdit seulement de le présenter comme une fermeture collective.

**Critère de fin de preuve :** aucun zéro OFF ne peut être exclu au seul motif qu'il créerait un défaut persistant. Il faut démontrer indépendamment que le reste arithmétique ne peut porter la croissance correspondante. La rigidité spectrale fournit déjà l'autre moitié de cette contradiction.

### 12.6 Vérification effectuée pour ce complément

Base de sources : `360d263c27d35d7bb702ea848c5255387a920d47`, main synchronisé. Le 23 octobre 2026, `lake env lean experiments/CollectiveStabilityAuditProbe.lean` a terminé avec code 0. Les huit déclarations sondées, dont `compensation_closure_verdict`, affichent uniquement `propext`, `Classical.choice`, `Quot.sound` dans leurs dépendances axiomatiques. Cette vérification utilise les imports disponibles ; elle ne constitue pas une reconstruction complète de la bibliothèque depuis zéro. Les nouvelles étapes proposées ici ne sont pas présentées comme déjà formalisées. Aucun fichier Lean n'a été modifié et le build global n'a pas été relancé pour cette modification documentaire. Une vérification automatique confirme que toutes les lignes du plan précédent sont conservées dans leur ordre.

## 13. Raffinement additionnel — séjours, écarts authentiques et aire du défaut

### 13.1 Apport du nouveau texte et statut

Ce complément conserve toutes les sections précédentes. Le nouveau texte apporte une localisation utile de la liberté résiduelle : les multiples de six contenus dans les écarts, puis leur relation aux poids logarithmiques. Il n'apporte pas encore de majoration nouvelle. Les identités ci-dessous sont des dérivations mathématiques à formaliser, **pas des théorèmes Lean nouvellement compilés**. Les noms proposés sont des objectifs de travail.

Priorité à la chaîne concrète suivante : décomposition exacte de l'écart → défaut aux premiers → aire exacte entre premiers → décomposition par excursions → contrainte authentiquement arithmétique sur cette aire. Elle précise R2–R3 ; G1–G3, la rigidité spectrale et les autres voies sont conservées. « Prioritaire » signifie ici meilleur raccord vérifiable aux objets du dépôt, et non probabilité démontrée de résoudre RH.

### 13.2 Fixer les conventions avant toute preuve

Énumérer les premiers strictement supérieurs à 3 par p₀=5, p₁=7, etc. Poser sₙ=+1 pour la classe 1, −1 pour la classe 5 ; gₙ=pₙ₊₁−pₙ ; aₙ=(sₙ−sₙ₊₁)/2. Les indices d'arêtes sont toujours dans [m,N), jamais dans [m,N].

La congruence donne exactement, avec kₙ=⌊gₙ/6⌋ :

\[
g_n=6k_n+3a_n^2+a_n.
\]

Les quatre cas doivent être prouvés séparément depuis `Mod6Rigidity`, avec conversions explicites entre naturels, entiers et réels. Pour un maintien aₙ=0, la positivité de l'écart impose kₙ≥1 ; pour un changement kₙ≥0 suffit. Cette restriction doit apparaître dans les contre-modèles.

En sommant :

\[
p_N-p_m=6\sum_{m\le n<N}k_n+3\sum_{m\le n<N}a_n^2+(s_m-s_N)/2.
\]

Le terme signé est borné ; les deux termes positifs ne le sont pas par cette seule identité. La somme des écarts est une identité de positions, pas une deuxième loi indépendante de densité.

Définir Θₙ=Σ₀≤j≤n log pⱼ et Qₙ=pₙ−Θₙ. Attention : Θₙ omet 2 et 3 ; pour la fonction de Chebyshev complète θ, on a θ(pₙ)=Θₙ+log 6. Alors

\[
Q_{n+1}-Q_n=g_n-\log p_{n+1},
\]
\[
Q_N-Q_m=U_{m,N}+(s_m-s_N)/2,
\quad U_{m,N}=\sum_{m\le n<N}(6k_n+3a_n^2-\log p_{n+1}).
\]

La différence bornée n'est pas une estimation de U. Classer U comme **localisation exacte de l'obligation**, non comme invariant indépendant. Une borne critique sur U doit être auditée comme potentielle reformulation d'une borne de Chebyshev. Ne pas remplacer implicitement θ par ψ : les puissances restent à traiter.

### 13.3 Priorité forte : raccorder les écarts à l'aire, sans exiger d'abord une borne ponctuelle

Le reste lissé du projet dépend d'une masse intégrée. Une borne ponctuelle critique sur Q serait utile, mais peut être plus exigeante que l'étape nécessaire. Chercher directement le contrôle de l'aire signée.

Sur chaque intervalle [pₙ,pₙ₊₁), la consécutivité authentique donne θ(t)=θ(pₙ), donc l'identité exacte

\[
\int_{p_n}^{p_{n+1}}(\theta(t)-t)\,dt
=g_n(\log 6-Q_n)-g_n^2/2.
\tag{Aire}
\]

Les valeurs aux extrémités n'affectent pas l'intégrale. Cette formule expose un terme quadratique d'écart absent du simple bilan des orientations. Elle ne garantit aucun signe favorable de la somme.

Pour tout réel X≥5, choisir r avec pᵣ≤X<pᵣ₊₁ et h=X−pᵣ. Poser Aθ(X)=Σₚ≤X log p·(X−p), somme sur tous les premiers. Par intégration de la fonction en escalier :

\[
A_\theta(X)-X^2/2
=C_0+\sum_{n<r}\bigl[g_n(\log6-Q_n)-g_n^2/2\bigr]
+h(\log6-Q_r)-h^2/2,
\]

avec C₀=Aθ(5)−25/2=3 log 2+2 log 3−25/2. Vérifier cette constante et les conventions ≤/< : le terme situé exactement en X a poids nul.

**Avantage précis :** cette identité traite aussi le dernier écart incomplet, pour tout X ; aucun horizon expérimental n'est choisi. Elle permet de viser directement Oε(X^(3/2+ε)) pour l'aire totale. Aux entiers, raccorder Aθ à `primePart`, puis conserver `powerPart_le` et le transport R4. Ne pas prendre la valeur absolue de chaque aire avant d'avoir recherché les compensations signées : cela pourrait perdre le gain recherché.

Premiers TDD à ajouter au fichier de redistribution prévu : décomposition des écarts ; défaut Q ; aire d'un écart ; somme des aires avec bord incomplet ; identification exacte avec `primePart`. Réutiliser les lemmes existants avant de créer des doublons. Ils doivent démontrer des identités, non supposer la borne souhaitée.

### 13.4 Excursions : une partition exacte, deux budgets distincts

Pour lever l'ambiguïté « entre deux changements », noter cⱼ les indices successifs des arêtes qui changent d'état. Définir l'excursion j par les arêtes cⱼ≤n<cⱼ₊₁ ; elle contient le changement initial et les maintiens suivants, sans le changement final. Conserver séparément le préfixe avant c₀ et l'excursion terminale incomplète. L'infinitude des changements relève de 12.2B, pas d'une convention.

Attribuer à chaque arête n le premier d'arrivée pₙ₊₁. Ainsi chaque arrivée est comptée une seule fois, avec masse log pₙ₊₁. Pour une excursion [a,b) :

\[
d_{a,b}=\sum_{a\le n<b}\log p_{n+1}-(p_b-p_a)=Q_a-Q_b.
\]

Définir séparément son aire

\[
J_{a,b}=\sum_{a\le n<b}\bigl[g_n(\log6-Q_n)-g_n^2/2\bigr].
\]

La compensation des d ne contrôle pas à elle seule les J : l'aire dépend aussi des positions, des durées et du niveau Q au départ. Deux excursions successives forment un retour d'état, mais ce retour ne force ni d=0 ni J=0. Prouver les lois de concaténation et les termes de bord, puis tester les couples d'excursions. Ne pas baptiser un retour d'état « cycle de masse fermé » sans preuve.

Deux voies restent ouvertes et doivent être comparées :

1. Contrôle des défauts aux extrémités **et** des défauts internes, puis intégration : suffisant mais potentiellement trop fort.
2. Contrôle direct de la somme signée des aires, avec l'excursion et l'écart incomplets : plus directement adapté au reste du projet.

Privilégier la seconde pour le transport analytique ; conserver la première comme outil et comme test d'obstruction.

### 13.5 Réduire les libertés : contre-modèles, puis information multiplicative

**Test négatif obligatoire.** Construire des entiers abstraits q₀=7, aₙ=(−1)ⁿ, kₙ=n² et qₙ₊₁=qₙ+6n²+3+aₙ. Leur état alterne bien entre 1 et 5 modulo 6 ; ils réalisent uniquement les deux transitions croisées, pas les quatre types. Ils vérifient les identités modulaires, qₙ d'ordre n³, et Σⱼ≤n log qⱼ=O(n log n). Leur défaut est donc de l'ordre de qₙ. Ce ne sont pas des premiers consécutifs. Pour tester une règle exigeant aussi des maintiens, construire une variante avec maintiens explicites, k≥1 sur ces arêtes, et vérifier toutes ses prémisses.

Ne pas utiliser ce contre-modèle pour réfuter une propriété qui suppose la primalité. Il sert à identifier la prémisse authentique effectivement utilisée par une preuve. Ajouter des séjours arbitrairement longs montre aussi pourquoi la borne aux seuls retours ne contrôle pas l'intérieur.

**Premier apport authentique à explorer : factorisation et poids.** Au-delà de « tous les intermédiaires sont composés », utiliser l'identité arithmétique

\[
\sum_{d\mid n}\Lambda(d)=\log n\quad(n\ge1).
\]

Sa justification est la factorisation première : pour chaque facteur p d'exposant e, les puissances p,…,pᵉ contribuent e log p. Rechercher le lemme Mathlib exact et ses hypothèses avant toute réimplémentation. En sommant jusqu'à M entier :

\[
\sum_{d\le M}\Lambda(d)\lfloor M/d\rfloor=\log(M!).
\]

Ce sont des identités candidates à réutiliser, pas de nouvelles bornes. Leur intérêt est d'imposer simultanément les contraintes de tous les diviseurs et de conserver exactement les puissances premières. Ne pas considérer la seule composité des intermédiaires comme une estimation quantitative.

Ordre des tentatives :

1. Soustraire l'identité des diviseurs aux deux extrémités d'une excursion ; conserver exactement les différences de parties entières.
2. Pondérer/sommer pour obtenir une identité sur son aire et exposer tous les restes de parties entières.
3. Identifier quels termes sont déjà contrôlés par G1–G3 et lesquels restent communs ; ne pas supposer une indépendance statistique des divisibilités.
4. Tenter une majoration signée du reste, avec constantes uniformes et correction terminale. Si elle ne donne que la borne linéaire du reste lissé, l'enregistrer comme telle.

Toute troncature des diviseurs doit avoir un complément exactement conservé puis borné. Une découpe dépendant de la variable peut être un outil de preuve universel ; ce n'est pas une fenêtre empirique. Ne pas introduire une borne de crible ou une annulation de Möbius sans démontrer ou citer sa portée exacte. Aucun gain critique n'est acquis ici.

### 13.6 Quatre essais de fermeture ciblés, classés par utilité opérationnelle

| Priorité | Essai | Objet à construire, sans présupposer sa borne | Premier test éliminatoire | Succès concret |
|---|---|---|---|---|
| 1 | Aire des excursions authentiques | Décomposition exacte des J et du bord à partir des identités de diviseurs | Le reste est-il simplement l'aire initiale renommée ? | Gain de puissance uniforme sur la masse intégrée |
| 2 | Correcteur de position et de séjour | Fonction explicite des données arithmétiques avec loi locale vérifiable | Sommes de cycles, séjours longs, définition cumulée tautologique | Budget du potentiel et du résidu prouvé séparément |
| 3 | Bilan quadratique des aires | Forme incluant toutes les interactions signées et les corrections de bord | Une inégalité utilise-t-elle illicitement seulement la diagonale ? | Comparaison coercive indépendante et majorant arithmétique |
| 4 | Identité multiplicative globale | Réorganisation exacte de la somme sur les diviseurs couplée aux excursions | Le complément ou les corrélations sont-ils laissés sans contrôle ? | Majorant signé meilleur que la borne indépendante actuelle |

Ces essais partagent leurs lemmes ; ne pas lancer quatre variantes conditionnelles de RH. Chacun doit produire soit une identité exploitable, soit un contre-exemple précis, soit une inégalité réellement nouvelle. Le critère final reste R4. Une condition courte n'est pas une condition facile, ni indépendante par sa seule formulation.

### 13.7 Piste totalement libre demandée — conjecture de budget arithmétique de l'aire

**Statut : proposition de fermeture sans preuve, sans garantie de vérité et sans validation expérimentale revendiquée.** Elle est motivée par les poids de Mangoldt, les identités de diviseurs et la possibilité d'un contrôle quadratique ; aucun acquis actuel ne justifie encore sa coercivité.

Chercher une énergie arithmétique positive V(N), définie explicitement par la factorisation et les excursions authentiques, pour laquelle on pourrait prouver simultanément, avec des constantes uniformes et un entier q≥0 fixé :

\[
|E(N)|^2\le C N^2 V(N),
\qquad
V(N)\le C' N(\log(2N))^q.
\]

Ces deux conclusions donneraient |E(N)|≤√(CC') N^(3/2)(log(2N))^(q/2), puis la fermeture par les raccords existants. C'est une version orientée vers l'aire de la voie énergétique déjà conservée, pas un résultat indépendant supplémentaire.

**Interprétation libre :** la factorisation répartirait le coût des longs séjours entre les événements qui les composent ; une longue dérive d'aire ne pourrait alors se poursuivre sans consommer un budget arithmétique insuffisant. Cette description est une intuition de mécanisme, pas une loi physique démontrée des premiers.

Pour rendre cette idée testable, commencer par V₀(N)=1+Σₙ≤N Λ(n)², dont le projet dispose déjà d'un contrôle de taille appropriée, et examiner l'inégalité |E(N)|²≤C N² V₀(N). **Cette comparaison est précisément non démontrée et suffisamment forte pour fermer RH ; elle ne doit jamais être appelée un acquis grammatical.** Rechercher sa preuve par les termes croisés de l'aire et les identités de diviseurs. Une application directe de Cauchy–Schwarz peut perdre un facteur et ne suffit pas.

Si V₀ ne fournit aucune preuve, un enrichissement doit être écrit explicitement avec ses poids, ses signes et son domaine avant tout TDD de fermeture. Interdictions : V=E²/N² par définition ; énergie construite depuis les zéros supposés ON ; suppression des interactions gênantes ; borne postulée sur le correcteur. Le budget supérieur et la coercivité inférieure sont deux obligations différentes, même si leur conjonction tient en une ligne.

Critère d'abandon de cette formulation : si les seules définitions proposées réencodent E ou si aucun budget indépendant n'est obtenu, conserver la conjecture dans le registre et revenir aux identités des priorités 1 et 4. Ne pas présenter cette piste libre comme plus probable que les autres sans élément mathématique nouveau.

### 13.8 Séquence autonome et livrables anti-dérive

1. Formaliser la décomposition g et Q, avec 2,3 et les conventions de bord ; compiler et imprimer les axiomes.
2. Formaliser l'aire exacte et son raccord à `primePart` ; vérifier le cas X=5 et le dernier écart incomplet algébriquement.
3. Construire le contre-modèle modulaire et préciser exactement les hypothèses qu'il satisfait ; ne pas prétendre qu'il couvre les quatre transitions s'il n'en réalise que deux.
4. Définir la partition en excursions, prouver les lois de concaténation et identifier les deux budgets distincts d et J.
5. Réutiliser l'identité des diviseurs ; écrire une première décomposition complète du résidu d'aire. Afficher chaque terme non contrôlé.
6. Attaquer les bornes de cette décomposition avant toute nouvelle équivalence terminale. Une expérience sert à trouver une erreur, un contre-exemple ou une forme candidate ; jamais à certifier l'infini.
7. Ouvrir la conjecture énergétique libre seulement avec une formule explicite ; documenter séparément la construction, le budget et la coercivité.

Ajouter au registre : convention de séjour ; bord incomplet ; puissance première conservée ; gain pointwise ou intégré ; terme de divisibilité restant ; coût d'une prise de valeurs absolues ; première hypothèse réellement absente.

Le premier résultat attendu n'est pas RH : c'est un raccord arithmétique exact et compilé entre les écarts, les séjours et la masse lissée. Le résultat décisif suivant serait une majoration indépendante de cette masse. À ce jour, ce complément n'établit aucune nouvelle borne de puissance.

### 13.9 Portée de cette publication

Ajout documentaire à main, à partir du plan au commit `2832928043f3d9ff4032fdce71160611edbab68a`. Les signatures de `PrimeBlockDecomposition.lean` et `PrimeTransitionDecomposition.lean` ont été reconsultées pour le raccord aux masses et aux puissances. Aucun théorème nouveau n'a été compilé dans cette itération, aucun build global n'est revendiqué. La conservation intégrale du texte antérieur et le diff sont vérifiés avant publication.

## 14. Ajout — fermeture d'un invariant par les passages authentiques

### 14.1 Apport et priorité de cette direction

Le nouveau texte apporte une voie géométrique distincte : établir la préservation de β sur chaque passage authentique, puis composer ces préservations. Elle complète les sections 12–13 ; elle ne remplace ni les excursions, ni les identités de diviseurs, ni les budgets d'aire, ni la conjecture énergétique libre. Le non-effacement OFF reste un acquis à réutiliser, pas un objectif à redémontrer.

**Priorité immédiate : auditer le couplage avant d'entreprendre quatre preuves par cas.** Les quatre transitions constituent les quatre types d'arêtes entre deux états, avec composition seulement lorsque les extrémités correspondent. Ce ne sont pas quatre transformations géométriques déjà définies sur les Tours. Les maintiens 1→1 et 5→5 sont deux types différents malgré leur même classe d'écart. Pour un type fixé, la magnitude k, les positions, les contacts et les poids restent des données à conserver.

La préservation sur les passages dont le départ est ON suffit à la stratégie inductive ; demander d'abord la conservation de β sur tout couple quelconque serait inutilement plus fort. Le critère géométrique général peut néanmoins être réutilisé pour chaque passage visé.

### 14.2 Vérification des signatures et obstacle déjà documenté dans le code

Sources relues sur main, au point de départ `2053b1f9b40c203857e710603fbb22b38216804e` :

| Source / théorème | Ce qu'il fournit réellement | Limite pour la nouvelle voie |
|---|---|---|
| `SuccessionInvariants.energyRatio_eq` (namespace Lean `RHV6Fresh`) | Pour deux `TrueZero` e,l et q>0 : rapport des normes de `zeroTerm` = q^(β_l−β_e) × norme(ρ_e)/norme(ρ_l) | Une identité, aucune conservation de β imposée |
| `energyRatio_const_iff` | Constance du rapport pour tous q₁,q₂>0 si et seulement si β_e=β_l | La constance est exactement la conclusion géométrique recherchée, pas une prémisse indépendante acquise |
| `passage_trichotomy_ABC` | Hausse de hauteur avec β égal, hausse avec β différent, ou même hauteur avec hausse de β | Une hausse de hauteur ne prouve pas un passage ON→ON |
| `passage_raccords` | Sous positivité des deux hauteurs, occurrence du membre suivant = premier au rang source+1 | Raccord d'indices et d'occurrences, pas une identité de rapport énergétique |
| `TransitionRigidity.lean` : `event_gap_eq`, `passage_event_raccord` | Décomposition classe/magnitude et composition authentique des événements | Ne fournissent pas une action spectrale déterminée par la classe |
| `reading_transition_radial_blind` | Deux Tours lisent la même transition au même indice : preuve `rfl` | La lecture du symbole seule est indépendante de β par définition |
| `rupture_keeps_transition_rigidity` | Sous β_arrivée≤1/2 et les hypothèses de passage/hauteur, les raccords et transitions restent compatibles, avec décalage de lecture contrôlé | Ces tests ne suffisent pas à détecter une rupture ; le théorème ne construit pas pour autant un véritable zéro OFF |
| `onLine_beta_eq_previous` | Conservation de β sous raccord, passage antérieur vertical, départ ON, et `hDom` universelle sur `pairAmplitude` | Ne pas réutiliser comme préservation inconditionnelle : la domination reste une hypothèse de fermeture |

Les noms qualifiés des théorèmes de cette table sont dans `RHV6Fresh`, les noms de fichiers ne sont pas des sous-namespaces. `occurrence_eq_primeAtRank` dans `Voyage/Progression.lean` passe par `occurrence_eq_canonicalAnchor` et le rang source. Luna doit distinguer ce raccord exact d'une loi analytique supplémentaire sur l'amplitude. Aucune critique de ce raccord ne justifie sa suppression.

**Correction de priorité imposée par cette lecture :** ne pas demander de déduire β de la seule transition lue. Le code établit déjà son indépendance radiale. Rechercher une information géométrique ou arithmétique supplémentaire qui ne se réduise pas à cette lecture. Le nouveau texte identifie justement cette flèche manquante, mais n'en fournit pas encore la preuve.

### 14.3 Réduction concrète : un défaut de dilatation, sans échantillonnage

Posons R_e,l(x)=`energyRatio e l x`. Les normes des zéros sont strictement positives. L'identité existante donne, pour x>0 et λ>0 :

\[
\frac{R_{e,l}(\lambda x)}{R_{e,l}(x)}=\lambda^{\beta_l-\beta_e}.
\]

Pour λ>1, l'égalité exacte R(λx)=R(x) à une échelle x>0 implique donc β_l=β_e ; réciproquement β_l=β_e donne cette égalité à toutes les échelles. La preuve actuelle de `energyRatio_const_iff` utilise déjà les valeurs 2 et 4 pour cette étape algébrique. Ce ne sont ni des fenêtres premières ni des mesures : une identité exacte de puissances est injective en son exposant. Une égalité numérique approchée ne suffirait pas.

**Sous-but réduit pour Luna :** rechercher une identité arithmétique authentique qui force ce défaut de dilatation à être nul sur un passage ON. Cela évite de demander d'emblée une famille entière d'égalités. Mais ce défaut nul reste équivalent à Δβ=0 sur le passage : le seul fait de le nommer n'apporte aucune preuve nouvelle.

Conserver la distinction des signaux : ce rapport est celui des normes du `zeroTerm` exact, pas celui de la somme collective, d'un cosinus signé, du reste lissé ou de son carré. Le nom « énergétique » ne permet pas de supprimer des termes croisés ni de remplacer les normes par une énergie physique.

### 14.4 Construire une relation de transport avant de supposer une transformation

1. Partir d'un `TZeroPassage` authentique avec ses deux membres, les hauteurs positives et son événement source ; extraire sa classe parmi les quatre transitions existantes. Réutiliser `PrimeTransition`, `memberEvent` et `passage_event_raccord`.
2. Conserver les données supplémentaires : premiers exacts, magnitude k, poids logarithmiques, indices dérivés de cellule, contacts et contraintes de raccord effectivement prouvées. Aucun paramètre indépendant artificiel de Tour.
3. Définir d'abord une **relation** de transport sur ces données. Ne la transformer en application T_g que si l'unicité pertinente est démontrée. Plusieurs occurrences de g ne sont pas un même transport géométrique.
4. Énoncer la loi candidate en quantifiant sur tous les passages authentiques portant g, et non sur un représentant choisi par classe. Une preuve indépendante doit relier les données arithmétiques à la norme ou au défaut de dilatation du même passage.
5. Tester si chaque hypothèse nouvelle distingue réellement les configurations radiales. Les identités de contacts issues des paramètres du zéro ne deviennent pas, par inversion, des contraintes premières indépendantes.
6. Si le candidat n'utilise que les classes, leur alternance et le partage du premier, revenir à `reading_transition_radial_blind` et `rupture_keeps_transition_rigidity`. Expliquer précisément la donnée manquante avant tout nouveau TDD terminal.

Livrable minimal : un tableau « donnée authentique → théorème disponible → contrainte géométrique obtenue → premier terme non contrôlé ». Une preuve abstraite « quatre générateurs préservent donc leurs compositions préservent » n'est qu'un raccord logique tant que les quatre préservations n'ont pas de preuve arithmétique.

### 14.5 Composition : ne pas confondre retour, conservation et couverture

Les rapports vérifient par annulation des facteurs positifs : R_e,h(x)=R_e,l(x)R_l,h(x). Les déplacements β_h−β_e sont additifs. Cette identité est valable sans stabilité ; elle montre exactement ce qu'il faut contrôler à chaque étape.

Un retour grammatical 1→5→1 n'impose pas le retour du paramètre spectral. Même si une loi prouvait la conservation de β après deux passages, elle laisserait ouverte une déviation au membre intermédiaire. Exemple algébrique abstrait : déplacements d puis −d, produit des facteurs de dilatation égal à 1, chacun non trivial. Ce n'est pas une constellation authentique de zêta ; c'est le test logique qui interdit de conclure une préservation pas à pas depuis une seule conservation de cycle. Les longs maintiens doivent également être couverts.

Avant de conclure par récurrence, Luna doit identifier et vérifier :

- l'ancre ON déjà démontrée, avec ses véritables dépendances ; conserver sa preuve existante et distinguer toute nouvelle explication recherchée ;
- l'existence des successeurs nécessaires et le domaine exact de la chaîne ;
- l'accessibilité de chaque membre visé depuis l'ancre en un nombre fini de passages, sans supposer ON pour établir cette accessibilité ;
- le traitement des premiers 2 et 3, exclus de l'alphabet modulo 6, et des éventuels premiers passages correspondants ;
- les fibres à même hauteur, l'ordre entre membres, les conventions de multiplicité et le passage des zéros supérieurs à tous les zéros non triviaux par les résultats appropriés.

Une chaîne infinie de membres ON ne suffit pas si sa couverture de tous les zéros n'est pas démontrée. Une récurrence universelle bien fondée, avec couverture, est une preuve globale et n'est pas une observation de préfixe fini.

### 14.6 Ordre d'exécution et articulation avec les pistes conservées

**P0 — Audit court, prioritaire.** Réutiliser les signatures de la section 14.2 ; rechercher les lemmes exacts de couverture ; vérifier les axiomes à la prochaine itération Lean. Consigner chaque hypothèse, particulièrement `hDom` et les hypothèses d'ordre/hauteur.

**P1 — Raccords génériques peu risqués.** Formaliser, seulement s'ils manquent, le défaut de dilatation et la composition des rapports. Ils servent à préciser la cible ; ne pas les publier comme une nouvelle contrainte issue des premiers. Éviter de dupliquer `energyRatio_const_iff`.

**P2 — Recherche véritable de préservation.** Examiner, dans cet ordre : une identité de masse/position du même passage issue des décompositions de la section 13 ; un raccord de contacts indépendamment imposé par les premiers ; une loi de composition enrichie conservant le défaut de dilatation avec contrôle des étapes intermédiaires. Pour chaque tentative, écrire la formule indépendante avant de demander la conservation de β. Aucun succès n'est présumé.

**P3 — Choix fondé sur les résultats.** Si une préservation arithmétique apparaît, traiter les quatre classes sans perte de k ni des bordures, puis composer avec la couverture. Si seuls les symboles et les raccords d'indices sont disponibles, consigner l'obstruction et poursuivre prioritairement l'aire des excursions et les identités de diviseurs de la section 13. Ne pas interrompre cette voie quantitative au profit d'une reformulation du même verrou.

**P4 — Contrôle de circularité.** Tester si la proposition obtenue, avec l'ancre et la couverture établies, équivaut à RH. Cette équivalence n'interdit pas de chercher une preuve indépendante ; elle interdit de présenter la proposition comme acquise parce qu'elle porte le nom de rigidité. Aucune domination universelle, aucun budget collectif équivalent à ON, aucune indépendance d'échelle de l'amplitude ne doit entrer subrepticement comme hypothèse.

Un TDD conditionnel de composition peut servir de vérification d'interface, mais ne constitue pas le livrable scientifique. La réussite recherchée reste une nouvelle loi prouvée depuis l'arithmétique authentique. L'obstacle identifié aujourd'hui est le couplage entre cette arithmétique et le défaut de dilatation, pas l'algèbre de composition des quatre symboles.

### 14.7 Statut de cet ajout

Ajout documentaire uniquement : signatures et preuves citées relues dans les sources, aucun nouveau théorème Lean compilé ni build global exécuté dans cette itération. Aucun verdict nouveau de fermeture de RH. Toutes les sections précédentes sont conservées intégralement. La priorité proposée vise à éviter une recherche déjà bloquée par l'indépendance radiale de la lecture des transitions, tout en conservant la possibilité d'un couplage enrichi véritable.

## 15. Ajout — phase absolue, courbe ON corrigée et transport des positions dans les cellules

### 15.1 Verdict sur le nouveau texte et correction indispensable

Le texte apporte une réduction utile : la portée d'un passage dépend de la hauteur et de l'écart logarithmique, mais ne lit pas la phase absolue. Conserver intégralement les voies des sections précédentes ; ajouter cette recherche au volet géométrique, sans remplacer le volet arithmétique. Il ne s'agit pas encore d'une nouvelle borne ni d'une fermeture.

**Correction du texte soumis.** Dans les conventions `φ = arctan(T/β)`, `u = φ/T`, `v = π/T`, avec `T > 0` et `β > 0`, la courbe ON est

\[
F(v)=\frac v\pi\arctan\left(\frac{2\pi}{v}\right),\qquad v>0.
\]

L'expression proposée avec `π/(2v)` correspond à **β = 2**, et non à β = 1/2. Ne pas la recopier dans un TDD. En effet `T/β = 2T` sur ON. Les égalités et équivalences utilisant F dans le texte doivent employer cette correction. L'historique du plan reste inchangé ; cette section consigne la contradiction algébrique identifiée.

Dans la branche canonique, `0 < u < v/2` et

\[
\log C_j=u+jv,\qquad T=\pi/v,\qquad
\beta=\frac{\pi/v}{\tan(\pi u/v)}.
\]

Par injectivité de l'arctangente, `D = u − F(v)` est nul exactement lorsque β = 1/2. Une réindexation des contacts change l'interception apparente de `jv` : ne pas confondre cette interception avec le u canonique. Les indices restent dérivés des contacts, jamais des paramètres libres ajoutés à une Tour.

### 15.2 Audit du raccord existant : ce qu'il dit et ce qu'il ne dit pas

Sources relues pour cet ajout, sous `RHV6Fresh/Terminal/` :

| Source / théorème | Hypothèses et conclusion réellement utiles | Limite |
|---|---|---|
| `TwoClocks.lean`, `passage_span_eq_log_occurrences` | Passage authentique, hauteurs des deux membres positives ; portée du membre précédent à son rang source égale à `T_E/π · log(Occ(L)/Occ(E))` | La preuve utilise le successeur d'occurrence et l'ancre canonique ; elle ne transporte pas la phase et ne fournit pas une nouvelle contrainte analytique issue de la formule explicite |
| `TangentialInversion.lean`, `inversion_height`, `inversion_radial` | Reconstruction depuis les contacts propres d'un membre | Les contacts calculés depuis le membre ne constituent pas une observation arithmétique indépendante |
| `TangentialInversion.lean`, `every_real_in_unique_cell` | Pour toute β réelle, T positif et q positif, il existe une unique cellule qui contient q | L'existence ou l'unicité de la cellule ne sélectionne donc pas β |
| `TangentialInversion.lean`, `contact_eq_iff_phase`, `contact_radial_formula` | L'égalité d'un contact avec q permet de lire la phase, puis β avec β positif | L'égalité contact = premier doit être démontrée, jamais déduite du seul encadrement |
| `GeometricEnergyRaccord.lean`, `prime_raccord_has_unique_tower_cell` | Pour un vrai membre et q positif, encadrement `C_j < q ≤ C_{j+1}` | Ce résultat ne donne ni contact commun à deux Tours ni égalité de leurs amplitudes |

L'identité mixte `r = log(1 + (6k + 3a² + a)/p)` est accessible en combinant la décomposition des écarts et la succession, lorsque la première occurrence est supérieure à 3. Son statut nouveau est une substitution exacte ; elle ne démontre pas que les seules données premières déterminent le zéro attaché au rang. Ne pas attribuer au symbole `M^Z=M` davantage que la signature effectivement utilisée.

Dire « seulement deux degrés de liberté » est trop fort : `(a,k)` code l'écart une fois l'état et la position initiale fixés, mais ne caractérise pas la primalité, la consécutivité, les poids ni les paramètres spectraux. Les quatre transitions restent exhaustives pour les résidus, pas pour les contraintes sur les vrais premiers.

### 15.3 Nouvelle réduction exacte : conserver la position relative dans la cellule

Pour une Tour `(u,v)` et un réel positif q, définir son indice de cellule j par la convention existante `C_j < q ≤ C_{j+1}` et sa position relative

\[
\eta(q)=\frac{\log q-u}{v}-j,\qquad 0<\eta(q)\le1.
\]

On obtient l'identité

\[
\log q=u+v(j+\eta(q)).
\]

Ce n'est pas une nouvelle liberté de la Tour : j et η sont calculés depuis la Tour et q. Pour deux occurrences p et p' **dans la même Tour**, elle donne

\[
\frac{\log(p'/p)}{v}=j(p')-j(p)+\eta(p')-\eta(p).
\]

La portée s'identifie ainsi exactement à un déplacement entier de cellule plus un déplacement de position relative. Cette formule explique pourquoi une lecture des seuls indices ou de la seule portée perd de l'information de phase. Elle ne crée pas cette information depuis l'arithmétique.

Au même raccord positif q, lu par deux Tours E et L :

\[
u_L-u_E=v_E(j_E+\eta_E)-v_L(j_L+\eta_L).
\]

Donc le défaut de transport recherché s'écrit exactement

\[
D_L-D_E=v_E(j_E+\eta_E)-v_L(j_L+\eta_L)
             -\bigl(F(v_L)-F(v_E)\bigr).
\]

**Cible plus précise pour Luna :** identifier une loi indépendante sur les positions relatives η des deux lectures au raccord authentique, couplée aux indices et aux hauteurs. L'encadrement `0<η≤1` seul n'est pas cette loi. Définir η à partir de β puis postuler l'égalité ci-dessus avec membre gauche nul serait circulaire.

### 15.4 Éviter une fausse rigidité à grande hauteur : normaliser le défaut

À T fixé, une différentiation élémentaire de `u(β,T)=arctan(T/β)/T` donne

\[
\partial_\beta u=-\frac1{T^2+\beta^2}.
\]

Pour `0<β<1`, le défaut corrigé possède l'expression exacte

\[
D(\beta,T)=-\int_{1/2}^{\beta}\frac{dt}{T^2+t^2}.
\]

Par conséquent,

\[
\frac{|\beta-1/2|}{T^2+1}\le |D(\beta,T)|
\le\frac{|\beta-1/2|}{T^2}.
\]

Ainsi D devient petit à grande hauteur même si β reste éloigné de 1/2. Une observation, ou même une preuve, de `D → 0` ne prouve pas ON. Employer aussi le défaut normalisé `J=T²D`, qui vérifie

\[
\frac{T^2}{T^2+1}|\beta-1/2|\le |J|\le |\beta-1/2|.
\]

Ces déductions sont mathématiques sur la branche indiquée, **pas de nouveaux théorèmes Lean compilés dans cette itération**. Elles fournissent des tests symboliques prioritaires. Même `J → 0` ne supprimerait pas d'éventuelles déviations à hauteur finie ; une fermeture exige l'égalité exacte à chaque membre ou une autre implication globale démontrée.

### 15.5 Quatre investigations supplémentaires, classées par utilité immédiate

**A — Audit de la position relative, priorité géométrique.** Dériver les deux identités de cellule précédentes depuis les définitions existantes ; inventorier tous les théorèmes où un même premier est lu dans deux Tours. Pour chacun, indiquer s'il fournit une égalité entre η, seulement un encadrement ou une identité vraie pour toute β. Chercher une relation provenant des seuls événements premiers et des poids authentiques. Critère d'arrêt de la sous-tentative : si j et η ne sont que recalculés depuis chaque zéro, aucune sélection de β n'a été obtenue. Passer alors à B et au programme arithmétique, sans multiplier des TDD équivalents à ON.

**B — Contraintes de phase par une observable collective exacte.** Chercher dans la reconstruction complète une observable arithmétique qui fixe une phase absolue, puis un théorème d'isolement qui la transfère au membre considéré. Il faut conserver le complément spectral infini, les poids, les corrections et toutes les hypothèses d'isolement. La localisation de pôles par Mellin déjà disponible ne donne pas automatiquement l'égalité de phases voulue. Livrable attendu : formule d'une observable calculée sans paramètres du zéro, relation exacte au spectre, et résidu explicitement contrôlé. Si le résidu exige la borne critique, consigner la circularité et poursuivre la voie des excursions/diviseurs.

**C — Composition avec résidu explicite, puis propagation de défaut nul.** Essayer de dériver une loi du type `J_L = A · J_E + R`, où A et R sont donnés indépendamment par des données authentiques et non choisis après calcul de J_L. La fermeture depuis ON demande `R=0` à chaque étape, ou une inégalité homogène `|J_L| ≤ A |J_E|` avec A fini et non négatif. Une simple contraction avec erreur additive non nulle ne conserve pas exactement ON. Une loi de cycle ne suffit pas aux étapes intermédiaires : réutiliser l'audit de couverture de la section 14. Les compensations G1 contrôlent un résidu orienté, pas nécessairement son annulation ni le canal commun.

**D — Phase miroir comme test de sélection supplémentaire.** À même hauteur, les miroirs ont même v et même portée sur un même intervalle, mais des phases différentes lorsque β diffère de 1/2. Réutiliser `mirror_phase_gap_eq_arctan` et les résultats de lecture radiale aveugle. Chercher si une observable arithmétique indépendante sélectionne une seule phase admissible à cette hauteur. Ne jamais supposer cette unicité : elle exclurait déjà la paire miroir. Si une sélection est réellement démontrée pour les deux membres, la symétrie fournirait la contradiction ; sinon le résultat reste un diagnostic précis de l'information absente. L'existence d'une cellule unique pour chaque Tour n'est pas l'unicité de la Tour.

Ces quatre recherches sont coordonnées avec les excursions, les moments d'aire et les identités de diviseurs de la section 13. Elles ne les remplacent pas. La route arithmétique conserve sa priorité scientifique dès qu'une recherche géométrique ne produit que des identités vraies pour toute β. Aucune estimation de probabilité de fermeture n'est disponible ; le classement vise les obligations vérifiables et l'élimination rapide des raisonnements circulaires.

### 15.6 Protocole autonome de preuve et de réfutation

1. Corriger F avant toute implémentation ; tester symboliquement la substitution β = 1/2 et celle β = 2. Fixer T positif, la branche canonique, les conversions de types et les indices de contacts.
2. Réutiliser l'inversion existante ; ne formaliser que les interfaces manquantes : courbe corrigée, position relative, défaut normalisé et leurs relations exactes. Vérifier signatures et axiomes après compilation.
3. Construire un contre-modèle de suffisance des équations de portée : mêmes premiers p,p', même T, deux β positifs distincts, mêmes r et portée, mais u différents. C'est un modèle de Tours paramétrées, pas deux zéros authentiques construits. L'encadrement en cellule existe pour les deux par `every_real_in_unique_cell`.
4. Exiger de toute nouvelle règle qu'elle distingue ce contre-modèle par une hypothèse déjà démontrée pour les premiers authentiques, sans introduire ON, la constance du rapport énergétique ou D = 0 sous un autre nom.
5. Pour chaque candidat A–D, renseigner : données indépendantes ; équation proposée ; hypothèses réellement prouvées ; résidu ; contre-modèle ; effet sur J ; lien éventuel avec le reste commun ; statut de circularité. Une décomposition où le « raccord résiduel » est simplement défini comme tout ce qui manque n'est pas une avancée sans nouvelle contrainte sur ce résidu.
6. Si une propagation exacte est obtenue, vérifier ancre, passages à même hauteur, multiplicités et couverture exhaustive avant l'induction. Si une inégalité arithmétique est obtenue, transporter ses exposants vers le reste lissé selon les normalisations de la section 12. Dans les deux cas seulement, invoquer la chaîne terminale existante et contrôler l'absence de `sorryAx`.

**Statut de cette livraison :** enrichissement documentaire, sources Lean relues, conservation intégrale du plan précédent. Aucune nouvelle compilation Lean ni exécution du build global ; aucune nouvelle fermeture revendiquée. Le gain est une correction nécessaire de la courbe, une localisation du degré de liberté dans la position relative et un garde-fou quantitatif contre la fausse disparition du défaut à grande hauteur.


## 16. Priorité nouvelle — ROOT CAUSES de la fréquence, budget de place et rigidité ON (audit Astra + demande du 23 octobre)

### 16.1 Ne plus confondre constat, mécanisme et nécessité

Conserver intégralement les sections 1–15. Pour CHAQUE résultat invoqué, produire une fiche : (a) constat exact et domaine ; (b) identité qui l'explique ; (c) contrainte indépendante issue des premiers et du méta-pattern ; (d) nécessité prouvée, ou manque précis ; (e) contre-modèle de suffisance ; (f) Lean, axiomes et dépendances. Interdire de baptiser « cause » une réécriture définitionnelle ou une implication équivalente à RH. Construire un registre ROOT_CAUSE_LEDGER.md exhaustif et hiérarchisé, sans prétendre que toutes les centaines d'assertions sont déjà causales.

### 16.2 Root cause de la croissance de fréquence : question mathématique PRIORITAIRE

Distinguer T_n croissant (fréquence des modes en log x), l'espacement des contacts v_n=π/T_n décroissant, et la croissance des nombres premiers p_n ; ce sont des grandeurs différentes. Recenser les preuves existantes de T_L>T_E : passage_height_le, VerticalPassage, TwoClocks, GeneratedFrequency, OccupiedFrequency, CascadeContinuation, TowerTwoSidedRoom, StableTowerSignals, GrammaticalRaccordJump, AuthenticPassageProfile et tous les théorèmes de progression. Pour chacun, vérifier si la stricte croissance est conséquence d'un ordre définitionnel, d'une hypothèse VerticalPassage, ou d'une contrainte première indépendante. Ne pas prétendre que T augmente strictement pour chaque membre : les fibres à même hauteur et les passages horizontaux sont documentés ; distinguer les membres, les hauteurs distinctes et les passages verticaux.

Chercher un théorème qui explique POURQUOI les écarts authentiques et la reconstruction du canal commun imposent une nouvelle hauteur strictement plus grande, et POURQUOI sa croissance ne peut être arbitrairement rapide. Écrire des contraintes nécessaires ET suffisantes, avec indices et quantificateurs, sans supposer de budget de place. La seule infinitude des zéros n'impose aucune borne supérieure sur les sauts T_{n+1}-T_n ; produire ce contre-modèle abstrait et tester ce que les vrais raccords ajoutent.

Point de départ exact : r_n=log(p_{n+1}/p_n)=log(1+(6k_n+3a_n²+a_n)/p_n), v_n=π/T_n, portée S_n=r_n/v_n. Les contacts propres sont log C_j=u_n+jv_n, u_n=arctan(T_n/β_n)/T_n. Distinguer identité de portée et cause de T. Pour une fenêtre logarithmique d'amplitude r_n, étudier exactement combien de cellules elle traverse : Δj+Δη=r_n/v_n. Déterminer si la grammaire, le méta-pattern, la succession et les masses imposent un nombre d'incidences, une alternance, une exclusion de collisions ou une borne de remplissage INDÉPENDANTE des paramètres du zéro. Une borne sur la « place disponible » doit être démontrée depuis les événements premiers, non choisie a posteriori.

Développer les inégalités de compatibilité bilatérale pour une hauteur suivante T_L : croissance T_L>T_E, contrainte de place T_L≤U_n ou d'espacement v_L≥b_n SI et seulement SI un véritable théorème arithmétique donne b_n>0. Examiner aussi des contraintes inférieures éventuelles. Vérifier la faisabilité simultanée de tous les pas, et la compatibilité à l'infini : des bornes locales non vides ne prouvent pas à elles seules une chaîne infinie. Une relation du type T_{n+1}≤π/b_n n'est qu'une implication conditionnelle tant que b_n n'est pas construit indépendamment.

### 16.3 Ajouter l'analyse Astra : conservation du point fixe miroir

La cible MINIMALE n'est pas D_L=D_E pour tous états mais D_E=0 ⇒ D_L=0, ou |J_L|≤A|J_E| avec A fini non négatif prouvé indépendamment. Dans TDD_ONPhaseTransport, onDefect_eq_zero_iff est une caractérisation, onDefect_transport_sub un télescopage, normalizedDefect_eq une normalisation, phase_span_independent_of_beta une réflexivité : aucune n'élimine un degré de liberté authentique. L'absence de mécanisme identifié ne prouve pas l'absence de vecteur de changement : démontrer l'exhaustivité.

Tester le schéma abstrait suivant, sans le supposer instancié : relation admissible P(e,l), miroir M ; équivariance P(e,l)⇒P(M(e),M(l)) ; détermination de la sortie à données arithmétiques pertinentes identiques ; entrée fixe M(e)=e ⇒ sortie fixe M(l)=l. Formaliser le lemme abstrait puis AUDITER l'instanciation réelle. Vérifier si le miroir préserve le rang, l'ordre, l'occurrence, la hauteur, le membre suivant, les contacts et les données de raccord. Le miroir peut échanger des membres à même hauteur ; une fibre stable par miroir n'est pas une sortie unique. Ne pas affirmer une équivariance ou une unicité non démontrée, et ne pas introduire une unicité déjà équivalente à RH.

L'ancre ON, la couverture de tous les membres, les fibres et les multiplicités restent des obligations indépendantes. Le miroir ON est un point fixe, pas une annulation automatique de contribution spectrale.

### 16.4 Combinaison causale, sans abandonner les voies précédentes

Relier les quatre mécanismes dans UN MÊME diagramme de preuve : (1) transitions authentiques et méta-pattern infini ; (2) budgets d'écarts, masses et aires d'excursions ; (3) nécessité et modération de la croissance des hauteurs ; (4) phase absolue/positions η, défaut normalisé J et éventuelle détermination miroir. Rechercher une loi indépendante qui rende impossible tout changement d'un état ON engagé. Les identités de cellules recalculées depuis β ne sont pas une cause arithmétique. Conserver P0–P5, G1–G3, redistribution, canal commun, diviseurs et compensation_closure_verdict comme contrôles et routes complémentaires.

### 16.5 Livrables et ordre d'exécution

A. ROOT_CAUSE_LEDGER.md : inventaire des constats, priorité aux théorèmes de fréquence et de place, avec dépendances réelles et root causes ou obligations ouvertes.
B. FREQUENCY_NECESSITY_AUDIT.md : distinction croissance définitionnelle/arithmétique, conditions de place, bornes bilatérales, contre-modèles, chaîne infinie.
C. MIRROR_TRANSPORT_AUDIT.md : équivariance, détermination, ordre/fibres, preuve abstraite et instanciation réelle.
D. Nouveaux TDD Lean seulement pour les résultats mathématiques indépendants ; ne pas dupliquer les caractérisations ON.
E. Comparaison explicite des buts AVANT/APRÈS, nombre de prémisses réellement éliminées, meilleur exposant du reste, résultats de compilation, axiomes, hash du commit.

Faire exécuter lake env lean sur les TDD puis lake build RHV6Fresh ; ne pas confondre échec terminal historique et nouveaux échecs. Le dernier audit publié signale DemonstrationChain.lean:854:39, authentic_engaged_cascade_forbids_insertion, but False, et dépendance sorryAx des fermetures historiques : revérifier sur le HEAD courant avant toute annonce. Aucun reset, aucun effacement, push direct main sans force après validation.

### 16.6 Critère de progrès

Un résultat compte comme ROOT CAUSE seulement si une contrainte indépendante, issue des premiers authentiques ou d'une structure analytique démontrée, rend la croissance nécessaire, la borne de place nécessaire, ou la conservation ON nécessaire. Une identité, une classification ou une implication conditionnelle ne suffit pas. Si un mécanisme reste ouvert, isoler la plus petite donnée libre et poursuivre en parallèle les voies arithmétiques et géométriques. Aucun résultat de RH n'est revendiqué par cet ajout documentaire.

## 17. Ajout — nécessité des fréquences depuis les premiers, test miroir exécuté

Ce complément conserve les sections 1–16 et intègre la précision de l'auteur : rechercher le **besoin obligatoire d'une nouvelle fréquence depuis les premiers**, avant de chercher une croissance de hauteur dans un ordre.

Lire les nouveaux livrables :

- [Registre causal ciblé](ROOT_CAUSE_LEDGER.md).
- [Nécessité des fréquences](FREQUENCY_NECESSITY_AUDIT.md).
- [Audit du transport miroir](MIRROR_TRANSPORT_AUDIT.md).
- [Exécution autonome détaillée pour Luna](LUNA_ROOT_CAUSE_EXECUTION_20261023.md).

Résultat compilé dans `TDD_ArithmeticFrequencyNecessity.lean` : pour tout seuil réel B, il existe une fréquence T>B nécessaire dans toute représentation arithmétique admissible. La preuve combine l'obstruction arithmétique à un support fini déjà démontrée dans `explicitIndex_infinite`, la finitude en hauteur bornée et l'unicité de la reconstruction. Elle ne suppose pas RH. C'est un raccord des acquis, pas une nouvelle borne sur le reste.

Ce résultat établit un besoin global de renouvellement, pas la stricte augmentation à chaque passage. La prochaine cible est l'information arithmétique qui interdit de satisfaire une demande par un autre point à fréquence déjà présente. Ne pas assimiler premier suivant et création temporelle d'un mode : la reconstruction est collective sur tout le spectre.

Résultat compilé dans `TDD_RootCauseMirrorTransport.lean` : le schéma point fixe + équivariance + détermination est valide. Mais, pour un successeur canonique depuis ON, l'admissibilité du passage réfléchi est exactement équivalente à ON de l'arrivée. L'unicité est déjà disponible ; la réflexion renverse l'ordre radial dans une fibre à même hauteur. **Ne pas réintroduire cette admissibilité comme cause indépendante.**

La cible minimale reste la conservation du lieu J=0. Conserver en parallèle les aires d'excursions, les diviseurs et le contrôle du canal commun. Les nouvelles bornes de cellule ne deviennent des contraintes sur la fréquence qu'avec un budget d'incidences fourni indépendamment par les premiers.

Validation de cette itération : six nouveaux lemmes dans deux TDD ; axiomes standard seulement, et aucun axiome pour le lemme abstrait. Build global toujours en échec sur `DemonstrationChain.lean:854:39`, avec `sorryAx` dans les conclusions terminales historiques. Zéro prémisse terminale éliminée, aucune preuve de conservation ON nouvelle, exposant indépendant du reste inchangé. Les journaux et commandes sont publiés dans `root_cause_validation/`.

## 18. Extension — audit causal exhaustif et protocole Premiers → Zéros

Cette section complète §§1–17 sans les remplacer. Elle impose la direction causale stricte : données arithmétiques des premiers, contrainte indépendante, transport analytique, puis degré de liberté spectral effectivement éliminé.

La matrice maîtresse est [ROOT_CAUSE_MASTER_MATRIX.md](ROOT_CAUSE_MASTER_MATRIX.md). Le protocole autonome d'exécution est [LUNA_CAUSAL_DISCOVERY_PROTOCOL_20261023.md](LUNA_CAUSAL_DISCOVERY_PROTOCOL_20261023.md). La matrice couvre les mécanismes prioritaires et doit être étendue déclaration par déclaration avant toute prétention d'exhaustivité sur l'ensemble de la bibliothèque.

La distinction centrale est désormais explicite : `arithmetic_frequencies_unbounded` démontre un renouvellement spectral global imposé par le reste des premiers ; il ne démontre ni une création à chaque événement, ni un ordre strict des hauteurs, ni la modération des sauts. De même, une portée de cellule démontre une relation exacte avec une Tour déjà donnée ; elle ne fournit pas le budget indépendant d'incidences nécessaire pour sélectionner une fréquence.

Les investigations sont ordonnées ainsi : (1) éliminer la classe des supports finis et bandes bornées, puis traiter la difficulté distincte des nouvelles contraintes locales ; (2) rechercher un budget d'incidences défini avant la Tour ; (3) compléter G1–G3 par une contrainte du canal commun via excursions, masses, moments et diviseurs ; (4) seulement alors instancier le schéma miroir point fixe + équivariance + sortie unique vers `J_E=0 → J_L=0`. Toute tentative qui s'arrête au transport C, ou qui réintroduit une condition équivalente à RH, reste classée comme obligation ouverte.

## 19. Priorité corrective — les quatre transitions authentiques au cœur de la stabilité globale

Ajout du 24 octobre 2026, sans retrait des sections 1–18. La priorité d'exécution devient la composition obligatoire des quatre transitions avec leurs écarts, poids, séjours, excursions, familles et méta-patterns. Les routes arithmétiques et analytiques antérieures sont conservées comme moyens de démontrer leur stabilité globale.

Lire intégralement [FOUR_TRANSITION_GLOBAL_STABILITY_PRIORITY_20261024.md](FOUR_TRANSITION_GLOBAL_STABILITY_PRIORITY_20261024.md) et exécuter [LUNA_FOUR_TRANSITION_GLOBAL_STABILITY_EXECUTION_20261024.md](LUNA_FOUR_TRANSITION_GLOBAL_STABILITY_EXECUTION_20261024.md). Ils complètent aussi le cadrage `ASTRA_GLOBAL_STABILITY_WORKPACKETS_20261024.md` et ses travaux R1–R4.

Premier raccord recherché : le bilan pondéré exact aux deux états, obtenu par sommation par parties, puis la redistribution exacte des poids `log(p)(X−p)` sur les écarts authentiques. Explorer toutes les compositions au moyen d'une caractérisation universelle des chemins, sans remplacer leur enchaînement par quatre événements indépendants. Parmi seize couples formels, huit sont composables ; cela ne présume pas leur réalisation arithmétique avec des répétitions arbitraires.

Conserver explicitement l'étude de l'oscillation : le compteur de changements donne une représentation trigonométrique exacte des états, mais une loi de fréquence dans la position ou sa coordonnée logarithmique reste à établir. Les masses et moments des séjours, les aires d'excursions, les identités de diviseurs et les termes croisés de l'énergie doivent rechercher ce couplage quantitatif.

La fermeture de l'alphabet et la stabilité orientée ne sont pas abandonnées comme de simples constats : elles sont les acquis structuraux de départ. Leur transport vers une borne du défaut complet, puis la conservation ON, est la nouvelle preuve attendue. Aucun contre-modèle abstrait ne réfute à lui seul une stabilité propre aux premiers authentiques ; il sert à localiser la propriété authentique manquante. Aucun énoncé de stabilité globale ne doit toutefois être admis sur la seule cardinalité de l'alphabet.

Cet ajout documentaire n'annonce ni nouveau théorème Lean compilé, ni gain d'exposant, ni fermeture terminale. Il ne lance aucun processus autonome.
