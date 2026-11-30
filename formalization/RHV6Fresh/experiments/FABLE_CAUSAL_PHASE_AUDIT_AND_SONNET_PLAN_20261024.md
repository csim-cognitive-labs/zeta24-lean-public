# FABLE — AUDIT CAUSAL, EXPÉRIENCES LÉGÈRES ET PLAN SONNET
Date : 2026-10-24. Dépôt csim-cognitive-labs/neuro-symbolic-consensus, branche main, dossier formalization/RHV6Fresh/experiments.

## MISSION ET RÈGLES NON NÉGOCIABLES
Tu es Fable, auditeur et concepteur mathématique. Tu ne lances PAS Sonnet et ne modifies PAS la chaîne terminale RH. Tu livres un audit fondé sur les preuves réellement lues, de nouvelles hypothèses falsifiables, des scripts courts et des résultats reproductibles, puis un plan hiérarchisé pour Sonnet à valider par l'utilisateur. Ne pas transformer les identités en lois causales; ne pas présenter RH comme démontrée. Préserver R1–R4, A–Z, la grammaire canonique, KVM8 et l'architecture Lean; pas de reset, force-push, suppression ni prémisse RH-equivalente ajoutée. Travail append-only, commit/push main seulement pour livrables contrôlés.

## SOURCES À LIRE AVANT DE CONCLURE
1. CAUSAL_PHASE_TRANSITION_FINDINGS_20261024.md
2. causal_phase_transition_scan_20261024.py
3. LUNA_ADVANCED_CAUSAL_EXECUTION_20261024.md
4. GRAMMAR_STABILITY_ADVANCED_CAUSAL_AUDIT_20261024.md
5. GRAMMAR_DIRICHLET_ANALYTIC_STABILITY.md
6. GRAMMAR_DWELL_CAUSALITY_THEOREMS.md
7. GRAMMAR_EXCURSION_MASS_COMPENSATION.md
8. GRAMMAR_COMMON_CHANNEL_COUPLING.md
9. GRAMMAR_RADIAL_ON_CONSERVATION.md
10. ON_REGIME_INFINITE_CAUSALITY_RESULTS.md
11. FOUR_TRANSITION_GLOBAL_STABILITY_RESULTS.md, FOUR_TRANSITION_DIRICHLET_CHANNELS.md, GRAMMAR_RADIAL_RIGIDITY.md, ON_ENGAGED_CONSERVATION_OBLIGATIONS.md, GLOBAL_STABILITY_CAUSAL_LEDGER.md
12. Lean : TDD_GrammarWeightedG4, TDD_GrammarPotentialStability, PrimeTransitionDecomposition, SpectralRepresentation, les lemmes primeMass_split / primePart_four_transitions / powerPart_le / remainder_growth_of_blocks, et la chaîne Terminal/DemonstrationChain.lean. Identifier les chemins réels avant de prétendre les avoir audités.

## POINT DE DÉPART NUMÉRIQUE CONTRÔLÉ
5 000 écarts consécutifs, 5 à 48 647. Effectifs 1→1:994, 1→5:1490, 5→1:1490, 5→5:1026. Sommes 11046,14522,11800,11274. Vérifier par génération indépendante, y compris les bords. S15−S51=2722. Avec g15=6k+4 et g51=6k+2, la différence des sommes de k vaut −43. Égalité des effectifs orientés = télescopage, pas loi de compensation des distances. Les minima 112, 164, 4539 et fenêtres 536→1036 ont été sélectionnés rétrospectivement : reproduire puis vérifier la définition de chaque score avant de les utiliser. Aucun « équilibre optimal » sans critère explicite et test hors échantillon.

## PHASE : EXACT, DIAGNOSTIC, ET NON-CAUSAL
Pour tout zéro de hauteur T, Δθ_n(T)=T log(p_(n+1)/p_n), et ΣΔθ=T log(p_N/p_0). Le rapport de deux sommes linéaires de Δθ est indépendant de T par algèbre : ne pas présenter le même ratio Z1/Z2/Z3 comme synchronisation spectrale. Comparer les phases modulo 2π, les facteurs e^(iT log p), les phases tangentielles φ(β,T)=arctan(T/β), et les contacts C± sans confondre ces objets. Un mode p^(β−1/2)e^(iT log p) n'est pas à lui seul la formule exacte de comptage; conserver les coefficients, les puissances premières et les bords. Ne jamais inférer β constant depuis une seule identité de phase.

## AUDIT DES CAUSALITÉS ET THÉORÈMES
Construire un registre exhaustif *dans le périmètre réellement lu* : pour chaque théorème nom, fichier, signature exacte, hypothèses, indépendance, type (arithmétique/analytique/spectral), conséquence réelle, ce qu'il n'implique pas, état compilation, axiomes, dépendance sorryAx éventuelle. Différencier démontré, conditionnel, définitionnel, conjecture et constat empirique. Vérifier G4 variation correcte 2M−w0−w_end pour unimodal; T1 convergence localement uniforme, PAS normale de la série brute; T2 holomorphie des puissances; Y1–Y2 partitions, produit et limites de convergence; X1 masse ET moment; Z1 uniquement fini sans hypothèse de contrôle du reste infini. Vérifier l'erreur globale connue à DemonstrationChain.lean:854:39; ne pas inventer un build PASS.

## TESTS CAUSAUX À PROGRAMMER (PETITS SCRIPTS)
A. Scan préfixes N=1..5000, puis 10000/20000 si rapide; calculer quatre effectifs, sommes, moyennes, k de cellules, bilans signés absolus et normalisés. Rechercher retours, excursions maximales et fenêtres non chevauchantes. Attention au biais de sélection.
B. Phase Z1,Z2,Z3 et fréquences OFF témoins T fixes : incréments logarithmiques, sommes orientées, phases complexes modulo 2π, coefficients exacts si disponibles. Contrôler les ratios mécaniquement identiques et tester une statistique non triviale sensible à T.
C. Modèles témoins : permutation des tailles d'écarts *à transition fixée* conservant la classe modulo 6, automate admissible à deux états, éventuellement candidats copremiers à 6 filtrés par petits facteurs. Ces témoins ne sont pas des premiers; documenter exactement ce qu'ils préservent et détruisent. 100 répétitions avec seed fixée, comparaison de quantiles et taille d'effet, sans p-value non justifiée.
D. Masse et moment par excursions authentiques : δ_I, μ_I, Xδ_I−μ_I; vérifier la formule exacte avec bords 2,3 et puissances. Chercher une corrélation signée non expliquée par les témoins.
E. Factorisation par plus petit facteur premier : produire des certificats pour les candidats composites d'un écart, et moments de position autour du milieu. Tester s'il en résulte un résidu plus petit que les contrôles; ne pas confondre identité et estimation.
F. Variation des seuils, fenêtres, pondérations log p et log(q/p); analyses hors échantillon; distinguer baisse absolue de simple dilution par un dénominateur croissant.
G. Étudier le couplage C,K,S,H avec K=D15+D51, H=D15−D51, S=Σχ3(p)log p/p^z. Vérifier la relation S−T=2H, domaine de validité et absence d'implication automatique vers la régularité de C. Éviter d'importer GRH pour L(s,χ3).

## CRITÈRE D'AVANCÉE RÉELLE
Une hypothèse n'est utile que si elle est (i) énoncée avec quantificateurs, (ii) testable et réfutable, (iii) non tautologique, (iv) soutenue par une contrainte de primalité/consécutivité absente des témoins, (v) capable de réduire une obligation sur le canal commun ou ses masses/moments. Exiger un contre-modèle pour toute implication douteuse. Une loi seulement sur l'orientation ne ferme pas le canal commun. L'énergie quadratique du reste et les termes croisés sont une piste conditionnelle; ne pas supposer leur bornitude.

## LIVRABLES ET PLAN SONNET
Publier dans experiments/ :
- FABLE_CAUSAL_THEOREM_AUDIT_20261024.md (tableau des théorèmes réellement inspectés, chemins, statuts)
- FABLE_PHASE_TRANSITION_EXPERIMENTS_20261024.md (méthodes, scripts, résultats, contrôles, échecs)
- FABLE_CAUSAL_HYPOTHESES_20261024.md (3–7 hypothèses avec quantificateurs, tests, contre-modèles, obstacle analytique)
- FABLE_SONNET_EXECUTION_PLAN_20261024.md (ordre d'exécution Sonnet, petites tâches bornées, critères PASS/FAIL, fichiers à modifier, tests Lean, estimation du gain causal)
- scripts autonomes, simples, seed fixée, sorties CSV et README, sans dépendances lourdes.
Terminer par : ce qui est démontré, ce qui est falsifié, ce qui est seulement observé, le premier lemme arithmétique indépendant encore manquant, et une recommandation explicite GO/NO-GO pour Sonnet. Ne PAS lancer Sonnet. Si pas de loi nouvelle, publier le résultat négatif précis plutôt qu'un nouveau plan vague. Pas de prétention à audit exhaustif si tous les imports n'ont pas été lus.


## ADDENDUM OBLIGATOIRE E2M — 2 001 052 ZÉROS FOURNIS PAR L'UTILISATEUR (2026-10-24)
Ce complément remplace la limitation implicite des tests spectraux aux 3 ou 5 000 premiers zéros; il ne remplace pas l'obligation de varier aussi le nombre d'écarts premiers. Lire en priorité `E2M_ZEROS_GRAMMAR_PHASE_RESULTS_20261024.md` et exécuter `e_2million_zeros_grammar_phase.py` avec la table source `zero` (SHA-256 `2ef7b752c2f17405222e670a61098250c8e4e09047f823f41e2b41a7b378e7c6`). Le gros fichier de 35 MB est conservé hors dépôt pour l'instant : **ne pas prétendre qu'il est sur main**. Vérifier les 2 001 052 lignes, la stricte croissance et les bornes de hauteur; ne jamais prétendre que ces valeurs prouvent l'absence de zéros OFF.

RÉSULTAT VÉRIFIÉ : sur l'ensemble des hauteurs, médiane de |N^-1 Σexp(i T_j log p)| sur 32 premiers = 0.0468352227, contre 0.00000395123 sur 32 voisins p+1. IMPORTANT : les voisins 8,32,128 sont des puissances premières, donc produisent des pics légitimes; la comparaison doit être corrigée avec témoins composites NON puissances, lissage en hauteur, prédiction de Landau/von Mangoldt et contrôle des bords. Les écarts moyens de hauteurs décroissent de 0.7491 dans les 100k premiers à 0.5202 dans les 100k près du rang 2M; les écarts normalisés ont un écart-type relatif ≈0.408–0.409 dans les fenêtres tardives. Ces faits ne démontrent pas RH.

NOUVELLES OBLIGATIONS EXPÉRIMENTALES :
1. Traiter toutes les hauteurs via streaming/vectorisation; comparer fenêtres de rang 1..100k, 950001..1050000, 1901053..2001052, et fenêtres multiples. Éviter un produit cartésien 2M×5000 en mémoire.
2. Séparer quatre types de fréquences : log p, log p^k (k≥2), log n composite non puissance, et log(q/p) des transitions. Documenter pourquoi les trois premières ont une théorie classique différente des incréments de phase.
3. Calculer la contribution spectrale **par famille de transition** sur plusieurs blocs de premiers, puis la comparer au canal commun non partitionné et aux effets mécaniques des effectifs et de la position. Si l'effet disparaît après soustraction, le rapporter comme résultat négatif.
4. Tester OFF témoin en modifiant β dans le signal exact et en gardant les miroirs et coefficients, sans appeler les zéros de la table « OFF » ni modifier leurs hauteurs comme si cela produisait de vrais zéros.
5. Étudier des résidus signés masse+moment et une estimation indépendante, pas seulement des ratios normalisés ou pics de Fourier.
6. Réviser les hypothèses et la priorité du plan Sonnet en fonction des expériences sur les 2M zéros. Produire scripts petits, reproductibles, 100 répétitions de témoins avec seeds, rapports de temps/mémoire, CSV; ajouter un protocole de conservation/versionnement du gros fichier source avec SHA-256.
7. Si le fichier de 35MB doit être mis sur main, employer une méthode adaptée à Git LFS ou un stockage de données traçable après validation; ne pas pousser 35MB en texte via l'API GitHub Contents, ne pas tronquer silencieusement.
8. Faire une revue indépendante des calculs publiés : la réponse spectrale prime/puissance-première est une manifestation connue de la formule explicite, pas une découverte d'exclusion OFF. Distinguer une conséquence classique de la théorie des zéros et une contrainte nouvelle spécifiquement grammaticale.

Le mandat reste : AUDIT + hypothèses + expériences + PLAN SONNET soumis à revue; NE PAS lancer Sonnet.
