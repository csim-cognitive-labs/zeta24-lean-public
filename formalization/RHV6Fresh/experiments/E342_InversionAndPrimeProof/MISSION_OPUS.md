# MISSION OPUS — E342 inversion effective + réduction arithmétique Lean

Date : 2026-10-18. Dépôt : csim-cognitive-labs/neuro-symbolic-consensus. Branche de travail de départ : experiments/e337-counting-plane-20261018.

**Ordre impératif : deux chantiers parallèles, tous deux à LIVRER. Ne pas remplacer l'inversion par un simple plan.** Ne jamais déclarer RH démontrée sans preuve indépendante compilée.

## Chantier A — Inversion effective des trois premiers zéros (OBLIGATOIRE)

1. Reprendre E341, son producteur aveugle, les fonctions lisses P_w(ω) et le calcul des atomes p^k. Vérifier les 42 PASS et 6 FAIL, les scripts, les sorties, les résultats publiés. Utiliser les fenêtres grammaticales fermées et les préfixes [2,41], [2,167], [2,617], [2,10067], [2,100019], [2,999959] ; contrôler leurs frontières et leur longueur logarithmique. Les fenêtres ne constituent pas par elles-mêmes une loi spectrale.
2. Exécuter réellement un producteur ne recevant QUE les événements premiers exacts, leurs puissances et les définitions du fond, sans hauteurs certifiées, sans β=1/2 imposé, sans coefficients modaux libres, sans tables Odlyzko. Détecter les fréquences puis inverser les trois couples (T_j, β_j) avec poids canoniques, contrôler les restes et les sensibilités. Garder les journaux des sorties, le code, les hash, CSV/JSON et figures.
3. Exécuter séparément un VALIDATEUR, après gel des résultats du producteur, comparant les trois couples à leurs valeurs certifiées, les contacts dans le même plan de comptage (Z : c_ρ=0 ; D : extrema ; C : contacts tangentiels canoniques), et les contributions individuelles sur chaque écart des fenêtres. Ne pas confondre Z/D/C. Quantifier erreurs et complément spectral. Vérifier domination ON dans son sens exact compilé, non domination signée par écart.
4. Distinguer (a) inversion numérique aveugle, (b) identification sous hypothèses, (c) certification rigoureuse par intervalles Arb et reste borné. Un succès numérique à 1e-9 ne prouve ni β=1/2 exactement ni RH. Si le troisième mode n'est pas certifiable, livrer quand même son inversion numérique et l'obstacle de certification.
5. Publier E342_A : scripts exécutables, fichiers de données, figures, métriques, checks PASS/FAIL, procédure reproductible et analyse des erreurs. **Interdiction de s'arrêter à une proposition de plan.**

## Chantier B — buts Lean réduits et dédiés aux premiers (OBLIGATOIRE)

1. Relire les théorèmes compilés SpectralUniqueness, InsertionExclusion, CoupleLock, AmplitudeStableSynchronization, FirstArrivalsAnchor, FirstZeroField, PrimeGrammarQuantitative, E341Qualification, ainsi que le contexte exact de DemonstrationChain.lean:484. Ne pas modifier les anciens théorèmes ni masquer le but terminal.
2. Construire et certifier si possible N(30)=3 en Lean, avec rectangles de ζ et données de preuve autorisées, sans axiome nouveau ni simple référence numérique. Vérifier N(28)=3 déjà disponible. Si échec, fournir l'obligation exacte restante et une alternative de certificat valide ; ne pas marquer PASS.
3. Formaliser un théorème **conditionnel explicite** primeWindow_mode_enclosure : atomes premiers + fonctionnelle P_w + borne démontrée du complément + séparation et stabilité quantitatives ⇒ boîtes garanties pour (T,β). Prouver les hypothèses réellement accessibles, distinguer les autres. Le théorème doit porter une information nouvelle, pas une implication triviale construite avec la conclusion comme hypothèse.
4. Formaliser si possible primeWindow_noOff_under_margin : critère arithmétique vérifiable, marge de séparation démontrée, ⇒ absence d'OFF dans une bande finie. Ne pas remplacer « absence d'OFF » par « β proche de 1/2 ».
5. Proposer un véritable objectif primeBand_transport sur bandes successives, et tester sa non-circularité (contre-modèles OFF, miroir, somme collective, nécessité de N(H), compensation finie). Ne pas proclamer le transport prouvé s'il est seulement équivalent à RH ou exige une borne de force RH.
6. Créer des modules Lean expérimentaux séparés, compiler réellement avec Lean 4.31.0, enregistrer sortie de lake build, axiom audit, sorry/admit=0. Les modules nouveaux compilés ne doivent pas être présentés comme preuve de fermeture du build global si :484 reste ouvert.
7. Publier E342_B : énoncés, preuves, contre-modèles, statut par obligation, scripts de vérification et journal complet.

## Critères de livraison et arrêt

- Les deux chantiers A et B sont obligatoires, non substituables.
- Publier un tableau des couples reconstruits (T1,β1),(T2,β2),(T3,β3) avec erreurs, provenance aveugle, statut de certification, contacts Z/D/C et contributions aux fenêtres.
- Publier un tableau des théorèmes : N(30)=3 ; primeWindow_mode_enclosure ; primeWindow_noOff_under_margin ; primeBand_transport ; arrival_low_contradiction, avec PASS/FAIL/CONDITIONNEL et hypothèses.
- Relever toutes les divergences par rapport aux théorèmes existants et corriger le protocole, pas les faits mathématiques.
- Aucun ajustement libre absorbant le complément ; aucune loi RH présupposée ; aucune fausse domination sur écarts ; aucun passage arbitraire par (0,0).
- Faire le bilan final avec nous après exécution et publication, en identifiant le **plus petit nouveau but arithmétique non circulaire** réellement démontré ou restant, et le chemin de celui-ci vers :484.
