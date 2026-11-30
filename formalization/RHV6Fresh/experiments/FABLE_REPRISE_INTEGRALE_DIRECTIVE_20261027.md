# Directive corrective à Fable — clôture terminale, sources complètes et audit contradictoire
Date : 2026-10-27. Complément au plan `PLAN_FABLE_CLOTURE_TERMINALE_20261027.md` et au prompt original `PROMPT_MAITRE_FABLE_20261027_SOURCE.md`.

## Objectif unique (inchangé)
Démontrer depuis les premiers une contrainte arithmétique ou analytique **indépendante** qui, appliquée à la première arrivée OFF, contredit sa lecture authentique du minimum attendu, pour fermer `authentic_engaged_cascade_forbids_insertion` sans prémisse nouvelle, `sorry`, `admit` ou `sorryAx`.

## Sources nouvellement transmises
Le PDF original **Securing the Sub-Linear Bound** (15 pages, communiqué dans la conversation) n'était pas disponible sur la machine Fable. Le présent fichier en donne une transcription analytique page par page ci-dessous. Cette transcription n'est pas le fichier PDF binaire et ne remplace pas la vérification des illustrations originales. Le prompt initial reçu par Fable était tronqué en section 11 ; la suite du cahier des charges doit être prise en compte intégralement, voir la synthèse des sections 11–18 ci-dessous.

## Transcription analytique du PDF, page par page
1. Titre : Securing the Sub-Linear Bound; objectif affiché O(x^θ), θ<1, verrou arithmétique terminal.
2. Acquis présentés : couture grammaticale M^Z=M, pas tangentiel q(T)=π/T, séparateur miroir ; verrou : contrôle arithmétique sous-linéaire indépendant.
3. Sommation d'Abel et compensation logarithmique bornée ne donnent que O(x) ; une décroissance supplémentaire est nécessaire.
4. Décomposition Hadamard des états des premiers 1,5 mod 6 : canal commun lié à ζ et canal différentiel lié à L(s,χ₃).
5. Quatre transitions modulo 6 ; projection commune insensible à l'orientation ; recherche d'un canal croisé Q(s), densité et parité seules insuffisantes.
6. Deux formulations du verrou : borne arithmétique sous-linéaire et couplage télescopique commun/différentiel. Leur « équivalence » est une proposition du document à prouver, non un théorème accepté.
7. Luna 2 : défaut demi-échelle, schéma affichant E(X)−(1/2)E(X/2) et fond quadratique 3/8 X² ; Luna 1 : Abel pondéré ; Luna 4 : itération θ=1 vers 3/4. **Attention : cette variante n'est pas D₄=E(X)−4E(X/2).**
8. Luna 2 : rechercher une borne signée du défaut de masses N et N/2 à l'échelle N^(1/2+ε), puis récurrence ; affirmation de gain d'exposant à démontrer, pas acquise.
9. Luna 4 : hypothèse initiale R_n−L=O(p_n^(−δ)), identité de transfert vers W_m, conclusion W_m=O(p_m^(1−δ)) ; prémisse de décroissance indépendante non fournie.
10. Gram, Hardy Z et S(t) : recherche d'un décalage entier +2 pour une paire OFF ; non-contradiction tant qu'aucune borne de comptage supplémentaire n'est établie.
11. Weil : forme globale, tentative d'inertie localisée pour {ρ,1−ρ}, bloc de signature (1,−1) ; positivité ou isolation spectrale restent à prouver.
12. Échecs documentés : tables de signes locales (8/18 erreurs), densité/parité seules, étage fixe k=0, β_OFF choisi arbitrairement. Paramétrer universellement β=1/2±δ.
13. Mâchoire de progression : p_min≤p_counted ; mâchoire de déficit : p_counted<p_min ; contradiction seulement au même état et même événement.
14. Conditions Lean : δ universel, contradiction d'ordre pur, même lecture `lastPrimeAtStateUpper` ; pas de décalage d'état.
15. Programme Luna 2, Luna 1, seconde Tour indépendante, déficit OFF, compilation terminale. C'est une feuille de route conditionnelle, non une preuve de RH.

## Rectifications mathématiques obligatoires
- `E(x)=A(x)−x²/2`, `A(x)=Σ_{n<x} Λ(n)(x−n)`. La convention TimesFM `E_TF=A−(x²−1)/2` diffère de +1/2.
- L'identité Mellin : `∫₁∞ E(x)x^(−s−2)dx = (−ζ'/ζ)(s)/(s(s+1)) − 1/(2(s−1))` d'abord Re(s)>1.
- `E(x)=O_ε(x^(3/2+ε))` pour tout ε>0 est une borne de force RH, pas une borne « sous-linéaire » ordinaire ; `E(x)=O(x^(2−δ))` ne donne qu'une région sans zéro Re(s)>1−δ.
- Distinguer rigoureusement le défaut du PDF `E(X)−(1/2)E(X/2)` de `D₄=E(X)−4E(X/2)` ; le second annule le fond quadratique mais ne contracte pas automatiquement. Analyser la transformée exacte et les facteurs spectraux de chacun.
- Le plan Fable affirme que la marge `Δ=log(p_{n+1}/p_n)−π/T_n≥0` n'est vraie que pour 466/5000 rangs, et que le verdict du pivot change pour 1/5000 en passant de β=1/2 à β=0,1. **Ne pas réintroduire cette marge comme théorème universel.** Toutefois la faible sensibilité numérique ne démontre pas l'impossibilité de toute contrainte analytique dépendant de β : distinguer ce qui est démontré, testé et conjecturé.
- Le plan Fable démontre une réduction conditionnelle via `mirror_pair_exponent_le` : une borne `θ<1−β_n` du reste lissé contredirait le miroir de la première rupture. **Ne pas présenter cette borne comme acquise ni la réintroduire sous un autre nom.**
- Vérifier toute affirmation de non-existence de route locale, toute généralisation de l'échec demi-échelle à toutes combinaisons, et toute prétendue impossibilité mathématique par un théorème précis. Un contre-exemple à une méthode particulière n'exclut pas toutes les méthodes.
- Le PDF et les travaux de causalité doivent être confrontés à la source Lean, pas seulement aux commentaires historiques.

## Sections 11–18 du prompt tronqué : instructions complémentaires
11. Réexaminer E44, E76–E116, E197–E244, E264–E300, E301–E313, E321–E344, E345–E352, E353–E370, E371–E376 : résultats, tests, limites, raccord explicite au même premier attendu.
12. Gemini : `k*=floor((T log S−φ)/π)`, `C−≤S<C+`, `C+≤S exp(π/T)`; prouver l'identification avec la cellule authentique avant de l'utiliser. Séparer les deux cas d'indice miroir et établir la présence d'un vrai premier dans l'intervalle si un déficit est revendiqué.
13. Certificat `C_OFF` indépendant des prémisses RH-équivalentes : soit contrainte locale sur le contact authentique, soit borne analytique excluant OFF ; démontrer sa production depuis les premiers et son application au même passage.
14. TimesFM : une seule campagne orientée vers le certificat, données arithmétiques, transitions mod 6, contacts, `E`, défauts demi-échelle, quartets OFF synthétiques complets et complément spectral. Un modèle de prédiction ne prouve aucune borne asymptotique.
15. Lean : auditer `thm_passage_index_succ`, `thm_passage_occurrence_succ`, `thm_passage_occurrence_lt`, `expectedMinimumPrime`, `authenticContactPlus`, `lastPrimeAtAuthenticPlus`, `primeCountAtAuthenticPlus`, `MirrorEventCollision`, `CascadeContinuation`, `HorizontalExclusion`, TDD A1–A9 ; vérifier l'existence actuelle de chaque module.
16. Contre-modèles : même hauteur n'implique pas consécutivité, gel n'implique pas contradiction, fibre miroir invariante n'implique pas point fixe, unicité spectrale n'interdit pas support OFF, demi-échelle sans gain prouvé, TimesFM fini non asymptotique.
17. Livrable : état réel HEAD/build/axiomes, inventaire preuves/expériences/TDD, audit TimesFM/données, comparaison des certificats locaux/grammaticaux/demi-échelle/spectraux/transport, route principale unique, graphe de preuve avec chaque flèche, plan de formalisation et critères de rejet.
18. **Soumettre un plan complet corrigé avant toute modification de la chaîne terminale.** Ne pas produire des livraisons L1–L3/N1 sans montrer leur lien décisif avec la fermeture de `False`.

## TimesFM — état du dépôt et référence internal-app
Expérience publiée : `experiments/E-XXX-TimeFMPatternMatching/`, avec `README.md`, `generate.py`, `generate_large.py`, `test_zeros.csv`, `sample_output/{metadata.json,splits.json,timesfm_long.csv,timesfm_multichannel.csv}`. Ces fichiers ne sont **pas** les deux millions de zéros/primes. Le plan Fable relève 3 zéros et 853 points dans l'échantillon, 5000 zéros d'Odlyzko locaux, catalogue 2 001 052 absent, TimesFM/poids disponibles sur CPU dans son environnement (non revérifié ici).
`generate_large.py --prime-count 2000000 --zero-count 2000000 --zeros-csv <source_certifiée> --zero-provenance <méthode> --du 0.001 --spectral-zero-count 0 --out output_2m` est un contrat d'export, pas une preuve de génération. `--spectral-zero-count 0` n'effectue aucune somme sur les 2M zéros. `W_abel_proxy` n'est pas le reste canonique. Attention à la stationnarité : `u=log x`, terme normalisé `e^((β−1/2)u)e^(iTu)`, mais le signal collectif n'est pas automatiquement stationnaire même sous RH.
Référence d'implémentation : `https://github.com/csim-cognitive-labs/internal-app`, notamment `app/services/timesfm_forecasting.py`, `docs/TIMESFM_INTEGRATION.md`, `tests/test_timesfm_integration.py`. Vérifier l'API réelle et la compatibilité multicanal ; ne pas importer les données FinOps. Les essais TimesFM doivent produire une conjecture explicite réfutable et une piste de preuve, pas une simple prédiction.

## Décision demandée à Fable
1. Réconcilier le rapport du commit 7a9534c7 et le plan `PLAN_FABLE_CLOTURE_TERMINALE_20261027.md` avec **les 15 pages** du PDF et les sections 11–18 manquantes.
2. Classer précisément les affirmations : prouvé en Lean, prouvé sur papier, résultat numérique, heuristique, contre-modèle, ouvert, réfuté.
3. Proposer une route unique **dont la dernière flèche est une implication mathématique nouvelle, indépendante et explicitement falsifiable**, vers `authentic_engaged_cascade_forbids_insertion`.
4. Présenter les lemmes nouveaux avec signatures Lean candidates et dépendances, sans créer de `sorryAx`.
5. Ne pas entreprendre L1–L3/N1 comme substitution à la preuve terminale ; les soumettre au critère de contribution réelle à `False`.
6. **Aucun changement de théorème terminal avant validation du plan corrigé.**

## Statut de cette livraison
Cette directive est un document de recherche. Elle ne prétend ni modifier ni compiler Lean, ni fournir les 2M zéros, ni remplacer le PDF binaire, ni démontrer RH.
