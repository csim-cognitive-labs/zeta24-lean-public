# PROMPT MAÎTRE À FABLE
## RHV6Fresh / zeta24-lean — Direction scientifique de la clôture RH
### Consolidation intégrale des découvertes, des quatre études de causalité, de TimesFM et de *Securing the Sub-Linear Bound*

**Destinataire : Fable — directeur scientifique et architecte de la démonstration**

**Date de référence : 27 octobre 2026**

**Dépôt principal :** https://github.com/csim-cognitive-labs/zeta24-lean

**Dépôt de référence TimesFM :** https://github.com/csim-cognitive-labs/internal-app

**Ancien dépôt, à utiliser uniquement pour la provenance :** https://github.com/csim-cognitive-labs/neuro-symbolic-consensus

---

# 0. ORDRE IMPÉRATIF — UN SEUL OBJECTIF

Fable, tu dois reprendre **l'intégralité des découvertes, théorèmes, expériences, TDD, audits, contre-modèles et tentatives de clôture** du projet RHV6Fresh.

Tu dois les combiner en une stratégie mathématique et formelle UNIQUE.

Nous ne cherchons pas une nouvelle présentation de RH, une caractérisation supplémentaire, des expériences indépendantes ou une collection de propriétés géométriques.

Nous cherchons à fermer le dernier théorème Lean.

## OBJECTIF MATHÉMATIQUE UNIQUE

\[
\boxed{
\begin{gathered}
\text{Démontrer depuis les premiers une contrainte}\\
\text{arithmétique ou analytique indépendante}\\
\text{qui, appliquée à la première arrivée OFF,}\\
\text{contredit sa lecture authentique du minimum attendu.}
\end{gathered}
}
\]

## OBJECTIF LEAN UNIQUE

```lean
authentic_engaged_cascade_forbids_insertion
```

La conclusion attendue est :

```lean
False
```

Sous les hypothèses exactes de la première rupture OFF.

**Tout doit aboutir à ce théorème. Aucune recherche autonome ou parallèle.**

Les autres approches ne sont conservées que comme outils pour construire la contradiction manquante.

Tu dois préparer un plan scientifique complet, vérifier ses dépendances et **nous le soumettre avant l'exécution de nouvelles modifications Lean ou de campagnes TimesFM coûteuses**.

Tu peux lire, compiler, auditer et effectuer des contrôles exploratoires minimaux pour établir ce plan. Ne modifie pas la chaîne terminale avant validation.

---

# 1. REPRISE COMPLÈTE DU PROJET

Le projet a été déplacé dans :

https://github.com/csim-cognitive-labs/zeta24-lean/tree/main

L'ancien dépôt n'est plus la destination de travail.

Le nouveau dépôt contient les bases historiques et la formalisation active.

## Références principales

Lire impérativement :

- `README.md`
- `CLAUDE.md`
- `formalization/README.md`
- `formalization/RHV6Fresh/README.md`
- `formalization/RHV6Fresh/RHV6final_STRATEGIE_SEMANTIQUE.md`
- `formalization/RHV6Fresh/RHV6final_STRATEGIE_MATHEMATIQUE.md`
- `formalization/RHV6Fresh/RHV6final_STRATEGIE_LEAN.md`
- `formalization/RHV6Fresh/RHV6Fresh/Terminal/DemonstrationChain.lean`
- `formalization/RHV6Fresh/experiments/audit_semantique/main_build_state.md`
- `formalization/RHV6Fresh/experiments/audit_semantique/main_build_error_analysis.md`

Puis analyser l'ensemble des dossiers :

- `RHV6Fresh/Terminal/`
- `RHV6Fresh/Foundation/`
- `RHV6Fresh/Tower/`
- `RHV6Fresh/Grammar/`
- `RHV6Fresh/Zeta23Port/`
- `RHV6Fresh/experiments/`
- `research/`
- `docs/`
- `archive/`
- `validation/`

Ne jamais considérer qu'un README ancien est plus fiable que le code Lean actuellement compilé.

Lire les déclarations réelles, leurs types, leurs arguments, leurs dépendances et leurs axiomes.

## Historique à conserver

Le nouveau dépôt indique avoir été extrait le 25 octobre 2026 du projet `neuro-symbolic-consensus`, avec conservation d'environ 4 116 commits historiques.

Il possède plusieurs générations de formalisation :

- RHV2 ;
- RHV3 ;
- RHV4 ;
- RHV5 ;
- RHV6Fresh ;
- les anciennes routes `rh_gap_criterion` ;
- les travaux de transport, première rupture, Tours, grammaire et reconstruction.

La base active est RHV6Fresh, avec `rhv3_lean` comme dépendance.

Ne réintroduis pas RHV5Fresh ou une route historique dans le build actif sans justification formelle.

---

# 2. DERNIER VERROU LEAN — ÉTAT À REPRODUIRE

Le dernier état documenté présente une seule obligation terminale ouverte dans :

`RHV6Fresh/Terminal/DemonstrationChain.lean`

Théorème :

```lean
theorem authentic_engaged_cascade_forbids_insertion
    (p : TZeroPassage) :
    ¬ HorizontalMirrorRealization p := by
```

La preuve suppose une réalisation miroir horizontale, en déduit l'existence d'une première rupture OFF, puis établit les propriétés de cette rupture.

À la fin, Lean demande toujours :

```lean
⊢ False
```

La ligne documentée est voisine de 856, mais doit être déterminée à partir du HEAD courant.

Reproduis :

```bash
cd formalization/RHV6Fresh
lake build RHV6Fresh
scripts/status.sh
```

Rapporte les sorties réelles.

Ne confonds jamais :

- compilation réussie d'un module isolé ;
- build global réussi ;
- théorème conditionnel ;
- théorème terminal ne dépendant d'aucun `sorryAx`.

Le dernier état connu reste : **RH non démontrée, build terminal non fermé**.

## Contexte déjà construit

Le théorème dispose notamment de :

- `exists_first_regime_break`
- `first_regime_break_profile`
- `canonicalPassage`
- `low_arrival_freezes_cascade`
- `interlacing_frequency_reading`
- `mirror_contacts_never_coincide`
- `imposed_contribution_eq`
- `localSynchronization`
- `low_member_band_of_height`
- `off_disturbance_profile`

Il possède aussi les objets de progression première, les occurrences, les minima attendus, les contacts et la reconstruction exacte.

Le premier OFF est précédé d'un historique ON.

Le passage entrant monte.

Le passage sortant est gelé.

Le miroir existe à la même hauteur et possède des contacts distincts.

La reconstruction arithmétique continue à s'appliquer.

**Il faut prouver que cet ensemble, augmenté d'une propriété arithmétique indépendante, est contradictoire.**

Il est interdit de remplacer `False` par une prémisse nouvelle ou de renommer RH comme hypothèse.

---

# 3. FORMULE DE CONTRADICTION TERMINALE

Le projet possède déjà une progression arithmétique imposant la lecture du minimum attendu.

Notons :

\[
P=\operatorname{Occ}(z),
\]

\[
M=p_{\min}(z).
\]

Nous voulons obtenir, sur le **même passage, le même état et le même événement premier**, deux conclusions incompatibles :

\[
M\le P_{\mathrm{counted}},
\]

et

\[
P_{\mathrm{counted}}<M.
\]

Il faut vérifier exactement quel premier est désigné par `P_counted`.

Ne jamais confondre :

- nombre de premiers sous un contact ;
- rang d'un premier ;
- dernier premier lu ;
- occurrence d'un zéro ;
- minimum attendu ;
- événement de hauteur.

Dans les définitions du projet, rechercher notamment :

- `expectedMinimumPrime`
- `occurrence`
- `lastPrimeAtAuthenticPlus`
- `primeCountAtAuthenticPlus`
- `authenticContactPlus`
- `firstExceedPrime`
- `memberStage`
- `pivotPair`
- `lastRayContact`
- `HorizontalMirrorRealization`

Une contradiction entre deux objets différents est invalide.

Une contradiction doit impérativement concerner **le même état authentique**.

---

# 4. LA MARGE GÉOMÉTRIQUE — UN CERTIFICAT CANDIDAT, PAS TOUTE LA STRATÉGIE

Le code contient le lemme :

```lean
ConstraintCorrelation.pivot_upper_below_expected_of_exp_margin
```

Son implication exploitable est :

\[
\operatorname{Occ}(z)e^{\pi/T_z}
\le p_{\min}(z)
\quad\Longrightarrow\quad
C_z^+<p_{\min}(z).
\]

Introduisons :

\[
\Delta(z)=
\log\frac{p_{\min}(z)}{\operatorname{Occ}(z)}
-\frac{\pi}{T_z}.
\]

La condition recherchée devient :

\[
\Delta(z)\ge0.
\]

Mais cette marge n'est PAS toute la recherche.

Elle peut être fausse hors de certaines hypothèses. Elle doit être confrontée aux véritables écarts premiers.

Établis :

1. Son statut mathématique exact.
2. Son domaine de validité.
3. Les hypothèses de première rupture OFF réellement nécessaires.
4. La possibilité d'une preuve indépendante.
5. Son raccord avec le véritable contact authentique.
6. La relation avec le déficit premier déjà disponible.
7. La contradiction Lean obtenue si elle est démontrée.

Si la marge n'est pas démontrable, conserve la route arithmétique générale.

**Ne sacrifie pas les travaux Luna, TimesFM, Mellin, la grammaire et la rigidité spectrale à cette seule inégalité.**

---

# 5. INTÉGRATION OBLIGATOIRE DU DOCUMENT « SECURING THE SUB-LINEAR BOUND »

Ce document de quinze pages est une pièce centrale de la préparation du plan.

Il développe les routes suivantes.

## 5.1 — La borne arithmétique

Le verrou global est un gain sur le reste arithmétique.

La forme intégrée est :

\[
A(x)=\sum_{n<x}\Lambda(n)(x-n),
\]

\[
E(x)=A(x)-\frac{x^2}{2}.
\]

La cible critique est :

\[
\boxed{
E(x)=O_\varepsilon(x^{3/2+\varepsilon})
}
\]

pour tout \(\varepsilon>0\).

Une telle estimation permettrait, avec le raccord analytique approprié, d'exclure les zéros OFF.

Toutefois, l'objectif du projet reste le théorème terminal de première rupture.

Fable doit donc déterminer si une borne plus faible, locale ou conditionnée aux paramètres de la première rupture, suffit à obtenir `False`.

Il ne faut pas entreprendre une démonstration globale de RH comme tâche séparée du terminal.

## 5.2 — Luna 2 : Half-Scale Defect

Le document privilégie une décomposition à demi-échelle.

Étudier :

\[
E(x),\qquad E(x/2).
\]

Et notamment :

\[
D_4(x)=E(x)-4E(x/2).
\]

Cette expression annule algébriquement le fond quadratique :

\[
D_4(x)=A(x)-4A(x/2).
\]

Étudier également la variante du document basée sur un défaut énergétique entre les masses situées aux échelles \(X\) et \(X/2\).

Attention : cette décomposition ne fournit pas automatiquement une contraction.

La normalisation et les coefficients de récurrence doivent être vérifiés.

La recherche doit donc identifier une annulation, une compensation signée ou une propriété multiplicative réellement capable de réduire l'exposant.

## 5.3 — Luna 1 : Abel Summation

Étudier la relation entre :

- sommes pondérées ;
- variation des poids ;
- reste de Mertens exact ;
- différences de première espèce ;
- termes de bord ;
- somme des transitions orientées.

Le document propose de transférer une décroissance arithmétique vers les sommes nécessaires à la clôture.

La formule et les indices doivent être rapprochés des définitions Lean réelles.

Ne jamais substituer un proxy à la quantité canonique.

## 5.4 — Luna 4 : Iterative Exponent

Le document propose de partir d'un contrôle d'exposant 1 et de réduire progressivement cet exposant, notamment en visant un premier niveau autour de \(3/4\).

Vérifie si l'amélioration est réellement déduite ou seulement annoncée.

Détermine :

- la loi de récurrence exacte ;
- ses hypothèses ;
- les termes de bord ;
- le coefficient de transport ;
- la condition stricte de contraction ;
- la relation avec la première rupture OFF.

## 5.5 — Gram et fonction \(S(t)\)

Reprendre la recherche de comptage spectral et les excursions de la fonction argument.

Le document suggère qu'une paire OFF modifie certaines lectures de comptage.

Il faut déterminer si ce décalage est détectable dans les quantités déjà formalisées et s'il peut être transporté jusqu'aux occurrences authentiques.

Ne pas déclarer un décalage de comptage incompatible sans la preuve du raccord.

## 5.6 — Forme de Weil et inertie localisée

Étudier l'éventuelle contribution d'une paire OFF à une forme hermitienne localisée.

La recherche proposée est une obstruction de signature qui ne pourrait pas être diluée par le complément spectral.

La positivité globale ne doit pas être supposée, car elle peut déjà avoir la force de RH.

Le plan doit préciser si cette route peut fournir un certificat pour la première rupture, ou si elle demeure seulement conditionnelle.

---

# 6. INTÉGRATION DES QUATRE DERNIÈRES ÉTUDES DE CAUSALITÉ

Reprendre et rapprocher les pièces suivantes :

- `ASTRA_LUNA_CAUSAL_EXECUTION_RESULTS.md`
- `GRAMMAR_STABILITY_ADVANCED_CAUSAL_AUDIT_20261024.md`
- `authentic_transport_causality/DELIVERY_REVIEW_AND_REDUCTION_PLAN.md`
- `FABLE_DIRECTION_ON_STABILITY_PLAN_SONNET_20261025.md`

Reprendre également les plans globaux et comptes rendus de causalité des 23–25 octobre.

Nous distinguons quatre axes à réunir.

## C1 — Grammaire des premiers et stabilité

Le projet travaille avec les deux états des premiers supérieurs à 3 :

\[
1,\ 5\pmod6.
\]

Et quatre transitions :

\[
11,\quad15,\quad51,\quad55.
\]

Les études ont démontré des identités télescopiques, une décomposition des séjours et des bornes pondérées.

Notamment :

\[
N_{11}-N_{55}
=
(N_{1\bullet}-N_{5\bullet})
-
(N_{15}-N_{51}).
\]

Il existe une version pondérée reliant les séjours au canal de caractère modulo 3 et à une somme d'Abel.

G4 apporte un contrôle pour certains poids unimodaux.

Ces résultats sont utiles pour isoler les contributions orientées.

Ils ne contrôlent pas encore le terme commun centré.

**Question imposée : comment faire contribuer la structure grammaticale au budget arithmétique du même premier attendu lors de la première rupture OFF ?**

## C2 — Reconstruction et unicité spectrale

Le projet a démontré une rigidité des coefficients dans certaines représentations complètes admissibles.

À support fixé, les coefficients spectraux ne peuvent pas être ajustés librement.

Le résultat ne sélectionne pas, à lui seul, la partie réelle des zéros.

**Question imposée : comment exploiter cette rigidité pour empêcher une compensation collective du déficit de lecture OFF, sans supposer une borne infinie encore inconnue ?**

## C3 — Transport authentique

Les TDD A1–A9 étudient :

- source affine ;
- source nulle ;
- énergie coercive ;
- absorption stricte ;
- estimation arbitrairement petite ;
- parité du transport ;
- cycles ;
- invariance de fibre ;
- réflexion du successeur authentique.

Le principal enseignement est que la conservation ON exige une loi authentique construite depuis une donnée arithmétique indépendante.

En particulier, la condition :

\[
F(Q,0)=0
\]

serait utile si \(F\) était effectivement le producteur du passage.

Ne pas déclarer cette identité prouvée pour un producteur qui n'a pas été construit.

**Question imposée : peut-on obtenir la conservation ON uniquement au premier passage de rupture, plutôt que construire une loi universelle de transport ?**

## C4 — Reste arithmétique et rigidité radiale

Les travaux portent sur :

- identités de diviseurs de von Mangoldt ;
- résidus quotient entiers et fractionnaires ;
- masse intégrée ;
- Mellin ;
- correction des puissances premières ;
- rigidité radiale finie ;
- distinction somme tronquée / signal infini.

La transformée pertinente est :

\[
\boxed{
\int_1^\infty E(x)x^{-s-2}\,dx
=
\frac{-\zeta'(s)/\zeta(s)}{s(s+1)}
-\frac{1}{2(s-1)}
}
\]

initialement dans le domaine de convergence.

Une borne :

\[
E(x)=O(x^{1+\theta})
\]

fournit un prolongement dans le demi-plan correspondant, sous les justifications analytiques requises.

Il faut déterminer le seuil minimal nécessaire pour exclure **la première rupture OFF**, en tenant compte du miroir.

**Question imposée : cette route peut-elle produire directement la contradiction terminale, sans construire une loi locale de transport distincte ?**

---

# 7. INTÉGRATION EXHAUSTIVE DES AUTRES DÉCOUVERTES

Ne pas ignorer les travaux précédents sous prétexte qu'ils sont antérieurs aux quatre derniers audits.

Réexaminer les résultats pertinents de :

- E44 : reconstruction des paramètres \(\beta,T\), contacts, inversions et données géométriques ;
- E76–E116 : Tours, miroirs, tangentes, fréquence, translation radiale, premiers attendus ;
- E197–E244 : transmission, causalité locale, couplages, reconstruction et stabilité des amplitudes ;
- E264–E300 : synchronisation locale, sensibilité radiale et compensation ;
- E301–E313 : Tours synchronisées, rencontres, amplitudes et progression ;
- E321–E344 : comptage autour de \(\operatorname{li}(x)\), inversion spectrale, fenêtres grammaticales et opérateurs ;
- E345–E352 : stabilité des Tours, harmoniques, raccords, contrôles OFF et reconstruction ;
- E353–E370 : grammaire, fenêtres et identification ;
- E371–E376 : séjours, canaux pondérés, inversion des contacts et contrôles OFF.

Inclure les théorèmes compilés de :

- `HorizontalExclusion.lean`
- `StrictRaccordHierarchy.lean`
- `CascadeContinuation.lean`
- `InversionClosure.lean`
- `MirrorEventCollision.lean`
- `ReflectedTransition.lean`
- `ZeroFreeRegionBand.lean`
- `OnRegimeStabilityPackage.lean`
- `GrammarDwellDecomposition.lean`
- `GrammarWeightedG4.lean`
- `FiniteRadialRigidity.lean`

Rechercher aussi les théorèmes pertinents de la chaîne terminale et les essais TDD hors build.

Pour chaque résultat, indiquer son rôle exact dans la contradiction.

Ne pas confondre les identités démontrées avec les interprétations expérimentales.

---

# 8. TIMESFM — ÉTAT RÉEL DES FICHIERS PUBLIÉS SUR MAIN

L'expérience dédiée est présente ici :

https://github.com/csim-cognitive-labs/zeta24-lean/tree/main/formalization/RHV6Fresh/experiments/E-XXX-TimeFMPatternMatching

La lecture du dépôt confirme les fichiers suivants sur `main` :

```text
formalization/RHV6Fresh/experiments/
└── E-XXX-TimeFMPatternMatching/
    ├── README.md
    ├── generate.py
    ├── generate_large.py
    ├── test_zeros.csv
    └── sample_output/
        ├── metadata.json
        ├── splits.json
        ├── timesfm_long.csv
        └── timesfm_multichannel.csv
```

Il s'agit du **contenu vérifié sur main**, et non d'une liste de travaux promis.

Le dossier apporte :

- un générateur initial de séries temporelles ;
- un générateur grand volume ;
- des exports longs et multicanaux d'exemple ;
- des métadonnées ;
- des découpages chronologiques ;
- un petit catalogue de test.

Je n'affirme pas avoir moi-même créé ou poussé ces commits dans cette conversation. Les fichiers sont présents sur `main` et doivent être audités avant utilisation.

## 8.1 — Objectif de l'expérience

TimesFM doit servir exclusivement à rechercher **le certificat arithmétique manquant à la première rupture OFF**.

Aucun projet distinct de forecasting général.

Le modèle doit aider à découvrir des lois reliant :

\[
\operatorname{Occ}(z),\quad
p_{\min}(z),\quad
T_z,\quad
\beta_z,\quad
C_z^-,\quad
C_z^+,
\]

aux observables dérivées des premiers :

\[
\Lambda(n),\quad
\psi(x),\quad
E(x),
\]

aux transitions grammaticales et à la reconstruction spectrale.

Il doit produire des candidats mathématiques explicites, pas seulement des prévisions.

## 8.2 — Changement de variable

L'espace d'analyse est :

\[
u=\log x.
\]

Cela transforme les oscillations spectrales en séries indexées par une coordonnée logarithmique.

Pour un zéro :

\[
\rho=\beta+iT,
\]

on obtient :

\[
x^\rho=e^{\beta u}e^{iTu}.
\]

La normalisation critique donne :

\[
e^{-u/2}x^\rho
=
e^{(\beta-1/2)u}e^{iTu}.
\]

La partie imaginaire devient une fréquence et la partie réelle contrôle l'enveloppe.

TimesFM doit rechercher si les observables des premiers imposent une loi incompatible avec une enveloppe OFF, après prise en compte du complément spectral.

## 8.3 — Séries disponibles dans le générateur

Le README de l'expérience décrit notamment :

- `timesfm_multichannel.csv` : grille logarithmique et canaux ;
- `timesfm_long.csv` : format `series_id`, `time_step`, `u`, `value` ;
- `splits.json` : découpage temporel 70/15/15 ;
- `metadata.json` : paramètres et provenance ;
- `W_abel_proxy` : proxy historique, non canonique ;
- `Q_quad` : quantité quadratique construite sur les écarts premiers ;
- `E_norm_target` : défaut intégré normalisé par \(x^{3/2}\) ;
- `Psi_spectral_ON_real` : somme finie de contributions spectrales ON ;
- `delta_E_halfscale_diagnostic` : diagnostic à demi-échelle.

Attention : `delta_E_halfscale_diagnostic` n'est pas une identité de contraction démontrée.

Le proxy Abel historique ne doit pas être présenté comme le véritable reste de Mertens.

La somme spectrale finie ne doit pas être présentée comme la formule explicite complète.

## 8.4 — Données à très grande échelle

L'expérience doit exploiter les catalogues disponibles jusqu'à :

- environ deux millions de zéros ;
- environ deux millions de premiers.

Le dépôt propose :

```bash
python generate_large.py \
  --prime-count 2000000 \
  --zero-count 2000000 \
  --zeros-csv /path/to/verified_zeros.csv \
  --zero-provenance "source, version and certification method" \
  --du 0.001 \
  --spectral-zero-count 0 \
  --out output_2m
```

Cette commande est le contrat de génération documenté.

Elle n'est pas une preuve que les deux millions de lignes ont déjà été produites et publiées.

Le paramètre :

```text
--spectral-zero-count 0
```

signifie que le catalogue peut être exporté sans prétendre calculer une somme spectrale portant sur tous les zéros.

Le petit `test_zeros.csv` est exclusivement un jeu de contrôle.

Il ne doit pas servir de référence scientifique pour les résultats finaux.

### Travail demandé à Fable

Avant d'établir son plan :

1. Vérifier le nombre réel de premiers disponibles.
2. Vérifier le nombre réel de zéros accessibles.
3. Identifier la source et les certifications des ordinées.
4. Déterminer si les données massives sont dans Git, dans les artefacts, ou seulement disponibles localement.
5. Vérifier les sommes arithmétiques produites.
6. Identifier les fichiers réellement exploitables par TimesFM.
7. Proposer une méthode de reconstruction spectrale adaptée au volume.
8. Ne jamais inventer de zéros OFF ni de zéros prétendument certifiés.

Les OFF synthétiques doivent être explicitement identifiés comme contrefactuels.

---

# 9. TIMESFM — RÉUTILISATION DE L'IMPLÉMENTATION internal-app

Fable peut consulter :

https://github.com/csim-cognitive-labs/internal-app

J'ai vérifié les fichiers pertinents suivants :

```text
app/services/timesfm_forecasting.py
docs/TIMESFM_INTEGRATION.md
scripts/generate_timesfm_synthetic_history.py
static/internal-app-timesfm-analytics.js
tests/test_timesfm_integration.py
tests/test_timesfm_synthetic_history.py
```

## 9.1 — Architecture internal-app

L'intégration internal-app utilise Google TimesFM comme modèle de fondation temporel.

La documentation indique :

```text
Package : timesfm
Version documentée : 3.0.2
Modèle : google/timesfm-3.0-pytorch
Classe : TimesFM3Forecaster
```

Variables de configuration :

```bash
TIMESFM_ENABLED=1
TIMESFM_OFFLINE=1
TIMESFM_MODEL_ID=google/timesfm-3.0-pytorch
```

La disponibilité effective du package et des poids doit être vérifiée sur l'environnement où sera exécutée l'expérience RH.

## 9.2 — Code à reprendre

`app/services/timesfm_forecasting.py` contient :

- `timesfm_status`
- `_load_timesfm_model`
- `_predict`
- `forecast_usage_timesfm`
- `forecast_usage_comparison`

Le code gère plusieurs signatures de versions TimesFM et les situations où le modèle est indisponible.

Il faut réutiliser cette couche d'intégration autant que possible, en séparant complètement le domaine internal-app du domaine RH.

Ne pas importer les données métier FinOps dans RHV6Fresh.

Construire un adaptateur propre aux séries arithmétiques.

## 9.3 — Méthode de contrôle

internal-app compare TimesFM à une prévision déterministe.

Transposer le principe, pas les règles métier.

Pour RH, comparer systématiquement :

- TimesFM ;
- modèle déterministe simple ;
- régression ou décomposition harmonique contrôlée ;
- observation réelle tenue hors apprentissage ;
- témoins négatifs ;
- perturbations OFF synthétiques.

Utiliser des découpages chronologiques et des blocs disjoints.

Rapporter MAE, RMSE, MASE lorsque pertinents, ainsi que les erreurs de phase et d'amplitude.

Ne pas contraindre artificiellement les prévisions à être positives : les restes et les signaux spectraux peuvent être signés. L'option `make_positive=True` présente dans certains chemins internal-app doit donc être réexaminée.

Ne pas supposer que l'API TimesFM utilisée accepte nativement toutes les covariables multicanales.

Si nécessaire, employer un adaptateur explicite et documenté.

**TimesFM doit rester un instrument de découverte. Toute inégalité destinée à Lean doit être démontrée indépendamment de ses prévisions.**

---

# 10. UNE SEULE CAMPAGNE TIMESFM — CINQ VUES DU MÊME CERTIFICAT

Ne pas créer cinq projets.

Créer une seule campagne avec cinq vues complémentaires du même verrou.

## Vue A — Marge du premier attendu

Mesurer :

\[
\Delta(z)=
\log\frac{p_{\min}(z)}{\operatorname{Occ}(z)}
-\frac{\pi}{T_z}.
\]

Objectif : rechercher une contrainte exploitable sous les hypothèses de première rupture.

Vérifier les états authentiques, les rangs et les définitions Lean.

## Vue B — Demi-échelle arithmétique

Étudier :

\[
D_4(x)=E(x)-4E(x/2).
\]

Ainsi que les autres défauts explicitement proposés dans le document Luna 2.

Objectif : découvrir une estimation signée qui ne provienne pas d'une hypothèse de stabilité ON.

## Vue C — Grammaire et compensation

Étudier conjointement :

- le canal commun ;
- les séjours ;
- le canal différentiel ;
- le canal orienté ;
- les poids de von Mangoldt ;
- les puissances premières ;
- les masses et moments.

Objectif : identifier une contrainte sur le reste intégré ou sur le prochain événement attendu.

## Vue D — Signature spectrale OFF

Construire le quartet complet :

\[
\frac12+\delta+iT,\quad
\frac12-\delta+iT
\]

avec leurs conjugués.

Mesurer la différence contre les contributions ON correctement normalisées.

Objectif : identifier une obstruction mathématique candidate sur le signal global.

Ne pas assimiler le contrefactuel à un vrai spectre de \(\zeta\).

## Vue E — Raccord au contact authentique

Combiner les sorties des quatre vues précédentes pour déterminer si une inégalité sur le signal ou sa croissance entraîne :

\[
C^+<p_{\min}.
\]

Puis vérifier qu'une obligation authentique impose l'inégalité incompatible.

**C'est la seule vue qui autorise la promotion d'un résultat vers la preuve terminale.**

---

# 11. RÉSULTATS NUMÉRIQUES ANTÉRIEURS À RÉUTILISER

## E371

Les expériences de grammaire ont confirmé l'identité :

\[
N_{11}-N_{55