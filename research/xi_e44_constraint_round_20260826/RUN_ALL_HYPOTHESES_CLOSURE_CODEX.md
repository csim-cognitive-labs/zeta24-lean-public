# Mission Codex — campagne unique de fermeture RH sur TOUTES les hypothèses actives

Date : 2026-08-26

## But

Exécuter UNE SEULE campagne comparative et falsifiable sur toutes les hypothèses encore admissibles du programme, anciennes et nouvelles, avec les mêmes règles de preuve, les mêmes jeux de données et les mêmes kill-tests.

Ne pas favoriser une hypothèse en changeant les critères après lecture des résultats.

La sortie attendue n'est pas nécessairement RH. La sortie attendue est :

1. corriger les statuts obsolètes ;
2. tester toutes les hypothèses ;
3. fermer négativement celles qui échouent ;
4. promouvoir uniquement les faits réellement prouvés ;
5. formaliser en Lean tout résultat exact dérivé sans hypothèse RH-strength ;
6. tenter ensuite la fermeture à partir des survivantes ;
7. si RH n'est pas fermée, isoler le PREMIER théorème exact manquant, sans interface abstraite inutile.

Pas de Web. Travailler uniquement depuis le dépôt, Mathlib déjà épinglé et les calculs reproductibles locaux.

---

# 0. Audit initial obligatoire

Au départ :

```bash
git status --short
git rev-parse HEAD
git rev-parse origin/main
```

Ne détruire aucun changement utilisateur non commité.

Lire entièrement :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
docs/RH_METHODOLOGIE_SCIENTIFIQUE.md
research/xi_e44_constraint_round_20260826/REPORT.md
research/xi_e44_constraint_round_20260826/SYMMETRY_COLLAPSE_ORBIT_AUDIT.md
research/xi_e44_budget_rvm_prime_density_20260826/AUDIT_PROOF_SOCKET_V2.md
research/xi_e44_budget_rvm_prime_density_20260826/CONCRETE_RIGHT_HALF_WINDING_TDD.json
```

Lire les Lean de base :

```text
RhGapCriterion/XiAGConcreteRightHalfDegree.lean
RhGapCriterion/TrueZeroQuartet.lean
RhGapCriterion/Round26AUReflectedDefectEventuality.lean
RhGapCriterion/Round26AVReflectedDifferenceClosedForm.lean
RhGapCriterion/Round26AYReflectedPairMirrorInvariance.lean
RhGapCriterion/Round26CNRightHalfRectangleIdentity.lean
RhGapCriterion/P4Port/Analysis/SpecialFunctions/CompletedXi.lean
RhGapCriterion/ZetaXiHadamardP4_4aExactContract.lean
RhGapCriterion/ZetaXiHadamardP4_4aExactAudit.lean
RhGapCriterion/ZetaHorizontalLogDerivBoundP4_4c.lean
RhGapCriterion/ZetaHorizontalPerronVanishingP4_4dContract.lean
```

Confirmer d'abord :

```text
XiAGConcreteRightHalfDegree = LEAN_PROVED
rightHalfMultiplicityNat = compteur concret OFF
argument-principle bridge = LEAN_PROVED
rightHalfMultiplicityNat_mono = LEAN_PROVED
mirror phase cancellation = LEAN_PROVED
reflectedDifferenceEventuallyStrictOnPrimes_proved = LEAN_PROVED
reflectedPairPsi_mirror_invariant = LEAN_PROVED
RIEMANN_HYPOTHESIS_PROVED = false
```

Audit axiomes :

```text
SORRY=0
ADMIT=0
NEW_AXIOM=0
axiomes autorisés seulement : propext, Classical.choice, Quot.sound
```

---

# 1. Correction préalable des statuts obsolètes

Le document maître `RH_Hypotheses.md` décrit encore H12 avec un `boundaryDegree` abstrait. Corriger ce point AVANT la campagne :

```text
boundaryDegree abstrait -> rightHalfMultiplicityNat concret
```

Le socket concret est :

```text
(rightHalfMultiplicityNat T : Real) <= C * R(T)
R(T) -> 0
```

ou l'identité équivalente par l'intégrale exacte du contour.

Ne pas considérer cette borne comme prouvée.

Corriger aussi la formule générale du Jacobien E44 si un document écrit encore `pi*dB/dL` au lieu de `m*pi*dB/dL`.

---

# 2. Règles communes à TOUTES les hypothèses

Chaque hypothèse doit finir avec exactement un statut :

```text
PROVED_INDEPENDENTLY
LEAN_PROVED
PAPER_PROVED
NUMERIC_SUPPORTED
OPEN
TARGET_STRENGTH
RH_HARD_EQUIVALENT
REFUTED
CLOSED_NEGATIVE
```

Pour chaque hypothèse fournir :

```text
STATEMENT
SEMANTIC_MEANING
WHY_IT_COULD_CLOSE
DEPENDENCIES
CIRCULARITY_RISK
KILL_TEST
EXPERIMENT
RESULT
LEAN_ROUTE
FINAL_STATUS
```

Toute hypothèse qui utilise directement ou indirectement :

```text
absence de zéro OFF
beta=1/2 pour un zéro non trivial
winding droit = 0
rightHalfMultiplicityNat = 0
borne déjà connue équivalente à RH
Li positivity universelle
Weil positivity universelle
Laguerre-Polya globalité de xi
ReflectedChangeFamilyCompatibility
```

doit être classée `TARGET_STRENGTH` ou `RH_HARD_EQUIVALENT`, pas utilisée comme prémisse.

---

# 3. Hypothèses maîtres H1–H14 à tester dans la même campagne

## H1 — degré/compteur droit nul par le contour

Remplacer l'ancien degré abstrait par `rightHalfMultiplicityNat`.

Tester s'il existe une identité de bord INDEPENDANTE qui force le compteur brut sous 1.

Ne jamais utiliser directement la nullité du contour, car par argument-principe elle est déjà la cible.

## H2 — interlacement strict A/G

Tester sur un domaine plus large et sur un nouveau holdout pré-enregistré.

Chercher ensuite un mécanisme analytique : PDE, argument holomorphe, Sturm-like structure spécifique, noyau xi.

## H3 — ancrage des courbes A=0 et signe de G

Tester absence de boucles, traversée radiale, conservation du signe de G sur chaque composante A=0.

Chercher un invariant topologique/différentiel qui empêcherait une collision A=G=0.

## H4 — certificat TDD par jet central

Utiliser l'identité exacte du développement de G depuis la ligne centrale.

Nouveau holdout obligatoire, non utilisé dans les rounds 1..60.

Tester N=0,1,2,3,4 et chercher une borne uniforme du reste. Sans borne analytique uniforme : `NUMERIC_SUPPORTED` seulement.

## H5 — transport du degré par E44

Formaliser/certifier si encore nécessaire : E44 change l'orientation mais préserve la valeur absolue du degré local.

Kill-test : il ne peut pas servir à faire décroître un compteur entier.

## H6 — foliation globale A/G

Hypothèse libre déjà active. Tester si l'ordre vertical des deux familles peut se permuter sans collision/singularité.

## H7 — séparation verticale positive

La monotonie du gap est déjà REFUTED. Tester uniquement la version : gap > 0 universellement.

## H8 — changement de degré local au neuvième point visible

Déjà REFUTED. Ne pas rouvrir sauf contradiction factuelle dans les données.

## H9 — factorisation directe Zext par défaut critique

Chercher une vraie identité/factorisation/resultant. Kill-test sévère contre les factorisations construites en divisant par une quantité qui s'annule déjà uniquement au centre.

## H10 — budget Anthropic

Conserver comme borne quantitative, jamais comme fermeture terminale.

## H11 — Riemann-von Mangoldt

Conserver comme échelle de comptage. Tester uniquement des combinaisons qui produisent une quantité intrinsèque du contour ou de xi, pas un reste arbitrairement normalisé.

## H12 — compteur entier + reste décroissant

Cible concrète :

```text
rightHalfMultiplicityNat <= C*R(T)
R(T)->0
```

Le TDD doit identifier `R(T)` dans une expression vraie du contour, sinon rejet.

## H13 — densité première dans un reste intrinsèque

Le produit naïf budget*density est REFUTED. Tester uniquement si la densité apparaît après une cancellation exacte dérivée de la formule de bord/prime channel.

## H14 — interlacement normalisé par l'espacement RvM

Étendre les tests et chercher si le ratio possède une borne positive uniforme.

---

# 4. Hypothèses miroir/collapse H20–H24

## H20 — collapse du premier moment

Prouver/formaliser : la symétrie miroir annule le déplacement radial moyen et le barycentre du quartet est au centre.

Statut attendu : fait algébrique, PAS détecteur RH.

## H21 — résidu radial de second moment

Prouver/formaliser : après quotient miroir, le premier invariant radial non trivial est la distance au centre au carré ; il est positif hors centre et nul au centre.

Statut attendu : détecteur exact, mais annulation universelle TARGET-STRENGTH tant qu'aucune cause indépendante n'est trouvée.

## H22 — rigidité du facteur d'orbite Hadamard

Tester si une propriété indépendante du produit de Hadamard de xi interdit le facteur d'orbite correspondant à une dispersion radiale positive.

Kill-tests : Laguerre-Pólya global, hyperbolicité complète de tous Jensen polynomials, Weil complet, Li complet -> `RH_HARD_EQUIVALENT`.

## H23 — collapse total / énergie totale nulle

Déjà REFUTED si l'énergie inclut la hauteur. Ne pas rouvrir.

## H24 — quotient miroir identifie OFF à l'origine

Déjà REFUTED : le quotient donne une coordonnée radiale carrée positive hors centre, pas zéro.

---

# 5. Hypothèses miroir nouvelles H25–H29 à tester

## H25 — loi de taille miroir indépendante

Le dépôt prouve qu'un OFF fait croître la différence miroir à grande échelle.

Chercher une borne supérieure issue du côté premier ou de xi, indépendante des zéros, avec exponent central.

Kill-test : si la borne est équivalente à une estimation classique RH de psi(x)-x, classer RH_HARD_EQUIVALENT.

## H26 — rigidité phase/amplitude après cancellation

Après annulation exacte de la phase commune des deux membres miroir, tester si le rapport des amplitudes ou une combinaison normalisée possède une monotonie/convexité spécifique à xi incompatible avec une double annulation OFF.

Doit être falsifiable sur points synthétiques hors centre.

## H27 — énergie miroir transportée vers A/G

Chercher une identité exacte reliant le résidu radial miroir (ou une fonction monotone de celui-ci) au canal G ou au Jacobien A/G.

Kill-test déjà connu : `G=0 => reflectedResidueDifference=0` est faux ; ne pas le réintroduire.

Chercher seulement un lien plus faible mais exact : signe, dérivée, integral transform, moyenne, borne.

## H28 — conservation de la dispersion par le produit global

Hypothèse libre : le produit de Hadamard pourrait transporter la dispersion radiale des quartets dans un coefficient global de xi dont le signe/convexité est indépendamment connu.

Tester moments, logarithmic derivatives, coefficients de Taylor/Jensen de degré faible et combinaisons orbitales.

## H29 — absence de compensation entre dispersions OFF

Hypothèse libre : les contributions de dispersion radiale des différents quartets pourraient être toutes de même signe dans un invariant global, empêchant une compensation collective.

Kill-test : construire des ensembles synthétiques de quartets pour voir si l'invariant proposé peut changer de signe ou s'annuler.

---

# 6. Cinq hypothèses totalement libres supplémentaires H30–H34

Codex doit les tester même si elles paraissent improbables.

## H30 — convexité radiale de log|xi|

Sur une hauteur entre singularités, chercher si une convexité/concavité radiale spécifique de xi interdit deux annulations symétriques hors centre sans annulation centrale correspondante.

Kill-test générique : construire une fonction entière symétrique avec quartet OFF. Si la propriété vaut génériquement, elle ne suffit pas ; elle doit être spécifique à xi.

## H31 — courbure des courbes A=0/G=0

Calculer les vitesses et courbures implicites des courbes A=0 et G=0 à partir des PDE exactes. Chercher un invariant empêchant une collision transverse ou tangente.

Tester numériquement puis dériver symboliquement.

## H32 — ratio de Wronskian radial

Construire des Wronskiens/Jacobiens à partir de A,G et de leurs dérivées. Chercher une quantité de signe fixe sur y>0 qui serait incompatible avec A=G=0.

Kill-test : le Jacobien positif au zéro ne suffit PAS à exclure une intersection ; exiger une propriété globale.

## H33 — noyau xi positif et dispersion

Inspecter les représentations intégrales/noyaux déjà dans le dépôt. Chercher une variance ou forme quadratique positive dont la dispersion radiale OFF serait un terme strictement positif, alors que la même quantité est indépendamment nulle/bornée.

Kill-test contre Weil/Li complets.

## H34 — quantification par multiplicité + séparation

Combiner le fait qu'un OFF consomme un entier de multiplicité avec une éventuelle séparation radiale/verticale quantitative pour produire un coût minimal par OFF dans une quantité globale bornée.

Tester si le coût minimal reste uniforme avec la hauteur. Si le coût tend vers zéro, la route échoue.

---

# 7. Hypothèses libres additionnelles obligatoires

En plus de H30–H34, Codex doit émettre au moins CINQ nouvelles hypothèses issues des données de cette campagne.

Deux au minimum doivent être totalement libres et ne pas être des variantes syntaxiques des hypothèses existantes.

Elles doivent être pré-enregistrées AVANT leur holdout.

---

# 8. Protocole TDD unique

## Données consommées

Considérer comme consommés :

```text
zéros/hauteurs 1..60 pour les jets centraux
anciens scans jusqu'à t=140
anciens windings T=20,30,40,60,80
```

## Nouveau holdout

Pré-enregistrer AVANT calcul au moins :

```text
central zero ranks 61..120
radial x-grid plus fin jusqu'à 0.499
hauteurs jusqu'à au moins t=250 si coût raisonnable
au moins 8 nouveaux contours strict-right/control
plusieurs gamma synthétiques qui ne sont PAS des zéros
```

Sauvegarder la pré-inscription dans JSON avant exécution.

## Contrôles synthétiques

Les points synthétiques ne doivent jamais être appelés zéros de zêta.

Tester au minimum :

```text
beta = .5, .51, .55, .6, .7, .9
miroirs 1-beta
plusieurs gamma
plusieurs échelles
```

## Mesures communes

Calculer autant que possible :

```text
A,G
leurs zéros en t
leurs gaps
jets centraux
Jacobien/Wronskiens
winding vrai de zeta
rightHalfMultiplicity proxy uniquement via argument-principle numérique
mirror Perron difference
mirror pair size
radial second moment
quartet discriminant
Hadamard/log-derivative orbital contributions
RVM spacing
prime-density observables
```

## Règle de rétention

Une hypothèse n'est retenue que si :

1. elle survit au train et au holdout ;
2. elle possède un mécanisme analytique identifiable ;
3. elle n'utilise pas les positions connues des zéros pour certifier sa propre conclusion ;
4. elle distingue au moins un contrôle positif d'un contrôle négatif ;
5. elle survit à un audit d'équivalence RH ;
6. elle peut être formulée sans paramètre ajusté pour tuer précisément les OFF testés.

---

# 9. Tentative de fermeture après classement

Après avoir classé TOUTES les hypothèses, sélectionner automatiquement les 3 meilleures selon :

```text
indépendance de RH
force de fermeture
support exact déjà Lean
support numérique holdout
nombre de nouveaux maillons requis
```

Puis tenter leur combinaison deux-à-deux et trois-à-trois.

En particulier tester explicitement les compositions :

```text
H2 + H3
H2 + H4
H4 + H21
H21 + H25
H21 + H28
H22 + H28
H12 + H25
H12 + H33
H31 + H32
H29 + H34
```

Toute composition doit préciser quel nouveau théorème elle déduit réellement. Ne pas écrire seulement "renforce" ou "compatible".

---

# 10. Lean

Créer/mettre à jour des modules uniquement pour les résultats exacts.

Priorité Lean :

1. formaliser H20/H21 (collapse premier moment + résidu radial second moment) ;
2. formaliser les identités différentielles nouvelles H31/H32 si prouvées ;
3. formaliser toute borne/identité indépendante survivante ;
4. connecter toute exclusion OFF au compteur concret `rightHalfMultiplicityNat` ;
5. si une chaîne terminale existe, produire le wrapper vers tous les zéros non triviaux, puis audit séparé du RH Mathlib complet.

Ne jamais ajouter :

```text
sorry
admit
axiom
```

Ne jamais transformer une hypothèse OPEN en théorème en la mettant comme argument caché.

Chaque théorème conditionnel doit afficher explicitement sa prémisse ouverte.

Compiler chaque module :

```bash
lake env lean RhGapCriterion/<module>.lean
```

Puis :

```bash
lake build RhGapCriterion
```

Audit `#print axioms`.

---

# 11. Critère de succès RH

`RIEMANN_HYPOTHESIS_PROVED = true` est autorisé UNIQUEMENT si une chaîne kernel-checkée et sans prémisse target-strength démontre :

```text
pour tout T, rightHalfMultiplicityNat T = 0
=> aucun zéro non trivial de hauteur positive strictement à droite
+ symétrie/conjugaison déjà prouvées
=> tous les zéros non triviaux sont sur la ligne centrale
=> wrapper Mathlib RH complet
```

Sinon :

```text
RIEMANN_HYPOTHESIS_PROVED = false
```

---

# 12. Livrables obligatoires

Créer dans :

```text
research/xi_e44_constraint_round_20260826/unified_hypothesis_campaign/
```

au minimum :

```text
PREREGISTRATION.json
RESULTS.json
HYPOTHESIS_MATRIX.md
COMBINATION_MATRIX.md
CIRCULARITY_AUDIT.md
TDD_RESULTS.json
LEAN_AUDIT.md
REPORT.md
NEXT_EXACT_SOCKET.md
```

Mettre ensuite à jour les cinq documents maîtres et la base JSON E44 avec tous les statuts.

Le rapport final doit commencer par :

```text
HEAD_INITIAL = ...
HEAD_FINAL = ...
FILES_CHANGED = ...

NARROW_COMPILES = ...
ROOT_BUILD = ...
SORRY_COUNT = ...
ADMIT_COUNT = ...
NEW_AXIOMS = ...
AXIOMS = ...

HYPOTHESES_TESTED = ...
HYPOTHESES_PROVED = ...
HYPOTHESES_REFUTED = ...
HYPOTHESES_TARGET_STRENGTH = ...
HYPOTHESES_NUMERIC_ONLY = ...
HYPOTHESES_OPEN = ...

BEST_SURVIVING_ROUTE = ...
FIRST_EXACT_MISSING_THEOREM = ...
RIEMANN_HYPOTHESIS_PROVED = true/false
```

Ne pas arrêter après un simple inventaire : déduire, combiner, falsifier et tenter réellement la fermeture.
