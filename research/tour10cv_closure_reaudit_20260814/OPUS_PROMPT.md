# Prompt Opus — E3 causal + audit post-tour harmonique, MAIN ONLY

Travaille exclusivement sur `main` du repository :

`csim-cognitive-labs/neuro-symbolic-consensus`

## GATE GIT ABSOLUE

Au démarrage :

```text
git fetch origin
checkout main
git pull --ff-only
```

Interdictions :

```text
aucune branche de travail
aucun worktree de recherche
aucun cherry-pick depuis une ancienne branche
aucun rebase
aucun force-push
```

Le corpus canonique contient désormais le réaudit :

```text
research/tour10cv_closure_reaudit_20260814/CLOSURE_REAUDIT.md
```

Lis intégralement AVANT tout travail :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_EQUIVALENCE_AND_GRAMMAR_CLOSURE_PROTOCOL.md
research/tour10cv_causal_program_20260814/CAUSAL_PROGRAM.md
research/tour10cv_closure_reaudit_20260814/CLOSURE_REAUDIT.md
```

Puis audite les modules DH à DP, DF, les correctifs 10AA-RC et 10BG, et toute déclaration réellement consommée par E3.

# OBJECTIF 1 — EXÉCUTER E3 SANS MODIFIER SA PRÉ-ENREGISTRATION

Les cinq prédictions sont FIGÉES :

```text
P-E3-1  E2 SURVIT sous U2 (coloriage aléatoire ±1) : simple sélecteur de parité
P-E3-2  E2 local SURVIT sous U3 (ordre permuté) : sélection attachée au signe local
P-E3-3  lois transition/gap/ordre CASSENT sous U3
P-E3-4  M^Z=M et transports testés SÉPARÉMENT des propriétés intrinsèques de hauteur
P-E3-5  E1 ABSENT de U1/U2/U3 sauf vraie introduction d'un caractère primitif avec équation fonctionnelle
```

NE CHANGE aucun seuil, univers, critère PASS/FAIL ou prédiction après lecture des résultats.

Univers :

```text
U0 = vrais premiers / vraies structures
U1 = contrôle Beurling-like dans la portée effectivement réalisable sans injecter de pseudo-L
U2 = vrais premiers, coloriage ±1 aléatoire cassant chi_3
U3 = vrais premiers, ordre permuté
```

Si U1 ne permet pas un objet sans injecter une continuation ou une propriété souhaitée, classe cette sonde `NOT_EXECUTABLE_WITHOUT_INJECTION` ; ne fabrique aucun pseudo-objet.

Sélectionne environ 20 rigidités représentatives couvrant les root causes R1..R7 et les principales classes de clôture du réaudit. Ne compte jamais deux conséquences du même root cause comme deux causes indépendantes.

Pour CHAQUE rigidité rapporte :

```text
RIG_ID
EXACT_OBJECT
ROOT_CAUSE
U0
U1
U2
U3
PREDICTION_PRE_REGISTERED
OBSERVED_RESULT
PREDICTION_MATCH
DEPENDS_ON_D
DEPENDS_ON_PRIMITIVITY_FE
INDEPENDENT_ZERO_CONTENT
TRANSPORT_ONLY
DETECTOR_ONLY
COUNTERMODEL_AVAILABLE
LEAN_THEOREM_OR_EXPERIMENT
```

Les trois colonnes suivantes sont DESCRIPTIVES et ne changent aucun critère E3 :

```text
DEPENDS_ON_D
DEPENDS_ON_PRIMITIVITY_FE
INDEPENDENT_ZERO_CONTENT
```

# OBJECTIF 2 — COMPRESSION CAUSALE DES RIG-001…RIG-172

E3 ne doit PAS tenter de prouver RH.

Construis une carte causale minimale :

```text
cause indépendante -> rigidités réellement dérivées
```

Distingue strictement :

```text
THEOREM_CONSTRAINT
TRANSPORT_LEMMA
IDENTITY_LEMMA
DETECTOR_EQUIVALENCE
EXACT_NO_GO
EXACT_COUNTERMODEL
EXPERIMENTAL_REJECTION
TARGET_STRENGTH
OPEN_MECHANISM
```

Règle demandée par le programme : un énoncé qui compile mais ne réduit aucune valeur possible de `d=Re rho-1/2` est un LEMME, pas un théorème terminal de contrainte.

# OBJECTIF 3 — AUDIT DE RECERTIFICATION DES CLÔTURES

Ne présume PAS que `CLOSURE_REAUDIT.md` est correct parce qu'il existe. Vérifie ses verdicts contre les signatures Lean et l'historique.

Pour chaque ligne `C01..C21`, `N01..N05`, `R01..R14` :

```text
CONFIRMED
SCOPE_TOO_BROAD
SCOPE_TOO_NARROW
WRONG
```

Une clôture négative n'est autorisée que si le protocole `RH_EQUIVALENCE_AND_GRAMMAR_CLOSURE_PROTOCOL.md` est satisfait.

En particulier, audite sans concession :

```text
PSD / positivité générale
radial-beta comme composant
énergie / Mellin / B4
Nyman-Beurling / Baez-Duarte
Jensen / Turan
Li / Weil / positivité
structural phase complete / no recomposition
same-grammar / M^Z=M
Q comme canal dérivé
autocorrélation adjacente additive vs cocycle multiplicatif
localisation du pôle après E4a
support scindé/inerte après normalisation par idealNorm
```

Une équivalence `P <-> RH` ne ferme PAS une preuve future de `P`. Elle classe `P` TARGET-STRENGTH.

# OBJECTIF 4 — PRÉPARER E5, MAIS UNIQUEMENT APRÈS E3

Après verdict E3, cherche le premier objet côté zéros qui satisfait simultanément :

```text
INDEPENDENT_ZERO_CONTENT = true
DEPENDS_ON_D = true
TRANSPORT_ONLY = false
DETECTOR_ONLY = false
```

Priorité d'audit : couche taille/croissance déjà présente dans le corpus, notamment les objets de forme exacte impliquant `exp(2 d U)`.

Pour chaque candidat E5, vérifie AVANT toute tentative terminale :

```text
1. déformation radiale : la loi survit-elle pour d arbitraire ?
2. indépendance : est-elle reconstruite par congrArg depuis l'histoire première ?
3. compensation : REST/autres zéros peuvent-ils restaurer la loi ?
4. force cible : la prémisse est-elle déjà équivalente à RH ?
5. Beurling/control class : quelle structure globale absente du contrôle est réellement consommée ?
```

Aucun nouveau théorème terminal si ces cinq gates ne passent pas.

# OBJECTIF 5 — UTILISER LA NOUVELLE STRUCTURE GLOBALE SANS SUR-LECTURE

Acquis à préserver :

```text
chi_3 = sigma sur les premiers
chi_3 primitif
équation fonctionnelle complétée s -> 1-s
towerCharacter P rho = P^(-(rho-1/2))
|towerCharacter| = P^(-d)
réflexion q -> 1/conj(q)
primeDirichletWeight = vonMangoldtWeight * towerCharacter
support pair/impair sélectionné par chi_3
normalisation par idealNorm réunifie la tour et laisse d libre
Chebyshev DF : cocycle grammatical de bloc module exactement 1
E4a : pôle simple de -logDeriv = fait de méromorphie, pas contrainte de ligne
```

Cherche seulement une loi GLOBALE indépendante qui consomme réellement primitivité/équation fonctionnelle et qui soit NON radialement aveugle.

Interdiction de conclure :

```text
primitivité + équation fonctionnelle => RH
sélection des étages => d=0
pôle localisé => d=0
M^Z=M => d=0
|q|=1 <-> d=0 donc |q|=1
```

# DOCUMENTATION

Après audit et exécution :

1. mets à jour `docs/RH_STRATEGIE_SEMANTIQUE.md` ;
2. mets à jour `docs/RH_STRATEGIE_MATHEMATIQUE.md` ;
3. mets à jour `research/tour10cv_closure_reaudit_20260814/CLOSURE_REAUDIT.md` avec les verdicts vérifiés ;
4. ajoute E3 au registre `docs/RH_EXPERIMENTS.md` avec protocole, données, contrôles et résultats ;
5. ne transforme aucun constat numérique en théorème.

Les deux documents maîtres doivent distinguer explicitement :

```text
UNIQUE_TERMINAL_LOCK = LOCK-H
UNIQUE_PROOF_ROUTE = false
```

Supprime toute phrase normative disant « aucune troisième route » ou « aucun retour à PSD/radial/énergie » si elle dépasse la portée exacte des no-go formalisés.

# VALIDATION

Demande à Sonnet de compiler les éventuels nouveaux modules Lean. Tout travail formel doit être sur `main`, sans branche.

Validation minimale :

```text
lake build RhGapCriterion
0 sorry
0 admit
aucun nouvel axiom
profil axiomes <= [propext, Classical.choice, Quot.sound]
tests pertinents verts
git status propre
origin/main == HEAD après push
```

# RAPPORT FINAL

Retourne :

```text
STARTING_MAIN_SHA =
FINAL_MAIN_SHA =
REMOTE_MAIN_SHA =
LOCAL_REMOTE_MATCH =

E3_EXECUTED = true/false
P_E3_1 = PASS/FAIL/NOT_EXECUTABLE
P_E3_2 = PASS/FAIL/NOT_EXECUTABLE
P_E3_3 = PASS/FAIL/NOT_EXECUTABLE
P_E3_4 = PASS/FAIL/NOT_EXECUTABLE
P_E3_5 = PASS/FAIL/NOT_EXECUTABLE

RIGIDITIES_TESTED =
ROOT_CAUSES_AFTER_COMPRESSION =
CLOSURES_CONFIRMED =
CLOSURES_SCOPE_REDUCED =
CLOSURES_REOPENED =
CLOSURES_WRONG =

GENERAL_PSD_ROUTE_CLOSED = true/false
GENERAL_RADIAL_ROUTE_CLOSED = true/false
ENERGY_MELLIN_B4_ROUTE_CLOSED = true/false
GENERAL_GRAMMAR_ROUTE_CLOSED = true/false
GENERAL_POSITIVITY_ROUTE_CLOSED = true/false

FIRST_INDEPENDENT_D_SENSITIVE_ZERO_OBJECT =
E5_READY = true/false

THEOREM_CONSTRAINT_COUNT =
TRANSPORT_LEMMA_COUNT =
DETECTOR_EQUIVALENCE_COUNT =
EXACT_NO_GO_COUNT =

LOCK_H = OPEN/CLOSED
RIEMANN_HYPOTHESIS_PROVED = true/false

LEAN_BUILD =
SORRY_COUNT =
ADMIT_COUNT =
AXIOM_PROFILE =
GIT_STATUS_SHORT =
```

Ne ferme aucune piste générale au-delà de la classe exacte démontrée.
