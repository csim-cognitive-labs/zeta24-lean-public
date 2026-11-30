# Tour 10EG — Codex prompt — pivot/reflection covariance audit

Tu travailles dans le dépôt :

```text
csim-cognitive-labs/neuro-symbolic-consensus
```

Branche d'intégration : `main`.

Base documentaire créée juste avant ce tour :

```text
main@4c8f1e0b8d769e667c39fe81fafb803549156b85
```

IMPORTANT : cette base ne contient que des mises à jour documentaires depuis le Tour 10EF.
Tu dois recertifier le HEAD réel avant toute modification.

AUCUN WEB. Utilise uniquement le dépôt, son historique, les modules Lean, les rapports et les
données déjà présentes.

AUCUN `sorry`, AUCUN `admit`, AUCUN nouvel axiome. Les seuls axiomes tolérés sur la chaîne
certifiée restent :

```text
[propext, Classical.choice, Quot.sound]
```

Ne déclare JAMAIS `RIEMANN_HYPOTHESIS_PROVED=true` tant qu'une chaîne inconditionnelle complète
n'atteint pas le théorème terminal existant.

---

## 0. Lire AVANT tout travail

Lire intégralement et dans cet ordre :

```text
CLAUDE.md
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
docs/RH_TOWER_GRAMMAR_COMPLETE_CHAIN.md
formalization/rh_gap_criterion/RhGapCriterion/Round26ENGrammarTowerZeroFidelityObject.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26FHCentralPrimePivotCarrier.lean
```

Puis lire les définitions/théorèmes exacts utilisés par :

```text
primeGapMidpointError_eq_left_right_rest
reflectedPairLeftPrimitive
reflectedPairRightPrimitive
primitiveThetaPart
reflectedRowCoeff
canonicalCarrier
zeroPrimeStepContribution
localEdgeChannelTerm
ordered prefix fidelity / E032 infrastructure
isNontrivialZetaZero_one_sub (ou réflexion équivalente déjà disponible)
```

Ne te fie pas aux noms ni aux commentaires : imprime les TYPES exacts et suis les dépendances.

---

# 1. Etat scientifique que tu dois préserver

Le TDD possède 33 surfaces :

```text
32 = acquises inconditionnellement
33 = orientedFidelitySurface, non dérivée
```

Il n'y a qu'UN verrou terminal logique :

```text
TERMINAL_LOCK_COUNT = 1
TERMINAL_LOCK = orientedFidelitySurface
```

Les anciens « propagation + ancrage » ne sont pas deux verrous obligatoires. Le battement
reste un contrôle nonterminal secondaire.

Le détecteur exact d'un zéro hors ligne est DEJA connu :

```text
d = Re rho - 1/2
T(0,1) = (11/5)^(-d)
T(1,0) = (11/5)^(+d)
T(0,1)*T(1,0)=1
```

Ne cherche pas un nouveau détecteur.

La question de provenance active unique est :

```text
PIVOT_REFLECTION_COVARIANCE
```

mais CE NOM N'EST PAS UNE PROP A SUPPOSER. Tu dois calculer la relation réellement produite
par les objets existants.

---

# 2. Corrections 10EF OBLIGATOIRES

Tu dois partir de ces corrections et les vérifier toi-même dans les types Lean.

## 2.1 Facteur central générique

`twoIncidences_share_central_member_sensitive_factor` est générique en `n`. Il ne contient pas
intrinsèquement les labels `tau51/tau15`.

```text
GENERIC_SHARED_CENTRAL_FACTOR = PROVED
UNIVERSAL_TAU51_TAU15_THEOREM = false
```

## 2.2 Indice de Dirichlet

`incoming_incidence_not_pivot_indexed` ne dit PAS que l'indice est perdu.

```text
DIRICHLET_INDEX_LOST = false
DIRICHLET_INDEX_REMAINS_EXPLICIT = true
CONSTANT_REINDEXING_NO_GO = true
```

Ne réindexe rien artificiellement.

## 2.3 `CentralPivotWeightTransport`

Déjà de force cible au bloc canonique.

```text
CLASSIFICATION = TARGET_STRENGTH / NO_GO
```

Jamais prémisse intermédiaire.

## 2.4 `CentralPivotResidualZeroBlind`

L'ancien classement `FIRST_EXACT_MISSING_TYPE` est retiré. Cette propriété doit être classée
`TARGET_STRENGTH / NO_GO` en utilisant le vrai zéro et son reflet.

## 2.5 Norme du facteur central

Ne jamais écrire que la norme du facteur central complet est aveugle à la hauteur :

```text
||centralPivotCarrierFactor|| = ||source|| * pivotPrime^(-d)
```

La source reste présente.

---

# 3. P0 — RECERTIFICATION

Avant de coder :

1. donner `HEAD_INITIAL` ;
2. `git status --short` doit être propre ;
3. compiler le root `RhGapCriterion` ;
4. compiler ciblé `Round26FHCentralPrimePivotCarrier` ;
5. rechercher mécaniquement `sorry` et `admit` dans la chaîne touchée ;
6. `#print axioms` sur au minimum :
   - `centralPivotMemberSensitiveFactorization`
   - `twoIncidences_share_central_member_sensitive_factor`
   - `incoming_incidence_not_pivot_indexed`
   - `centeredChebyshevGrammarMark_eq_core`
   - `primeGapMidpointError_eq_left_right_rest`
   - le théorème terminal du TDD.

Produire un tableau :

```text
THEOREM | EXACT TYPE | TRUE-ZERO DEPENDENCE | GENERIC-Z VALID? | MEMBER IDENTITY PRESERVED? | BEFORE TSUM?
```

Si un type contredit les documents maîtres, ARRÊTE la construction et corrige d'abord le
registre avec preuve source précise.

---

# 4. P1 — CLASSER FORMELLEMENT `CentralPivotResidualZeroBlind`

Objectif : compiler un théorème de classification NO-GO, pas une nouvelle route.

Tu dois tenter de prouver, à partir des théorèmes existants uniquement, quelque chose de la
forme :

```lean
centralPivotResidualZeroBlind_is_target_strength :
  CentralPivotResidualZeroBlind →
  ∀ ρ : ℂ, IsNontrivialZetaZero ρ → ρ.re = 1 / 2
```

ou la formulation minimale équivalente dictée par les APIs du dépôt.

Route attendue à VERIFIER, pas à supposer :

1. prendre `rho` vrai zéro ;
2. prendre son reflet `1-rho` via le théorème réel du dépôt ;
3. utiliser `centralPivotResidualZeroBlind_iff_defect_zero_blind` ;
4. choisir un `s` où `primeDirichletWeight s (n+1)` est explicitement non nul ;
5. annuler ce poids ;
6. spécialiser au bloc canonique `n=2` ;
7. utiliser la base réelle du défaut local à l'arête sortante ;
8. comparer les modules pour `rho` et son reflet ;
9. dériver `Re rho=1/2`.

Si un point de cette route n'est pas justifié par le dépôt, ne l'invente pas : donne le gap
exact.

Le théorème final doit être documenté :

```text
CLASSIFICATION = NO_GO / TARGET_STRENGTH
NOT_A_PRODUCER = true
```

Il ne doit être utilisé dans AUCUN autre théorème de provenance du tour.

---

# 5. P2 — SPECIALISATION CANONIQUE DU FACTEUR CENTRAL

Construire SANS hypothèse nouvelle un théorème qui combine :

```text
canonical block [5,7,11]
sigma = [-1,+1,-1]
sigmaPattern_iff_transitionPair
centralPivotMemberSensitiveFactorization at n=2
```

et exprime explicitement :

```text
incoming edge = tau51
outgoing edge = tau15
both incidences share the same central member-sensitive carrier state over p3=7.
```

Le théorème doit conserver :

```text
edge index 2 for incoming
edge index 3 for outgoing
same pivot p3
same source member
```

Ne réécris pas les deux poids de Dirichlet avec un même indice.

Classification :

```text
IDENTITY / NONTERMINAL
```

---

# 6. P3 — COMPOSER CHEBYSHEV CENTRE AVEC LEFT/RIGHT/REST

C'est la tâche mathématique principale du tour.

Tu dois partir de l'identité EXISTANTE :

```text
primeGapMidpointError_eq_left_right_rest
```

pour les deux positions successives nécessaires au `centeredChebyshevGrammarMark`.

Procédure :

1. instancier l'identité au premier bord ;
2. l'instancier au second bord ;
3. soustraire exactement les deux égalités ;
4. incorporer `+ log(p_(n+1))` et les lifts entiers exacts qui apparaissent dans
   `centeredChebyshevGrammarMark` ;
5. substituer `centeredChebyshevGrammarMark_eq_core` ;
6. conserver séparément :
   - `ΔLEFT_rho`
   - `ΔRIGHT_rho`
   - `ΔREST_rho`
   - prime geometry
   - integer lifts ;
7. aucune `tsum` supplémentaire ;
8. aucune symétrisation LEFT+RIGHT qui détruit l'étiquette du membre.

But : obtenir un théorème exact structurel du genre :

```text
centeredChebyshevGrammarMark
= labelled reflected-zero interval difference + explicit prime data.
```

N'impose pas le nom du théorème si le type réel suggère mieux.

Classification obligatoire :

```text
IDENTITY / NONTERMINAL
```

---

# 7. P4 — CHERCHER LE PONT EXACT LEFT/RIGHT -> CARRIER CENTRAL

Fais une recherche exhaustive DANS LE DEPOT sur :

```text
primitiveThetaPart
reflectedPairLeftPrimitive
reflectedPairRightPrimitive
reflectedRowCoeff
canonicalCarrier.source
trueZeroCarrier
zeroPrimeStepContribution
localEdgeChannelTerm
tableEntry
ordered prefixes
```

Construis un tableau pour chaque candidat :

```text
CANDIDATE
EXACT SAME ZERO MEMBER? yes/no
EXACT SAME PRIME INDEX? yes/no
EXACT SAME HEIGHT? yes/no
BEFORE TSUM? yes/no
THEOREM OR ANALOGY?
GENERIC OR TRUE-ZERO-SPECIFIC?
```

Puis :

### Cas A — un pont existe

Compose-le avec P3 et P2.

### Cas B — aucun pont exact

Donne le PREMIER TYPE D'EGALITE manquant précis, avec tous les arguments et codomaines réels.

INTERDICTION : ne transforme pas ce type manquant en une nouvelle structure `Prop` supposée.

---

# 8. P5 — CALCULER LES DEUX INVOLUTIONS SUR LA MEME CELLULE

Seulement si P3/P4 donnent une cellule réellement composée.

Construis les quatre états :

```text
(rho, incoming edge)
(rho, outgoing edge)
(reflect(rho), incoming edge)
(reflect(rho), outgoing edge)
```

Pour chaque état, conserve explicitement :

```text
zero member identity
height
radial position
prime edge index
transition tau
pivot prime
central carrier factor
LEFT/RIGHT labelled contribution
local edge residual
```

Calcule deux chemins :

```text
PATH A = grammar reversal around pivot -> realization on carrier
PATH B = zero reflection in same fiber -> opposite oriented realization
```

Question : quel est le rapport / différence / transformation EXACTE entre les deux résultats ?

Ne cherche pas immédiatement à prouver qu'ils sont égaux.

---

# 9. P6 — CLASSIFIER LA RELATION PIVOT PREMIER ↔ PIVOT CARRIER

Aucune linéarité présupposée.

Si une relation exacte sort de P5, tester formellement :

```text
additivity
homogeneity
multiplicativity under edge composition
affine offset
involution under double reversal
covariance under zero reflection
dependence on edge index
dependence on gamma
dependence on d
```

Seulement si additivité + homogénéité sont PROUVEES, employer le mot `linear`.

Sortie attendue :

```text
PIVOT_RELATION_FORM = exact classification or UNKNOWN
```

---

# 10. P7 — CONTRE-MODELES OBLIGATOIRES

Avant de promouvoir une nouvelle relation, la tester sur des points synthétiques hors ligne,
par exemple :

```text
rho1 = 0.6 + 14 i
rho1* = 0.4 + 14 i
rho2 = 0.7 + 21 i
rho2* = 0.3 + 21 i
```

et sur plusieurs paramètres génériques.

But : distinguer :

```text
GENERIC IDENTITY
TRUE-ZERO-SPECIFIC PROVENANCE
TARGET-STRENGTH CONDITION
```

Règle de classement :

- vraie pour tout `rho` -> infrastructure, pas rigidité ;
- fausse pour tout `d!=0` parce qu'elle contient déjà égalité des défauts -> target-strength ;
- dérivée de vraie zerohood + grammaire/tour et encore compatible localement avec `d!=0` ->
  candidat producteur nonterminal légitime.

Documenter tous les contre-exemples.

---

# 11. P8 — BATTEMENT RELATIF SEULEMENT EN PLAN B

Ne touche à la route dynamique que si la cellule pivot locale ne suffit pas.

Si nécessaire, formaliser proprement :

```text
B = exp(2*pi/(gamma'-gamma))
q(B,rho') / q(B,rho)
```

et prouver :

```text
relative phase = 1
relative radial norm depends on d'-d
unit norm <-> d'=d
constant nonzero d branch remains a countermodel.
```

Classification :

```text
NONTERMINAL SECONDARY CONTROL
```

Ne jamais en faire un deuxième verrou terminal.

---

# 12. EXPERIENCES NUMERIQUES

Créer :

```text
research/tour10eg_pivot_reflection_covariance_20260818/
  REPORT.md
  results.json
  run_experiment.py        # seulement si nécessaire
```

Expériences minimales :

1. contrôler la spécialisation canonique `[5,7,11]` ;
2. imprimer les deux incidences et leur facteur central commun pour plusieurs `rho` génériques ;
3. imprimer les quatre états `rho/reflet × incoming/outgoing` ;
4. comparer PATH A / PATH B sans normalisation cachée ;
5. tester points synthétiques hors ligne ;
6. utiliser les 100 hauteurs de zéros seulement comme contrôle d'implémentation, jamais comme
   preuve de covariance ;
7. si une relation numérique semble linéaire, NE PAS la déclarer linéaire : la transformer en
   identité candidate puis la prouver ou la réfuter symboliquement.

Ne relance pas la récurrence brute du profil de pivot sauf contrôle optionnel explicitement
séparé.

---

# 13. NO-GO ABSOLUS

Ne jamais supposer ou réintroduire :

```text
orientedFidelitySurface
edgeCurvature = 1
localEdgeDefect equality
CommonFactorWeldAt
CentralPivotWeightTransport
CentralPivotResidualZeroBlind
source = reflectedSource
operator normality
self-adjointness
unitarity
raw log mirror
equal gaps on alternating return
rank pairing p_n <-> gamma_n
```

Si une nouvelle propriété est mécaniquement équivalente à l'une de ces conditions, la
classer `TARGET_STRENGTH` et l'abandonner comme producteur.

---

# 14. LIVRABLES LEAN

Si les étapes correspondantes réussissent, créer le prochain module inutilisé sous
`RhGapCriterion/` ; privilégier :

```text
Round26FIPivotReflectionCovarianceAudit.lean
```

mais vérifie d'abord que `Round26FI` n'existe pas déjà.

Le module doit être ajouté au root seulement s'il compile entièrement.

Chaque nouveau théorème doit avoir un commentaire de classe :

```text
IDENTITY
NO_GO
NONTERMINAL_PRODUCER_CANDIDATE
```

Aucun théorème nouveau du module ne doit conclure `RiemannHypothesis`.

---

# 15. DOCUMENTATION A METTRE A JOUR APRES RESULTATS

Mettre à jour, sans effacer le cadre actuel :

```text
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
```

Ne modifier `RH_STRATEGIE_SEMANTIQUE.md`, `RH_STRATEGIE_MATHEMATIQUE.md` ou `CLAUDE.md` que si
un résultat PROUVE change réellement l'architecture ; dans ce cas expliquer précisément le
changement et ne pas réintroduire de snapshot historique comme route active.

---

# 16. RAPPORT FINAL OBLIGATOIRE

Rends un rapport avec exactement ces sections :

```text
HEAD_INITIAL
HEAD_FINAL
WORKTREE_CLEAN
ROOT_BUILD
TARGET_BUILD
SORRY_COUNT
ADMIT_COUNT
AXIOMS

P1_RESIDUAL_ZERO_BLIND_CLASSIFICATION
P2_CANONICAL_TAU_PIVOT_SPECIALIZATION
P3_CHEBYSHEV_LABELLED_ZERO_INTERVAL_IDENTITY
P4_LEFT_RIGHT_TO_CARRIER_BRIDGE
P5_PIVOT_REFLECTION_ACTION
P6_PIVOT_RELATION_FORM
P7_COUNTERMODELS
P8_DYNAMIC_PLAN_B_USED_OR_NOT

TERMINAL_LOCK_COUNT
NEW_TERMINAL_SOCKET_CREATED
ORIENTED_FIDELITY_DERIVED
RIEMANN_HYPOTHESIS_PROVED
FIRST_EXACT_MISSING_EQUALITY_TYPE_IF_ANY
NEXT_SINGLE_ACTION
```

Valeurs attendues sauf découverte réelle contraire :

```text
TERMINAL_LOCK_COUNT = 1
NEW_TERMINAL_SOCKET_CREATED = false
ORIENTED_FIDELITY_DERIVED = false
RIEMANN_HYPOTHESIS_PROVED = false
```

Si tu obtiens réellement `orientedFidelitySurface` sans prémisse ouverte, ne proclame pas RH
avant d'avoir :

1. audité la chaîne de dépendances complète ;
2. vérifié qu'aucun nouvel axiome / `sorry` / `admit` n'est entré ;
3. testé les contre-modèles synthétiques ;
4. lancé le build root ;
5. imprimé les axiomes du théorème terminal ;
6. montré explicitement quelles surfaces 1–32 ont PRODUIT la 33e.
