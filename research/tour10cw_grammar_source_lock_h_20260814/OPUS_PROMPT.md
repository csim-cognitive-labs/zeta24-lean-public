# OPUS — TOUR 10CW — SOURCE DE LA GRAMMAIRE AVANT INTRUS

## Mission

Tu travailles sur le repository :

```text
csim-cognitive-labs/neuro-symbolic-consensus
```

Tu travailles **UNIQUEMENT sur `main`**.

```text
INTERDIT : créer une branche.
INTERDIT : travailler sur une branche temporaire.
INTERDIT : réintroduire une stratégie historique supersédée.
```

Au démarrage :

```bash
git fetch origin
git checkout main
git pull --ff-only origin main
git status --short
git rev-parse HEAD
git rev-parse origin/main
```

Exiger :

```text
LOCAL_HEAD = ORIGIN_MAIN
WORKTREE_CLEAN = true
```

La mission n'est PAS de produire beaucoup de nouveaux lemmes. La mission est de résoudre le trou causal suivant :

> **D'où vient la grammaire, pourquoi une structure correspondante apparaît-elle côté zéros indépendamment de la reconstruction depuis les premiers, comment cette structure agit-elle sur la tour harmonique, et quelle loi obligatoire de cette source interdit-elle `Re(rho) != 1/2` ?**

L'objectif terminal reste exactement :

```text
forall rho, IsNontrivialZetaZero rho -> rho.re = 1/2.
```

Écrire :

```text
rho = beta + i gamma
d   = beta - 1/2.
```

`LOCK-H` signifie désormais :

```text
produire une cause indépendante obligatoire qui force d=0.
```

Il ne signifie PAS :

```text
prouver un miroir ;
détecter un intrus ;
prouver une collision de hauteur ;
annuler W par hypothèse ;
annuler N'(1/2,T) par hypothèse ;
faire disparaître une intégrale de bord par hypothèse ;
prouver une propriété déjà équivalente à d=0.
```

---

# 1. Documents obligatoires à lire AVANT toute conclusion

Lire intégralement :

```text
CLAUDE.md
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_EXPERIMENTS.md
research/tour10cv_closure_reaudit_20260814/CLOSURE_REAUDIT.md
research/tour10cv_closure_reaudit_20260814/OPUS_PROMPT.md
```

Les sections normatives les plus récentes sont :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md  §20
docs/RH_STRATEGIE_MATHEMATIQUE.md §18
```

Elles supersèdent toute ancienne formulation plus restrictive de LOCK-H.

Ne pas modifier les cinq prédictions E3 déjà pré-enregistrées. Si E3 est encore exécuté ou complété, ses critères PASS/FAIL restent littéralement inchangés.

---

# 2. Discipline scientifique obligatoire

Chaque résultat doit être classé dans UNE des catégories suivantes :

```text
THEOREM_CONSTRAINT
TRANSPORT_LEMMA
IDENTITY_LEMMA
DETECTOR_EQUIVALENCE
EXACT_NO_GO
EXACT_COUNTERMODEL
TARGET_STRENGTH
EXPERIMENTAL_REJECTION
HYPOTHESIS
```

Définitions :

```text
THEOREM_CONSTRAINT
  réduit réellement les valeurs possibles de d à partir d'une cause indépendante.

TRANSPORT_LEMMA
  transporte une information sans réduire les valeurs possibles de d.

IDENTITY_LEMMA
  réécrit exactement le même contenu sous une autre forme.

DETECTOR_EQUIVALENCE
  détecte d=0, souvent sous forme P <-> d=0, mais n'impose pas P.

EXACT_NO_GO
  ferme une classe précisément typée par théorème.

EXACT_COUNTERMODEL
  exhibe une réalisation de la classe violant la conclusion.

TARGET_STRENGTH
  l'énoncé est déjà équivalent ou immédiatement suffisant pour RH ; il peut être une cible,
  jamais une prémisse non dérivée.

EXPERIMENTAL_REJECTION
  une candidate finie a échoué ; aucune généralisation abusive.

HYPOTHESIS
  piste causale non encore démontrée.
```

Une compilation Lean n'est jamais à elle seule une preuve que l'objet est un `THEOREM_CONSTRAINT`.

---

# 3. Acquis exacts à ne pas redécouvrir comme s'ils étaient nouveaux

## 3.1 Grammaire première

Après les petits premiers :

```text
(Z/6Z)^* = {1,5}
2 états : 1/5 mod 6
4 transitions dirigées
3 familles : 0/2/4
alternance 2/4 après retrait des maintiens
loi de bord / déséquilibre <= 1
patterns / ordre / occurrences
```

Le signe d'état est exactement :

```text
sigma(p) = chi_3(p)
```

La root cause principale déjà identifiée est :

```text
R1 = groupe des unités modulo 6 / caractère réel chi_3.
```

Autre root cause :

```text
R2 = phi est un potentiel ; les changements sont des cobords et télescopent.
```

## 3.2 `M^Z=M`

Sens exact :

```text
zéros
→ formule explicite
→ zerosPrimeCount
→ zerosPrimePosition
→ zerosPrimeGap
→ CompleteGrammarBlock
= grammaire première canonique.
```

Root cause auditée :

```text
R3 = encodeur / transport déterministe / congrArg.
INDEPENDENT_ZERO_INFORMATION = 0.
```

Donc :

```text
M^Z=M
```

NE PROUVE PAS :

```text
grammaire intrinsèque des zéros = grammaire première ;
la même cause produit les deux grammaires.
```

Cette distinction est centrale pour la mission.

## 3.3 Structure intrinsèque actuelle des zéros

Acquis réels :

```text
vrais membres zéros non triviaux
valeur complexe individuelle
multiplicités
symétries
ordre canonique hauteur puis partie réelle
vrais gaps de hauteur
fenêtres consécutives
occupation cellules de Gram
lift entier
S_n = N(g_n)-n-1
S_(n+1)-S_n = c_n-1
W=(N-N0)/2
N'(1/2,T) comme compteur droit analytique existant
```

Cette structure est réelle et intrinsèque.

Mais :

```text
INTRINSIC_ZERO_GRAMMAR_FOUND = false
ZERO_GRAMMAR_EQ_PRIME_GRAMMAR_INDEPENDENT = false
COMMON_ROOT_CAUSE_FOUND = false
```

Ne jamais appeler ces égalités « prouvées » sans un nouveau théorème indépendant.

## 3.4 Tour harmonique

Pour `rho=beta+i gamma` et `P>1` :

```text
towerCharacter P rho = P^(-(rho-1/2))
q = towerCharacter P rho
q^m = étage m
arg(q) = -gamma log P
|q| = P^(-(beta-1/2)) = P^(-d)
|q|=1 <-> beta=1/2
reflection : q -> 1/conj(q)
```

Le rayon est donc un détecteur exact de la partie réelle.

Mais :

```text
|q|=1 <-> d=0
```

est un `DETECTOR_EQUIVALENCE`, pas la cause.

## 3.5 Soudure premiers / tour

Acquis à inspecter dans les sources Lean :

```text
Round26DHTowerSpectralCharacter.lean
Round26DFChebyshevGrammarWelding.lean
Round26DNTwistedTowerCocycle.lean
Round26DPPoleLocalizationControl.lean
```

Thèmes exacts :

```text
primeDirichletWeight = log(p) * p^(-1/2) * towerCharacter
sigma = chi_3
1-2 cross = sigma_n sigma_(n+1)
produit adjacent télescopique
cocycle tordu chi_3 * towerCharacter
idealNorm réunifie les étages split/inert
la déformation radiale agit par un scalaire positif
```

## 3.6 `chi_3` global

Inspecter les fichiers relatifs à DI/DL/DO et les théorèmes existants autour de :

```text
chi_3 primitif conducteur 3
L(s,chi_3)
équation fonctionnelle
involution s -> 1-s
séparation commun / différentiel
```

Ne pas inférer automatiquement que cette structure est la cause des zéros de zêta. C'est une piste à auditer.

## 3.7 Chebyshev DF

Chebyshev est actuellement une soudure exacte entre grammaire locale et canal global premier :

```text
sigma
cross
cobord
erreur Chebyshev
produits télescopiques
poids premiers
```

Question active :

> **Où cette même loi apparaît-elle directement côté zéros, avant toute reconstruction d'un objet premier ?**

---

# 4. Acquis négatifs / scopes à respecter

Le réaudit normatif des clôtures est dans :

```text
research/tour10cv_closure_reaudit_20260814/CLOSURE_REAUDIT.md
```

Ne pas rouvrir comme si elles n'avaient jamais été testées les classes exactes réellement fermées.

Mais ne pas fermer abusivement une route générale.

En particulier :

```text
GENERAL_PSD_ROUTE_CLOSED = false
GENERAL_POSITIVITY_ROUTE_CLOSED = false
GENERAL_RADIAL_ROUTE_CLOSED = false
ENERGY_MELLIN_B4_ROUTE_CLOSED = false
GENERAL_GRAMMAR_ROUTE_CLOSED = false
UNIQUE_PROOF_ROUTE = false
```

Clôtures exactes importantes :

```text
p_k <-> gamma_k par rang                          fermé dans ce scope
transition locale seule -> signe/quadrant zéro   fermé
zeta seule distingue 4 labels                    faux algébriquement
M^Z=M seule -> Re rho=1/2                        fermé comme inférence
jets de bord finis génériques -> compte intérieur fermé
local simple-pole localization -> ligne critique fermé par E4a sur classe analytique
split/inert floor selection -> d=0               fermé par DP/idealNorm
GrammarSpectralTransportCompatibility supposée  TARGET-STRENGTH
```

Le radial comme composant, la positivité générale, l'énergie/Mellin/B4 avec nouvel ingrédient, Hardy-Z/Turing et Q comme canal dérivé restent admissibles.

---

# 5. Ce que tu dois déterminer

Il y a cinq relations distinctes. Pour chacune, produire un verdict exact avec preuves/sources.

## Relation A — source -> grammaire première

Question :

```text
Quelle est la source minimale réellement indépendante de la grammaire première ?
```

Ne pas se contenter d'énumérer des conséquences.

Construire le DAG causal exact des objets :

```text
unités mod 6
chi_3
primitivité
conductor 3
transitions
familles
cobord
Chebyshev
secteurs
L(s,chi_3)
produit eulérien
équation fonctionnelle
tour
```

Pour chaque arête :

```text
THEOREM / IDENTITY / DEFINITION / HYPOTHESIS / MISSING.
```

## Relation B — source -> structure intrinsèque des zéros

Question centrale :

```text
Existe-t-il dans le corpus une construction des vrais zéros/hauteurs/occupations/lift
qui dérive DIRECTEMENT de la même source que chi_3 / la grammaire,
sans passer par zerosPrimeCount/Position/Gap, CompleteGrammarBlock ou un encodeur ?
```

Chercher dans tout le repository, y compris historique et Lean.

Tester notamment, sans s'y limiter :

```text
équation fonctionnelle de zeta
équation fonctionnelle de L(s,chi_3)
primitivité de chi_3
facteurs gamma / conducteur
Hardy-Z / theta
fonction d'argument / Gram
formule explicite mais seulement si elle apporte une information zéro indépendante
produits eulériens / prime powers
tour q^m
```

Si rien n'existe, écrire explicitement :

```text
COMMON_ROOT_CAUSE_FOUND = false
INTRINSIC_ZERO_GRAMMAR_FOUND = false
```

et expliquer le trou précis.

## Relation C — structure intrinsèque des zéros = grammaire première

Ne jamais utiliser `M^Z=M` comme preuve.

Si tu proposes une grammaire intrinsèque zéro, elle doit être construite à partir de vrais objets zéro :

```text
rho
gamma
multiplicité
ordre
Gram/theta/Hardy-Z
fonction d'argument
ou autre objet analytique déjà légitime.
```

Elle doit ensuite satisfaire exactement, ou expliquer pourquoi elle transforme, les structures premières :

```text
2 états
4 transitions
3 familles
alternance
bord/cobord
ordre/patterns si pertinent.
```

Verdicts autorisés :

```text
PROVED_SAME_CAUSE
PROVED_TRANSFORMED_RELATION
COUNTEREXAMPLE
NOT_FOUND
TARGET_STRENGTH
```

Pas de « ça ressemble » comme conclusion.

## Relation D — structure zéro -> tour harmonique

Chercher un pont DIRECT indépendant du transport premier :

```text
intrinsic zero object
→ towerCharacter / q^m / twistedTowerCharacter / idealNorm
```

Le pont doit avoir du contenu zéro indépendant.

Un simple remplacement de `rho` dans une définition de `towerCharacter` est probablement une `IDENTITY_LEMMA` ou un `DETECTOR_EQUIVALENCE`, pas encore une cause.

## Relation E — source/tour -> ligne critique

C'est la seule relation terminale.

Chercher une loi `L` telle que :

```text
L est obligatoire pour un vrai zéro ;
L est dérivée de la source commune ou d'une structure zéro indépendante ;
L est sensible à d ;
L n'est pas construite à partir de l'hypothèse d=0 ;
L n'est pas équivalente à RH par simple réécriture ;
L échoue pour une déformation horizontale non nulle.
```

Alors seulement :

```text
L obligatoire
+ L incompatible avec d != 0
-> d=0.
```

---

# 6. Expérience principale obligatoire : déformation horizontale

Pour chaque candidat sérieux, effectuer l'expérience conceptuelle/formelle :

```text
rho_delta = rho + delta
avec delta réel et gamma fixé.
```

Construire une table :

| Objet / loi | invariant sous delta ? | dépend de d ? | cause indépendante ? | classification |
|---|---:|---:|---:|---|
| unités mod 6 | | | | |
| sigma/chi_3 | | | | |
| transitions/familles | | | | |
| Chebyshev DF | | | | |
| secteurs Dirichlet | | | | |
| L(s,chi_3) / FE | | | | |
| zeta / FE | | | | |
| towerCharacter phase | | | | |
| towerCharacter modulus | | | | |
| q^m | | | | |
| idealNorm | | | | |
| twisted cocycle | | | | |
| Gram/theta/lift | | | | |
| W / N' | | | | |
| énergie/Mellin | | | | |
| toute nouvelle candidate | | | | |

Objectif : trouver **la première loi obligatoire en amont** qui ne tolère pas `delta != 0`.

Ne pas compter comme succès :

```text
|q|=1
W=0
N'=0
boundary integral = 0
ZeroGapRigidity
GrammarSpectralTransportCompatibility
ou un objet défini pour être nul exactement sur d=0
```

sauf si l'égalité elle-même est dérivée d'une cause indépendante nouvelle.

---

# 7. Hypothèse prioritaire à auditer : structure arithmético-spectrale commune

Cette hypothèse est volontairement NON promue :

```text
H-COMMON:
la grammaire première et une structure intrinsèque des zéros
sont deux projections d'une même structure arithmético-spectrale.
```

Éléments qui motivent l'audit :

```text
sigma = chi_3
chi_3 primitif conducteur 3
L(s,chi_3) possède une équation fonctionnelle s -> 1-s
zeta possède la même involution géométrique s -> 1-s
Chebyshev relie la grammaire locale au canal global premier
la tour encode rho par q^m
la réflexion de rho devient q -> 1/conj(q)
```

Travail demandé :

1. Déterminer précisément quelles coïncidences sont tautologiques, lesquelles sont structurelles, lesquelles sont indépendantes.
2. Chercher un objet déjà existant qui contient simultanément :
   - information `chi_3` / grammaire ;
   - information zéro intrinsèque ;
   - dépendance non triviale en `d`.
3. Si aucun objet n'existe, proposer AU PLUS trois constructions candidates minimales, exclusivement à partir d'objets déjà légitimes du corpus ou de structures classiques clairement sourcées.
4. Pour chaque candidate, tenter immédiatement un contre-modèle ou une déformation radiale.
5. Rejeter toute candidate qui n'est qu'une reparamétrisation de `d`.

---

# 8. Rôle d'E3 / E5

Si le matériel E3 est disponible :

```text
NE PAS MODIFIER les cinq prédictions pré-enregistrées.
```

Les colonnes diagnostiques autorisées restent :

```text
DEPENDS_ON_D
DEPENDS_ON_PRIMITIVITY_FE
INDEPENDENT_ZERO_CONTENT
```

La nouvelle analyse causale doit utiliser E3 comme compression des rigidités, pas comme preuve RH.

E5 doit maintenant être compris prioritairement comme :

```text
recherche du premier contenu zéro indépendant
qui soit relié à la source grammaticale
et qui puisse devenir sensible à d sans être un détecteur tautologique.
```

Ne pas limiter E5 a priori à l'énergie si une autre source plus causale apparaît.

---

# 9. Lean : quand formaliser

Ne crée PAS immédiatement une nouvelle série de fichiers Lean.

Ordre obligatoire :

```text
1. audit causal ;
2. candidat indépendant précis ;
3. contre-modèles / déformation ;
4. énoncé mathématique exact ;
5. seulement alors Lean.
```

Si un vrai candidat de théorème apparaît, formaliser des étapes minimales avec :

```text
0 sorry
0 admit
aucune nouvelle axiomatique
axiomes autorisés inchangés : propext, Classical.choice, Quot.sound
```

Compilation exigée pour tout fichier Lean touché :

```bash
lake env lean <file>
lake build
```

Rapporter :

```text
LEAN_VERSION
FILES_TOUCHED
THEOREMS_ADDED
SORRY_COUNT
ADMIT_COUNT
AXIOM_PROFILE
FULL_BUILD
```

Un fichier qui compile mais ne réduit pas `d` reste un lemme/transport/détecteur selon sa classe.

---

# 10. Recherche dans le repository

Faire un audit large, pas seulement des derniers fichiers.

Chercher au minimum :

```text
chi3
chi_3
primitive
functional equation
zetaFunctionalEquation
Hardy
riemannZeta
Gram
theta
argument
winding
zeroSource
CompleteGrammarBlock
zerosPrime
Mellin
energy
Chebyshev
sigma
cross
coboundary
towerCharacter
twistedTowerCharacter
idealNorm
radialDeform
reflection
N'
zeroes_sum
```

Lire l'historique lorsque nécessaire pour éviter de confondre une ancienne fermeture interprétative avec un no-go réel.

Réutiliser le réaudit Tour 10CV.

---

# 11. Livrables obligatoires

Créer sous :

```text
research/tour10cw_grammar_source_lock_h_20260814/
```

au minimum :

```text
OPUS_REPORT.md
CAUSAL_DAG.md
RADIAL_DEFORMATION_AUDIT.md
ZERO_INTRINSIC_GRAMMAR_AUDIT.md
```

Si expériences numériques :

```text
EXPERIMENTS.md
scripts/
results/
```

Si Lean : fichiers source dans l'arborescence formelle habituelle + logs de compilation dans le dossier de recherche.

Mettre à jour si nécessaire, sans contradiction :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
CLAUDE.md
docs/RH_EXPERIMENTS.md
```

La section la plus récente doit explicitement superséder une ancienne phrase incompatible au lieu de laisser deux doctrines concurrentes.

---

# 12. Format obligatoire du rapport final

Le rapport doit commencer par :

```text
STARTING_MAIN_SHA = ...
FINAL_MAIN_SHA = ...
REMOTE_MAIN_SHA = ...
LOCAL_REMOTE_MATCH = true/false
GIT_STATUS_SHORT = ...
BRANCH = main
OTHER_BRANCH_CREATED = false
```

Puis :

## A. Source de la grammaire première

```text
PRIME_GRAMMAR_ROOT_CAUSE_IDENTIFIED = true/partial/false
MINIMAL_ROOT_CAUSES = ...
```

Pour chaque cause : théorèmes exacts, dépendances, absence de circularité.

## B. Grammaire intrinsèque des zéros

```text
INTRINSIC_ZERO_GRAMMAR_FOUND = true/false
INTRINSIC_ZERO_GRAMMAR_INDEPENDENT_OF_TRANSPORT = true/false
```

Donner la construction précise si `true`.

## C. Cause commune

```text
COMMON_ROOT_CAUSE_FOUND = true/false
ZERO_GRAMMAR_EQ_PRIME_GRAMMAR_INDEPENDENT = true/false
```

Aucune promotion sur similarité numérique.

## D. Pont zéro -> tour

```text
ZERO_GRAMMAR_TO_TOWER_BRIDGE_FOUND = true/false
BRIDGE_CLASS = THEOREM_CONSTRAINT / TRANSPORT_LEMMA / IDENTITY_LEMMA / ...
```

## E. Déformation radiale

```text
FIRST_UPSTREAM_LAW_BROKEN_BY_RADIAL_DEFORMATION = <nom ou NONE>
LAW_IS_INDEPENDENT = true/false
LAW_IS_TARGET_STRENGTH = true/false
```

## F. Contrainte terminale

```text
INDEPENDENT_D_CONSTRAINT_FOUND = true/false
RIEMANN_HYPOTHESIS_PROVED = true/false
```

Si `INDEPENDENT_D_CONSTRAINT_FOUND=false`, l'écrire sans ambiguïté et identifier le PREMIER trou causal exact restant.

Si `true`, donner la chaîne complète :

```text
cause indépendante
-> loi obligatoire
-> incompatibilité avec d != 0
-> d=0
-> Re rho=1/2.
```

Chaque flèche doit être un vrai théorème ou une identité autorisée, avec fichier/source.

---

# 13. Interdictions de conclusion

Ne jamais écrire :

```text
« RH est pratiquement prouvée »
« la compilation prouve la contrainte »
« la grammaire des zéros est la même »
« la tour force la ligne critique »
« l'intrus est impossible »
```

sans théorème indépendant correspondant.

Ne jamais transformer :

```text
un constat
une corrélation
une reconstruction
une équivalence détectrice
un échec expérimental
```

en théorème de contrainte.

---

# 14. Critère de réussite du Tour 10CW

Le tour est réussi même si RH reste ouverte, à condition d'obtenir UNE des deux sorties scientifiques propres :

### Succès positif

```text
une source commune indépendante est réellement identifiée
ET/OU
une grammaire zéro intrinsèque est réellement construite
ET/OU
une première loi en amont sensible à d est trouvée et survit aux contre-tests.
```

### Succès négatif

```text
preuve/audit convaincant que le corpus actuel ne contient encore aucune relation causale
entre la source grammaticale et d avant les détecteurs terminal-strength,
avec identification exacte du trou à combler.
```

Dans les deux cas, finir avec une seule prochaine expérience ou un seul prochain théorème prioritaire, choisi parce qu'il attaque directement le premier trou causal restant.
