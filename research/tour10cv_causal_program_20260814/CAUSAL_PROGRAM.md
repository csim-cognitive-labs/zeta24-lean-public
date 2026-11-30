# Tour 10CV — Programme causal : de >100 rigidités observées vers la contrainte C

Date : 2026-08-14. Statut : programme de recherche + contrôle externe. Aucun théorème RH.

## 0. Forme cible imposée

```text
REFUSÉ   A_premiers = A_zéros                     (identité, pas cause)
REFUSÉ   A_premiers <-> A_zéros                   (équivalence, pas cause)
REFUSÉ   définition construite pour rendre <-> vrai (M^Z = M par congrArg)

CHERCHÉ  C ==> (A_1..A_n)_premiers   ET   C ==> (A_1..A_n)_zéros
         avec réciproque partielle : reconstruire C depuis plusieurs A_i observés
         et C énoncé dans un TROISIÈME vocabulaire.
```

## 1. Instrument de falsification externe (contrôle négatif réel)

Diamond–Montgomery–Vorhauer, *Beurling primes with large oscillation*, Math. Ann. 334 (2006) 1–36 :
il existe un système de nombres généralisés de Beurling avec

```text
structure multiplicative (produit eulérien)             OUI
N_B(x) = kappa x + O(x^theta),  1/2 < theta < 1         OUI
pi_B(x) = li(x) + Omega(x exp(-c sqrt(log x)))          OUI
zeros de zeta_B sur sigma = 1 - a/log t, aucun à droite OUI  ==> RH FAUSSE dans cet univers
```

Article compagnon : *Beurling primes with RH* (Math. Ann. 2006) — un univers où RH est VRAIE.
Les deux univers existent, donc le couple (produit eulérien, comptage) NE DÉCIDE PAS.

### Ce que le contrôle falsifie — PORTÉE CORRIGÉE (2026-08-14)

Correction de portée. Les deux articles établissent la falsification de la SUFFISANCE du
couple (produit eulérien, bonne loi de comptage), et par extension des proprietes purement
globales de densite. Ils N'ETABLISSENT PAS les autres lignes : celles-ci exigent de
construire les analogues correspondants DANS le systeme de Beurling.

```text
C = multiplicativite / produit eulerien seul       FALSIFIÉ COMME SUFFISANT   (etabli)
C = comptage / densite globale                     FALSIFIÉ COMME SUFFISANT   (etabli)
C = coloriage ±1 arbitraire realisable chez Beurling   TEST E3, NON ETABLI
C = formule explicite seule                            TEST E4, NON ETABLI
C = transport encodeur M^Z = M                         TEST E3, NON ETABLI
                                                       (l'argument congrArg reste valable
                                                        en interne, mais ce n'est pas
                                                        un contre-theoreme de Beurling)
```

Ces trois dernieres lignes sont conservees comme TESTS A EFFECTUER, jamais comme
contre-theoremes certifies.

### Ce que DMV ne peut PAS réaliser

```text
(i)  un coloriage des premiers qui soit la restriction d'un CARACTÈRE COMPLÈTEMENT
     MULTIPLICATIF dont la L-fonction est ENTIÈRE ;
(ii) une ÉQUATION FONCTIONNELLE partagée, de même involution s -> 1 - s.
```

Conclusion de méthode : `C` doit consommer (i) ou (ii). Toute rigidité dont la root cause
est R2/R3/R4 est une manifestation nécessaire, jamais une cause suffisante.

## 2. Candidat C* — énoncé dans un troisième vocabulaire

```text
C* = le corps quadratique K = Q(sqrt(-3)) (entiers d'Eisenstein), avec
     - sa loi de décomposition (Frobenius) : p se scinde dans K  <=>  p = 1 mod 3
     - sa fonction zeta de Dedekind zeta_K = zeta * L(.,chi_3)
```

C* ne parle NI de la grammaire des premiers, NI des zéros de zeta. Il parle de K.

### C* ==> côté premiers

```text
Frobenius en p = symbole quadratique = chi_3(p) = sigma n            (DL compilé)
etats {1,5} mod 6 = type de decomposition (scinde / inerte)
quatre transitions = quatre paires de types consecutifs               (R1 = consequence)
cobord/telescopage = sigma est une valeur de caractere, sigma^2 = 1   (R2 = consequence)
base de Walsh, signe adjacent, secteurs                               (DJ/DK compiles)
```

Ces A_i ne sont plus 25 faits : ce sont 25 corollaires de la loi de décomposition,
laquelle vient de la RÉCIPROCITÉ QUADRATIQUE — un théorème indépendant des deux constats.

### C* ==> côté zéros

```text
grammarCombinedChannel = -logDeriv (zeta * L(.,chi_3))    (DL/DM compilé)
NOTE DE PORTEE : ce qui est compile est le CANAL, pas l'objet zeta_K. L'identification
au zeta de Dedekind des entiers d'Eisenstein est une interpretation mathematique correcte,
PAS un theoreme compile du corpus.
L(.,chi_3) entiere                                        (Mathlib differentiable_LFunction)
equation fonctionnelle de Lambda(.,chi_3), meme involution (Mathlib completedLFunction_one_sub,
                                                            requiert IsPrimitive chi_3)
pole simple du canal combine en un zero droit             (DK/DL/DM compilés)
support des etages / selection de parite                  (DL compilé)
```

### Réciproque partielle — déjà en partie compilée

```text
gaps premiers ordonnes mod 6 --> indicateur de changement --> signe adjacent --> sigma  (CK)
sigma --> chi_3                                                                        (DL)
chi_3 --> K                                                                             (à compiler)
```

Donc `C*` est reconstructible depuis les A_i observés côté premiers : c'est exactement la
réciproque partielle exigée.

## 3. La prédiction discriminante — là où grammaire et rayon CESSENT d'être factorisés

DN a compilé que, À ÉTAGE m FIXÉ, le cocycle se factorise
`[scalaire grammatical sans beta] * [facteur radial sans grammaire]`.
C* prédit que la factorisation TOMBE quand on regarde le SUPPORT en m :

```text
p scinde  (chi_3(p) = +1) : facteur eulerien de zeta_K en p = (1 - p^(-s))^(-2)
                            deux places de norme p    -> pas d'etage log p, MULTIPLICITE 2
p inerte  (chi_3(p) = -1) : facteur eulerien de zeta_K en p = (1 - p^(-2s))^(-1)
                            une place de norme p^2    -> PAS d'ETAGE m=1, marche = 2 log p
```

Autrement dit la grammaire ne choisit pas seulement un signe : elle choisit LE PAS DE LA
TOUR, donc l'ENSEMBLE des rayons disponibles `{p^(-m d)}`. La sélection de parité de DL est
exactement ce fait, vu du côté ℚ.

```text
PREDICTION P1 : grammaire et rayon sont couples par le SUPPORT en m, jamais a m fixe.
                C'est pourquoi toutes les tentatives a m fixe ont echoue (DN, no-go de classe).
```

## 4. Collectes de support à effectuer, ordonnées par pouvoir de décision

```text
E1  compiler IsPrimitive chi_3 puis instancier Mathlib completedLFunction_one_sub
    DECIDE : l'ingredient (ii) est-il disponible dans le corpus ?  COUT : faible
    FALSIFIE SI : chi_3 non primitif ou l'involution differe de celle de zeta.

E2  compiler le facteur eulerien local de zeta_K en p, scinde vs inerte, et l'identifier a la
    selection de parite deja compilee (DL combined_weight_of_chi_neg_one)
    DECIDE : la prediction P1 (couplage grammaire/pas de tour).  COUT : moyen

E3  batterie de deformation numerique : univers contrefactuels
      U0 = vrais premiers ; U1 = Beurling-like avec coloriage +-1 arbitraire ;
      U2 = premiers reels, coloriage aleatoire (chi_3 casse) ;
      U3 = premiers reels, ordre permute
    MESURER pour ~20 rigidites representatives (une par classe R1..R7) : survit / casse.
    DECIDE : la signature d'invariance de chaque rigidite, donc sa root cause reelle,
    par experience et non par lecture d'enonce.  COUT : faible (Python)

E4  test du canal combine sans equation fonctionnelle : la localisation du pole (DK/DL/DM)
    tient-elle dans U1 ?  Si OUI, elle n'est pas discriminante et doit sortir de la liste
    des candidats terminaux.  COUT : moyen

E5  chercher dans le corpus une rigidite dont la manifestation cote zeros N'EST PAS obtenue
    par transport depuis le cote premiers (root cause != R3). Candidat unique identifie a ce
    jour : la couche de TAILLE (grammarZeroModeEnergy = E(v) * exp(2 d U)).
    DECIDE : existe-t-il un second pont independant ?  COUT : faible (audit cible)
```

## 5. Statut

```text
CONTROLE_EXTERNE_DMV                    = etabli, cite
C_CANDIDAT                              = K = Q(sqrt(-3)) / zeta_K = zeta * L(chi_3)
C_SURVIT_AU_CONTROLE_DMV                = oui (ingredients (i) et (ii) hors de portee de DMV)
RECIPROQUE_PARTIELLE                    = partiellement compilee (CK -> DL)
PREDICTION_DISCRIMINANTE_P1             = support en m, non teste
E1..E5                                  = a executer
RIEMANN_HYPOTHESIS_PROVED               = false
```

---

# Résultats E4a et correction de E2 (2026-08-14, module Round26DP)

## E4a — VERDICT : la localisation du pôle est éliminée comme cause terminale

Audit du code : `Round26DK` ne consomme QUE `zeta rho = 0` et `F` analytique non dégénérée.
Ni équation fonctionnelle, ni primitivité, ni multiplicativité.

```text
meromorphicOrderAt_neg_logDeriv_eq_neg_one_of_zero   COMPILED
  toute G analytique en rho, d'ordre fini, s'annulant en rho  ==>  pole simple.
  C'est un fait de MEROMORPHIE, pas d'arithmetique.

exists_offLine_pole_localization                    COMPILED
  temoin entier explicite, zero en 3/4 + i, donc re != 1/2,
  satisfaisant EXACTEMENT la conclusion de DK/DL.
```

```text
« localisation exacte d'un pole simple ==> ligne critique »   REFUTÉ SUR LA CLASSE ENTIERE
```

Témoin arithmétique correspondant : DMV fournissent un vrai système de Beurling (produit
eulérien, `N_B(x) = kappa x + O(x^theta)`) avec une infinité de zéros hors ligne ; le
théorème générique ci-dessus s'y applique verbatim. Le témoin Lean est le contre-modèle
exact, le témoin DMV sa réalisation arithmétique.

E4b NON EFFECTUÉ, et volontairement : construire un canal tordu de Beurling avec sélecteur
`(1 + eps_p^m)/2` exigerait de supposer sa continuation méromorphe ou de fabriquer une
pseudo-L, donc d'injecter le résultat dans le contrôle.

## Correction de E2 — sa cause primitive est plus basse que K

E2 n'utilise que `sigma dans {+1,-1}` et le sélecteur `(1 + sigma^m)/2`. Ni primitivité, ni
multiplicativité complète, ni équation fonctionnelle. Le sélecteur générique est déjà
compilé dans DL.

Normalisation par la norme idéale, compilée dans DP :

```text
f(p) = 1 si scinde, 2 si inerte             residueDegree
N(p) = p^f(p)                                idealNorm
etages survivants  m = f(p) k
q_p^m = N(p)^(-k d) e^(-i gamma k log N(p))  surviving_floor_eq_tower_over_idealNorm
deformation radiale : scalaire reel > 0      towerCharacter_idealNorm_radialDeform
```

Donc, dans la coordonnée de norme idéale, les deux grilles REDEVIENNENT la même tour et le
no-go de classe de DN s'applique VERBATIM. La grammaire fixe le DEGRÉ RÉSIDUEL, donc le pas
de la tour vue sur les premiers rationnels ; elle ne fixe toujours pas `d`.

```text
LECTURE CORRIGEE DE E2 :
  raccord exact  chi_3(p) -> f(p) -> log N(p) -> tour harmonique
  PAS une loi imposant d = 0.
```

## E3 — prédictions PRÉ-ENREGISTRÉES (avant exécution)

```text
P-E3-1  E2 SURVIT sous U2 (coloriage aleatoire ±1)   : simple selecteur de parite
P-E3-2  E2 local SURVIT sous U3 (ordre permute)      : selection attachee au signe local
P-E3-3  lois transition/gap/ordre CASSENT sous U3
P-E3-4  M^Z = M et les transports doivent etre testes SEPAREMENT des proprietes
        intrinseques de hauteur
P-E3-5  E1 est ABSENT de U1/U2/U3 sauf introduction reelle d'un caractere primitif
        avec son equation fonctionnelle
```

E3 devient un outil de COMPRESSION CAUSALE des rigidités inventoriées (RIG-001…RIG-172,
dont beaucoup sont explicitement détecteurs / équivalences / no-go / transports et ne
doivent donc pas être comptées comme causes indépendantes), et non un outil de décision
terminale.

```text
E4a = EXECUTE, VERDICT NEGATIF SUR LA LOCALISATION DU POLE
E4b = NON EFFECTUE (refus d'injecter le resultat dans le controle)
E2  = RELU comme raccord, sur-lecture corrigee et compilee
E3  = PRE-ENREGISTRE, a executer
RIEMANN_HYPOTHESIS_PROVED = false
```
