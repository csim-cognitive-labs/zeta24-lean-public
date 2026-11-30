# Audit externe — `anthropics/zeta-23-lean` et transcripts E2 / E2-pairs

**Date : 2026-08-24**

```text
ROLE = EXTERNAL_METHOD_AUDIT
IMPORTS_PROOF_PREMISES = false
CLAIMS_ZETA23_PROVES_RH = false
```

Sources :

```text
https://github.com/anthropics/zeta-23-lean
README.md
AUDIT.md
formalization.yaml
comparator/README.md
Zeta23/LinAlg/RankTrace.lean
Zeta23/ZeroSide/TightMult.lean
uploaded E2-and-E2-pairs.pdf
uploaded zeta-transcript-explanation.pdf
```

---

## 1. Contradiction recherchée initialement par E2

Le brief part d'une compression finie, prime-computable, de la forme hermitienne de Weil.

Idée initiale :

```text
une paire de zéros hors ligne
→ une direction négative
→ index négatif fini
→ borne prime-side sur cet index
→ borne sur le nombre de paires OFF.
```

Cette direction se révèle structurellement mal orientée : restreindre une forme à un sous-espace peut perdre des directions négatives. L'index négatif du sous-espace donne donc la mauvaise inégalité pour majorer tous les intrus.

Le résultat de recherche important est le retournement de la contrainte.

---

## 2. Le dual qui fonctionne

E2 observe :

```text
on-line zero       -> bloc positif de dimension 1
one off-line pair  -> bloc hyperbolique de signature (1,1)
```

Une paire OFF consomme donc au plus une direction positive alors que Riemann–von Mangoldt compte deux zéros.

Si le côté premiers force beaucoup de directions positives dans la compression finie, ces directions ne peuvent pas toutes être expliquées par des paires OFF : un nombre minimal de vrais points ON devient nécessaire.

La contrainte utile n'est donc pas :

```text
OFF -> False
```

mais :

```text
CAPACITÉ FINIE
+
coût différent des types de blocs
+
comptage total
→ proportion minimale ON.
```

C'est une contradiction de budget/capacité, pas une égalité terme-à-terme.

---

## 3. E2-pairs : pourquoi le terme-à-terme échoue

Le second run cherche à mieux tarifer les paires OFF.

Constats :

- les cross-terms entre sites ont des signes indéfinis ;
- la dominance diagonale par paire est fausse ;
- une paire OFF très serrée devient spectralement presque indiscernable d'un zéro double ON ;
- l'index négatif seul ne peut donc pas payer uniformément chaque paire.

Le progrès vient d'une inégalité jointe :

```text
M = P + Q
P PSD, rank(P) <= r
positive-index(Q) <= b
```

et une relation rang–trace–norme de Frobenius qui tarifie simultanément la partie ON et la partie paire.

Dans `Zeta23/LinAlg/RankTrace.lean` :

```text
c*tr(P) - c^2*r/4 + 2c*tr(Q) - c^2*b <= ||P+Q||_F^2.
```

La force vient du fait que l'on ne cherche plus à contrôler chaque bloc séparément.

---

## 4. Tightness : la partie la plus instructive pour notre programme

`Zeta23/ZeroSide/TightMult.lean` prouve que le certificat est serré sur une famille explicite.

À `c=2` :

```text
simple ON zero
ON double zero
tight OFF pair
```

sont simultanément extrémaux pour les observables consommés.

Conséquence méthodologique :

> si deux mondes différents ont exactement le même coût pour toutes les quantités présentes dans le certificat, aucune meilleure inégalité utilisant uniquement ces quantités ne pourra les séparer.

C'est un vrai théorème de barrière de l'objet, et non un échec de recherche vague.

---

## 5. Méthode de recherche utilisée dans les transcripts

### 5.1 Ledger des échecs

La campagne repart d'un inventaire d'idées déjà testées et classe les survivants comme :

```text
known theorem restated
equivalent to RH
finite numerical check
near-tautology
```

Le ledger sert principalement de liste « ne pas répéter ».

### 5.2 Mondes où RH est fausse

Les briefs imposent des contrôles du type :

```text
Epstein zeta class-number-two
Davenport–Heilbronn
Beurling primes with planted off-line zero
fake Weil polynomial
```

Une proposition qui « prouve trop » doit casser sur l'un de ces mondes.

### 5.3 Forecast avant calcul

Les agents écrivent souvent le résultat attendu avant le run. Cela réduit la possibilité de transformer un artefact numérique en histoire après coup.

### 5.4 Kill-test avant promotion

Le but premier d'une expérience est de casser le candidat.

### 5.5 Dualisation d'un no-go

Le résultat créatif E2 vient d'un renversement :

```text
negative index wrong direction
→ inspect positive index
```

Le no-go devient une information sur le sens de l'inégalité correcte.

### 5.6 Hostile refereeing indépendant

Les grandes claims sont séparées en « joints » et données à plusieurs agents interdits de se lire. Localisation, prime side, algèbre/comptage, « proves too much » sont audités séparément.

### 5.7 Statement/implementation separation

Dans le repo Lean :

```text
trusted Challenge = statements + Mathlib-only dependency closure
untrusted Solution = implementation
Comparator = exact statement identity + permitted axioms + kernel replay
NanoDa = independent kernel replay
```

Ce modèle est directement compatible avec notre framework G13/G14 et renforce l'idée que les futurs sockets/producteurs doivent être certifiés séparément.

---

## 6. Ce que zeta23 ne répond PAS pour nous

Le projet ne fournit pas :

- une exclusion de toute paire OFF ;
- une règle `zero-gap -> contradiction` ;
- une platitude de notre rectangle à deux bases ;
- une grammaire exacte des gaps de hauteur ;
- une fermeture RH de leur propre méthode.

Le repo formalise même un plafond/tightness de sa classe de certificat.

Il serait donc incorrect de réimporter sa matrice ou son inégalité comme « solution » de notre verrou.

---

## 7. Réponse apportée à notre question de méthode

Notre erreur récurrente a été de chercher :

```text
une propriété OFF anormale
→ la même propriété doit être directement fausse côté premiers.
```

L'audit suggère une classe plus générale :

```text
plusieurs propriétés OFF sont chacune admissibles isolément
mais leur coexistence dans le même objet dépasse une capacité finie imposée par les premiers.
```

C'est précisément le schéma désormais nommé :

```text
H-P = FINITE-PAIR-ADMISSIBILITY / CAPACITY CERTIFICATE.
```

---

## 8. Application aux objets déjà présents dans notre dépôt

Le même `LocalizedMirrorPairPrimeWeldCase` porte déjà :

```text
2 distinct mirror rows
same height
same genuine prime column
same prime gap label
same transition label
same pattern label
same grammar weight
different source-sensitive refinement entry
zero-gap trouble in the same constellation
localized prime partnership
one-transition selected block
```

`SemanticPairAssemblyWindow` ajoute :

```text
same start
2-transition assembly window
unique central prime
conditional tau51/tau15 return / odd-floor pivot
```

Nous avons donc déjà les constituants d'un problème de capacité :

> combien de réalisations source-sensitive distinctes, avec quelle progression ordonnée, un même contexte grammatical/retour premier peut-il admissiblement porter ?

La question n'est plus nécessairement une égalité de gaps.

---

## 9. Expériences qui suivent directement de l'audit

### A — CELL CAPACITY

Chercher une borne sur le nombre ou la charge de réalisations source-sensitive distinctes admissibles dans une cellule ayant les mêmes labels premiers.

### B — RETURN CAPACITY

Étendre la cellule à la fenêtre de deux transitions et tester si le retour impose une conservation de charge, de rang ou de dimension effective.

### C — ZERO-PROGRESSION COST

Attribuer à une transition réelle de membre une charge qui s'annule seulement lorsque l'arête est dégénérée ; chercher une borne prime-forced sur la somme/combinaison **finie** de ces charges dans le bloc.

### D — TIGHTNESS

Pour chaque certificat candidat, construire explicitement le monde OFF qui minimise son coût. Si un monde OFF atteint la borne prime-side, le certificat est insuffisant et cette insuffisance doit être enregistrée comme théorème/no-go, pas contournée.

---

## 10. Conclusion

L'apport principal de `zeta-23-lean` à notre recherche n'est pas une formule mathématique importable. C'est une architecture de contradiction :

```text
OBJECT FINI
→ types de réalisations ayant des coûts différents
→ observables prime-forced sur l'objet total
→ inégalité jointe de capacité
→ impossibilité de certaines proportions/configurations
→ preuve du cas d'égalité pour connaître le plafond exact.
```

La traduction projet-native la plus prometteuse est :

```text
mirror pair
+ zero-gap segment
+ pair-sensitive defect
+ same prime labels
+ finite assembly return
→ [FINITE CAPACITY LAW MISSING]
→ OFF configuration inadmissible.
```
