# Tour 10BA — Validation sémantique million de premiers + cinq zéros

## Statut

```text
OBJECTIF = valider expérimentalement l'énoncé sémantique final avant retour à Lean
PRIME_SAMPLE = 1 000 000 premiers
ZERO_CONTROL = 5 zéros de référence du projet
SYNTHETIC_OFFLINE = contrôle de falsification, jamais présenté comme vrai zéro
PROOF_STATUS = aucune preuve RH revendiquée
B_C_GENERAL = toujours ouverts
```

Références d'entrée :

- census N=1 000 000 : `prime_gap_census_N1000000.json`, SHA256 `d4e30bf6334d9a8f6f6a8ef31ac172994380956145c1a9f40c91694e32f3b604`;
- cinq zéros : `research/five_zero_full_chain_final_audit_20260803/inputs/real_zeros_reference.txt`.

Le script reconstruit indépendamment les 1 000 000 premiers par crible puis vérifie deux signatures du census : le cardinal 1 000 000 et l'alphabet brut de gaps de taille 78.

---

## 1. Contrôle massif de la grammaire première

Après les cas initiaux 2 et 3 :

```text
transitions vérifiées = 999 997
plus petit écart = 2
écarts nuls = 0
familles observées = {0,2,4}
violations des transitions limitées = 0
```

Comptages :

```text
famille 0 = 432 086
famille 2 = 283 956
famille 4 = 283 955

1→1 = 215 873
1→5 = 283 955
5→1 = 283 956
5→5 = 216 213
```

La règle expérimentale est donc satisfaite sur toutes les transitions du million :

```text
0 → maintien
2 → 5→1
4 → 1→5
```

### Contrôle crucial : famille 0 ≠ gap 0

Sur les 432 086 transitions de famille 0 :

```text
plus petit écart brut = 6
plus grand = 150
```

Le passage de famille 0 conserve l'état mais progresse réellement.

Aucun exemple du million n'autorise l'interprétation :

```text
famille 0 = absence de progression.
```

---

## 2. Squelette et patterns

Après suppression des maintenances 0 :

```text
changements = 567 911
2 = 283 956
4 = 283 955
alternance 2/4 = exacte sur toute la suite testée
```

Pour chaque longueur de 1 à 8 transitions, tous les patterns logiquement admissibles par le graphe à deux états sont effectivement observés :

```text
longueur 1 :   4 /   4
longueur 2 :   8 /   8
longueur 3 :  16 /  16
longueur 4 :  32 /  32
longueur 5 :  64 /  64
longueur 6 : 128 / 128
longueur 7 : 256 / 256
longueur 8 : 512 / 512
```

Le pattern :

```text
5 --2→ 1 --4→ 5 --2→ 1 --4→ 5
```

réalisé par les premiers :

```text
5, 7, 11, 13, 17
```

apparaît 48 498 fois sous le mot de familles `2,4,2,4`.

Le pattern avec une famille 0 exactement à la future place de collision :

```text
premiers     = 19,23,29,31,37
écarts       = 4,6,2,6
familles     = 4,0,2,0
états        = 1,5,5,1,1
transitions  = 1→5,5→5,5→1,1→1
```

est entièrement valide.

Sa place de famille 0 est le passage :

```text
23 → 29
écart brut = 6
```

---

## 3. Contrôle des cinq zéros réels

Hauteurs :

```text
14.134725141734693790457251983562470270784257115699
21.022039638771554992628479593896902777334340524903
25.010857580145688763213790992562821818659549672558
30.424876125859513210311897530584091320181560023715
32.935061587739189690662368964074903488812715603517
```

Écarts successifs :

```text
6.887314497036861202171227610334432506550083409204
3.988817941374133770585311398665919041325209147655
5.414018545713824447098106538021269501522010351157
2.510185461879676480350471433490812168631155579802
```

Résultat :

```text
5 membres
4 passages
4 progressions strictes
0 collision de hauteur
détecteur intrus = NON
```

Le contrôle réel ne produit aucune fausse alarme.

---

## 4. Scénario hors ligne synthétique

Le deuxième contrôle est remplacé, uniquement pour tester l'histoire sémantique, par deux membres synthétiques :

```text
β = 0.4
β = 0.6
hauteur commune =
21.022039638771554992628479593896902777334340524903
```

Les autres hauteurs mesurées restent inchangées.

La fenêtre ordonnée contient alors le passage :

```text
z2_offline_left → z2_offline_mirror
```

avec :

```text
écart de hauteur = 0 exactement.
```

Le détecteur local le trouve immédiatement.

---

## 5. Contrôle adversarial : même cardinal

Pour vérifier que la détection ne repose pas seulement sur « un membre de plus », le dernier contrôle non lié est retiré.

On conserve alors :

```text
5 membres
4 passages
```

exactement comme le contrôle réel.

Écarts :

```text
6.887314497036861202171227610334432506550083409204
0
3.988817941374133770585311398665919041325209147655
5.414018545713824447098106538021269501522010351157
```

Résultat :

```text
cardinal identique au contrôle
nombre de passages identique
ordre défini
mais collision exacte au passage d'indice 1
détecteur intrus = OUI
```

Donc la détection expérimentale ne dépend pas du changement de cardinal.

---

## 6. Exercice concret du raccord par rang

Ce test ne prétend pas prouver le raccord canonique. Il exerce exactement la définition sémantique proposée :

```text
passage zéro i ↔ place grammaticale i.
```

### Contrôle réel ↔ pattern 5,7,11,13,17

Les quatre passages zéro sont strictement progressifs.

Les quatre places premières sont strictement progressives.

Résultat :

```text
R11 = accepté sur les 4 places.
```

### Contrôle synthétique à cardinal conservé ↔ même pattern

Au passage d'indice 1 :

```text
passage zéro :
z2_offline_left → z2_offline_mirror
progression = 0

place première :
7 → 11
écart = 4
famille = 4
progression > 0
```

Résultat :

```text
même rang
même nombre de membres
même nombre de passages
mais R11 échoue exactement à l'indice 1.
```

C'est le scénario chiffré de la contradiction sémantique recherchée.

---

## 7. Tentative de réparation par famille 0

On utilise le pattern :

```text
19,23,29,31,37
familles = 4,0,2,0
```

afin que **la place d'indice 1**, celle de la collision synthétique, soit précisément une place de famille 0.

À cet indice :

```text
côté premier :
23 → 29
famille 0
écart brut = 6
progression = OUI

côté zéro synthétique :
z2_offline_left → z2_offline_mirror
écart de hauteur = 0
progression = NON
```

Résultat :

```text
la famille 0 ne répare pas le trouble.
```

C'est le contrôle expérimental le plus important de la nouvelle formulation :

> maintien de l'état n'est pas absence de progression.

---

## 8. Verdict expérimental

```text
P1 progression première                    = PASS
P2 transitions limitées                    = PASS
P3 famille 0 toujours progressive          = PASS
P4 alternance 2/4                          = PASS
P5 patterns longueurs 1..8                 = PASS
Z0 cinq zéros réels sans fausse alarme     = PASS
Z1 intrus synthétique détecté              = PASS
Z2 intrus détecté à cardinal conservé      = PASS
R0 raccord par rang, contrôle réel          = PASS
R1 famille 0 ne peut absorber gap 0         = PASS

ALL_EXPERIMENTAL_CHECKS                     = PASS
```

---

## 9. Ce que l'expérience valide

Elle valide que l'histoire sémantique est **cohérente sur les objets testés** :

```text
prime passage
→ toujours progression positive
→ famille
→ transition
→ pattern

intrus synthétique
→ passage successif réel
→ progression nulle

même place expérimentale
→ incompatibilité immédiate de validité.
```

Elle valide également que la formulation `famille 0 ≠ gap 0` est indispensable et correcte sur le million de premiers testé.

---

## 10. Ce que l'expérience ne valide pas

Elle ne prouve pas les propositions générales B et C du document maître :

```text
B — tout vrai passage zéro doit réaliser exactement une place grammaticale canonique ;
C — cette réalisation doit conserver la validité de progression.
```

Le raccord par rang utilisé ici est un **banc d'essai de la définition**, pas une preuve qu'il est forcé par l'histoire première.

Le verrou pour la prochaine étape reste donc exactement :

> prouver que le raccord canonique réel impose B et C sur les vrais membres, les vrais passages successifs, l'ordre, les patterns et leurs occurrences.

Aucun retour à Lean ne doit élargir ou renommer ce verrou.
