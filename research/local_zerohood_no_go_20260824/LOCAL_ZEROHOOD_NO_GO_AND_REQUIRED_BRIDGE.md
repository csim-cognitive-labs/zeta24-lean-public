# E28 — No-go de zerohood locale et pont requis

## Statut

Preuve papier structurelle. Ce document n’est pas une expérience et n’utilise aucun résultat numérique.

## 1. Cellule von Mangoldt brute

Pour un premier `p` et un rang `m >= 1`, la cellule dépendant d’un paramètre complexe `s` est

```text
VMCell(p,m,s) = log(p) * exp(-m*s*log(p)).
```

La fonction exponentielle étant entière, `VMCell(p,m,·)` est entière. Elle ne possède donc aucun pôle en un zéro de zeta, sur la ligne ou hors ligne.

Évaluer la cellule en `rho` conserve la partie réelle, la hauteur, la phase, le premier et l’étage, mais ne certifie pas `zeta(rho)=0`. La même expression est définie avec les mêmes propriétés de transport pour tout paramètre complexe qui n’est pas un zéro.

## 2. Conséquence exacte

Le poids `Lambda(p^m)=log(p)` et la cellule locale ne peuvent pas, seuls, produire la provenance de zerohood. Toute construction finie obtenue à partir de cellules entières par des opérations holomorphes reste régulière en `rho`. Pour créer un pôle, elle doit soit recevoir une donnée singulière externe, soit diviser par une fonction qui s’annule en `rho`.

Ainsi, aucun pôle attaché à un vrai zéro ne peut être attribué canoniquement à une cellule individuelle à partir de la seule formule locale.

Ce résultat ne dit pas qu’aucun certificat fini ne peut être extrait d’une identité globale. Il dit que cette extraction doit être un théorème supplémentaire ; elle n’est pas contenue dans `VMCell`.

## 3. Où réside la zerohood certifiée

Si `rho` est un zéro de multiplicité `k`, alors localement

```text
zeta(s) = (s-rho)^k * g(s),   g(rho) != 0,
```

et le logarithmic derivative possède la partie principale

```text
-zeta'(s)/zeta(s) = -k/(s-rho) + regular_part(s).
```

Le résidu `-k`, la position `rho` et la partie principale constituent une donnée locale analytique qui certifie effectivement le vrai zéro. Pour un quartet hors ligne, quatre paquets séparés sont nécessaires, reliés par conjugaison et réflexion mais jamais additionnés.

## 4. Pont requis

Une route recevable doit construire un objet de type conceptuel

```text
ZerohoodCarrier =
  quartet_member_id
  exact rho
  multiplicity
  principal_part_or_residue
  conjugation_partner
  reflection_partner
  provenance_from_continued_prime_channel
```

puis démontrer une application exacte vers une donnée première finie qui conserve ces champs et agit sur le même atome membre-sensible.

Le pont ne peut pas être obtenu en attachant arbitrairement le même résidu à chaque cellule : cela conserverait une étiquette, mais ne démontrerait aucune consommation prime-specific.

## 5. Forme minimale d’une contradiction encore possible

```text
true quartet zerohood
-> four separate principal-part carriers
-> canonical finite prime-side extraction with exact provenance
-> same raw member-sensitive object as the tower cell
-> OFF forces nonzero signed radial separation A
-> extracted prime law forces incompatible property B
-> A and B cannot coexist
```

La tour fournit déjà `A`. E28 établit que `B` ne peut pas provenir du seul atome local entier. Il doit venir d’une extraction zerohood-preserving du canal continué.

## 6. Verdict

```text
INDIVIDUAL_VM_CELL_IS_ENTIRE = true
INDIVIDUAL_VM_CELL_CERTIFIES_ZEROHOOD = false
EVALUATION_AT_RHO_IS_ZERO_SPECIFIC = false
LOCAL_VM_CONTEXT_ALONE_CAN_CARRY_ZERO_POLE = false
FULL_QUARTET_PRINCIPAL_PART_CARRIERS_REQUIRED = true
CANONICAL_FINITE_PRIME_EXTRACTION_FOUND = false
PRIME_SPECIFIC_EXCLUSION_FOUND = false
CONTRADICTION_FOUND = false
RH_PROVED = false
```
