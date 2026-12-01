# E185 — certification externe de l'ancre ON (Arb, indépendante de RH ; aucune preuve Lean)

python-flint 0.9.0 ; précision 160 bits. Objet certifié : le zéro le plus bas de la moitié supérieure est simple et sur la ligne.

## 1. Comptage certifié avec multiplicité, deux méthodes

- [PASS] Turing (`arb.zeta_nzeros`) : N(14) = 0 et N(15) = 1 -- N(14) = 0, N(15) = 1.0000000000000000000000000000000000000000000000
    Backlund T = 14.0 : Re ζ(σ + iT) > 0 certifié sur [1/2, 2] (4000 boules) ; θ/π + 1 = [0.4324698021 +/- 1.01e-12] ; entier compatible [0]
    Backlund T = 15.0 : Re ζ(σ + iT) > 0 certifié sur [1/2, 2] (4000 boules) ; θ/π + 1 = [0.5655034014 +/- 4.73e-11] ; entier compatible [1]
- [PASS] Backlund (sans zeta_nzeros) : N(14) = 0 et N(15) = 1

## 2. Changement de signe certifié de Z sur la ligne

- [PASS] Z change de signe sur [14.1, 14.2] (boules disjointes de zéro) -- Z(14.1) = [-0.027463168 +/- 2.32e-10], Z(14.2) = [0.052045272 +/- 2.85e-10]
    racine isolée par bissection certifiée : T₁ ∈ [14.13472514173469 +/- 5.52e-15]
    (une petite valeur ne certifie rien : |ζ(1/2 + 14.134725 i)| = [1.12418e-7 +/- 3.51e-13] est une boule non nulle ; le certificat est changement de signe + comptage total)

## 3. Déduction : l'ancre ON

Comptage total AVEC multiplicité = 1 sur 0 < Im ≤ 15 (deux méthodes) ; un zéro d'ordre impair sur la ligne dans ]14.1, 14.2[ (changement de signe de Z).
Donc : ce zéro est l'unique zéro de la bande 0 < Im ≤ 15, il est simple (total 1), il est sur la ligne, et aucun zéro de la moitié supérieure n'est plus bas.
Dans le vocabulaire du dépôt : le membre canonique de rang 1 (plus bas de la moitié supérieure, `canonicalZero_one_bottom` compilé) a pour position radiale 1/2.
- [PASS] ANCRE ON certifiée hors Lean : le plus bas zéro de la moitié supérieure est simple et sur la ligne (T₁ ∈ ]14.1, 14.2[)

## 4. Portée exacte

- Certificat EXTERNE (Arb, intervalles) : aucun terme Lean ne le porte ; `rZeroRadialPosition (canonicalZero 1).1 = 1/2` reste une hypothèse explicite de chaque fermeture du dépôt.
- Il est une dépendance réelle de toute fermeture : sans lui, les théorèmes `riemannHypothesis_of_first_field`, `riemannHypothesis_of_canonical_insideField`, `riemannHypothesis_of_upper_canonical_insideField`, `riemannHypothesis_of_captivity_onLine`, … ne s'appliquent pas.
- Il ne remplace PAS la contradiction ouverte de la cible TDD (`riemannHypothesis_without_premise`, `_composed`) : l'ancre y est déjà accordée en hypothèse ; ce qui manque là est un exposant admissible du reste lissé strictement sous la position radiale du rang haut.
- Ce certificat ne dit rien des rangs suivants ; il ne transmet aucun régime.

CERTIFICATION_ANCRE=OUI (externe, Arb ; N(15) = 1 par Turing et Backlund ; Z change de signe sur [14.1, 14.2] ; T₁ ∈ [14.1347251417 +/- 3.47e-11]) ; LEAN=NON
contrôles : 4/4 PASS ; 0.7 s
