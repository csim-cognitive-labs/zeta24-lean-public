# Tour 10CX — Audit multi-étages de la tour (q, q², …, q^m)

Question du prompt : la compatibilité à un étage `m` est-elle indépendante ou tautologique,
et deux étages `m ≠ n` donnent-ils deux contraintes indépendantes ?

## 1. Ce que les étages font exactement

```text
towerCharacter_pow_base :  q(P,ρ)^m = q(P^m, ρ)                    Round26DP:148
norm_towerCharacter_pow :  ‖q^m‖ = P^(-m·d)                        Round26DH:147
```

Donc l'étage `m` n'est pas un nouvel observable : c'est **la même équation élevée à la
puissance m**. En module :

```text
log‖q(P,ρ)^m‖ = -m · d · log P.
```

Les données `(m, log P)` n'entrent que par le produit `m·log P`. L'application

```text
(m, P)  |-->  m·log P
```

est une forme LINÉAIRE en une seule inconnue `d`. Un système de N équations
`log‖q^{m_i}(P_i)‖ = -m_i d log P_i` a rang 1 : **toutes les équations sont proportionnelles.**

```text
Q10 : la compatibilité à l'étage m est TAUTOLOGIQUE.
Q11 : deux étages m ≠ n ne donnent PAS deux contraintes indépendantes. Rang exactement 1.
```

## 2. La sélection de parité par χ₃ change-t-elle cela ?

E2 (Round26DO) avait compilé le premier couplage grammaire/rayon :

```text
combined_floor_weight_ne_zero_iff : l'étage m survit  <->  sigma n = 1 OU m pair
inert_radial_grid_ne_split_radial_grid : d ≠ 0 => les deux grilles radiales DIFFÈRENT
```

C'est un couplage réel : la grammaire choisit le **support** des étages (pas 1 pour un
premier scindé, pas 2 pour un inerte). Mais E4a/DP a compilé la correction :

```text
residueDegree n = 1 si sigma n = 1, sinon 2
idealNorm n = (p n)^(residueDegree n)
surviving_floor_eq_tower_over_idealNorm : q^(f·k) = q(N(p))^k
```

En coordonnée de norme idéale, **les deux grilles redeviennent une seule tour**. La
sélection de parité renomme le pas ; elle ne crée pas de seconde équation.

```text
Q13 : idealNorm ne détruit pas une indépendance — il n'y en avait pas.
      Il normalise le SUPPORT, jamais le rayon.
```

## 3. Le cocycle tordu : le bloc ne retient que ses deux bouts

```text
twistedTowerCharacter_block :
  Q N ρ = sigma M · sigma N · q(p N / p M, ρ) · Q M                Round26DN:157
```

Le facteur grammatical `∏(1 - 2·cross n)` **télescope exactement** en `sigma M · sigma N`.
Toute l'information grammaticale intermédiaire du bloc disparaît. Un bloc de longueur
arbitraire porte donc autant d'information qu'un couple d'extrémités : à nouveau rang 1.

## 4. Confirmation numérique (RADIAL_COMPATIBILITY_EXPERIMENT)

À `γ` fixé (14.1347…, 21.0220…, 25.0109…) et `δ ∈ {0, ±0.02, ±0.05, ±0.15, ±0.25, ±0.45}` :

```text
R1 cocycle adjacent          HOLDS  pour tout δ   (résidus ~1e-50)
R2 télescopage de bloc       HOLDS  pour tout δ
R3 loi de puissance q^m      HOLDS  pour tout δ
R4 réflexion                 HOLDS  pour tout δ
R5 normalisation idealNorm   HOLDS  pour tout δ
R6 équation fonctionnelle du témoin symétrique + zéro   HOLDS pour tout δ
R7 ‖q‖ = 1                   BREAKS pour tout δ ≠ 0     <-- DÉTECTEUR
   ζ(ρ) = 0                  BREAKS pour tout δ ≠ 0     <-- HYPOTHÈSE, pas une loi dérivée
```

**Aucune loi en amont ne casse.** La première rupture est le détecteur `‖q‖=1`, qui est par
construction une réécriture de `d = 0` (`norm_towerCharacter_eq_one_iff`).

Classification imposée par §14 du prompt et par docs/RH_STRATEGIE_MATHEMATIQUE §18.6 :

```text
DETECTOR_ONLY  —  pas de CANDIDATE_THEOREM_CONSTRAINT.
```

## 5. Verdict

```text
MULTI_LEVEL_TOWER_COMPATIBILITY_FOUND        = true (elle existe et est exacte)
MULTI_LEVEL_COMPATIBILITY_IS_INDEPENDENT     = false (rang 1, tautologique)
CHI3_PARITY_SELECTION_ADDS_SECOND_CONSTRAINT = false
RADIAL_DEFORMATION_BREAKS_UPSTREAM_LAW       = false
```
