# Pré-enregistrement E520 : ce que la limite locale doit alimenter — vitesse exigée et localisation (2026-12-05)

Écrit avant compilation des modules. Suite d'E519, dépôt privé, `main` `e13602e4`.
L'hypothèse de Riemann n'est pas démontrée par ce travail. La preuve est de Levent Alpöge avec Claude.

## Rectification d'E519 (lecture, pas énoncés)

Une relecture externe du commit `e13602e4`, vérifiée ici dans Lean (fichier d'essai, `EXIT=0`, supprimé), impose
trois rectifications. Les énoncés d'E518–E519 restent vrais ; c'est leur portée qui était mal dite.

1. **Le rang d'un porteur est unique** (`K.n = K'.n` pour deux porteurs : `hist` de l'un contre `low` de l'autre).
   Les formes « pour tout porteur `K` de rang `≥ n₀` » d'E518–E519 portent donc sur **au plus un nombre réel**.
   Pour un porteur fixé, le raccord `p = fnPrimeAtRank (K.n + 1)` est fixé ; un énoncé `∃ C` ou `∃ n₀(ε)` en ce
   point n'apporte rien. Le contenu d'E519 est le comportement à grande échelle (`x → ∞`), pas une contrainte au
   raccord du porteur.
2. **Limite nulle et dépassement coexistent, mêmes `d` et `M`.** Vérifié : pour tout porteur `K` et
   `1/2 < β' < β < Re ρ`, il existe `d ≡ 9239 (mod 18480)` avec à la fois
   `∀ C > 0, ∀ X, ∃ x ≥ X, C·x^(β'−1) < primeError d 18480 x` (StepBG) et `primeError d 18480 x → 0` (StepBT5).
   Aucune contradiction : le seuil dépassé tend lui-même vers 0.
3. **« Une vitesse, même faible » n'est pas un objectif de fermeture.** Le critère compilé
   (`own_no_zero_of_primeError_le`, StepAM) exige `∀ᶠ x, primeError d M x ≤ x^(β−1)` avec `1/2 < β < Re ρ`, pour le
   `d` qui empêche l'annulation du résidu. Une décroissance en `1/(log x)^A`, pour tout `A`, ne le fournit pas.
   L'échelon « L3 = région sans zéro classique » annoncé après E519 est **retiré comme étape de fermeture** ; il
   ne pourrait être consigné que comme résultat quantitatif distinct.

## Les deux types Lean à alimenter

Notations : `K : RHV6Fresh.OffCarrier`, `ρ := zeroPoint (mirrorMember K.zero)`, `M := 18480 * 1`,
`p := fnPrimeAtRank (K.n + 1)`.

**(G) Voie globale.** Lemme manquant, type exact :

```lean
def CeilingAtExponent (K : RHV6Fresh.OffCarrier) : Prop :=
  ∃ β : ℝ, 1 / 2 < β ∧ β < (RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember K.zero)).re ∧
    ∀ d : Nat.Primes, d = (9240 * 1 - 1 : ZMod (18480 * 1)) →
      (∀ (ξ : DirichletCharacter ℂ (18480 * 1)) (s : ℂ), β ≤ s.re →
          |s.im| ≤ |(RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember K.zero)).im| →
          entireL (quadTwist ξ d) s ≠ 0) →
      ∀ᶠ x in Filter.atTop, primeError d (18480 * 1) x ≤ x ^ (β - 1)
```

À compiler : `CeilingAtExponent K → False` (par StepAM/StepBG, critère à nous). `CeilingAtExponent` n'est pas
admis ; c'est le nom du chaînon. Constat écrit d'avance : par la formule explicite, un tel plafond équivaut à
l'absence de zéro des `entireL χ` de partie réelle `> β` — l'exclusion cherchée. Les seules preuves connues qui
ne tournent pas en rond sont celle d'Alpöge ((⋆), externe, 30 069 théorèmes) ; la voie globale à nous revient à
la re-démontrer. Elle reste en pause.

**(L) Voie locale, prioritaire.** Au point fixé `p`, toute inégalité utile doit être **explicite en les données
du porteur** (aucun `∃ C`, aucun « pour `x` assez grand »). Forme cherchée :

```lean
-- minoration imposée par la Tour du porteur, lue au raccord
theorem lower_at_junction (K) : F K < Q K
-- majoration arithmétique de la même quantité au même point
theorem upper_at_junction (K) : Q K ≤ F K
```

où `Q K` est l'une des trois quantités déjà écrites au raccord — écart de corde (E492, `chord_term_eq_tent`, T1),
valeur au raccord (E495, AA4), pente sortante (E500, StepAN) — et `F K` une expression fermée en `(β, T, p)`.
Ou bien un lemme de transport : du témoin `x` de StepBG et de son dernier point de poids (StepAP) vers `p`.

## Modules

| Module | Contenu | Agent |
|---|---|---|
| `Bridge/StepBU1.lean` | rectifications 1–2 compilées (`offCarrier_rank_unique`, `excess_and_zero_limit_coexist`) ; `CeilingAtExponent`, `no_offCarrier_of_ceilingAtExponent` | (interne) |
| relevé `RELEVE_E520_LIEN_TOUR_RACCORD_20261205.md` | recherche dans l'historique (E492, E495, E500, résultats sur les Tours : E445–E456, E476–E477, E491) du premier énoncé qui relie la dernière lecture du même porteur à `Q K`, avec signe et taille ; hypothèses et fermeture transitive vérifiées ; raccord compilé s'il existe (`Bridge/StepBU2.lean`), sinon type Lean exact du premier lemme manquant et énoncés historiques proches | (interne) |

## Règles de lecture, écrites d'avance

* Si le relevé ne trouve aucun énoncé explicite au point `p` : le dire, donner le type du premier lemme manquant.
  Ne pas remplacer par un énoncé asymptotique.
* Doctrine en vigueur : jamais « amplitude ↔ variation de rawDemand par cellule » comme porteur de la
  contradiction ; contacts ≠ position des premiers ; un plafond global s'applique au point de rencontre.
* Aucun `sorry`, axiome, sortie fabriquée ; échecs consignés ; RH non revendiquée.
