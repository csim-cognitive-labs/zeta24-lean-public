# Pré-enregistrement E525 : la borne locale au premier partagé, sans transport global (2026-12-08)

Écrit avant toute compilation. L'hypothèse de Riemann n'est pas démontrée par nous ; la preuve compilée est celle de
Levent Alpöge, avec Claude. Aucun `sorry`, aucun axiome, aucune hypothèse admise. Référence conservée : E524
(`Bridge/StepBX2.lean`, `q475` avec l'entrée unique `limitAcquired`).

## Consigne reçue (résumé)

Une seule vague de fermeture de Q475. Fixer la Tour `K`, son raccord sortant `p = M_n`, son miroir. Faire travailler sur
la même Tour, le même premier et la même quantité : l'identité terme–contact (E522), la lecture exacte (E524), les lemmes
de comptage et de cassure. En déduire une borne locale en `p`, la comparer à la lecture imposée par la paire ; contrôler
tout reste ; démontrer que tout seuil est franchi au raccord de `K`. TDD : figer le type ; d'abord avec le plafond
d'Alpöge et les identités locales, **sans** `radial_le_of_remainder_growth`, ni RH, ni l'absence de porteur ; ensuite
sans Alpöge, par l'arithmétique du raccord. `LimitAcquired` n'est pas l'objectif. Livrer le théorème terminal ou
l'obstacle précis (type de l'inégalité manquante, identité ou contrôle qui fait défaut), avec l'audit des dépendances.

## 1. Objets fixés (tous compilés)

`K : RHV6Fresh.OffCarrier` ; `n = K.n` est le **rang canonique** du zéro ; `p = sharedPrime K = fnPrimeAtRank (K.n+1)` ;
`β = 1/2 + δ`, `δ = K.radialShift > 0` ; `T` = hauteur du miroir ; `w = mirrorWeight K` ; `t(x)` = terme du miroir ;
`S(x) = smoothedRemainder x = Σ_σ t_σ(x)` (série absolument convergente) ; `O(x) = S(x) − t(x)`.
Lecture OFF au raccord : `‖t(p)‖ = w·p^β` (StepN) ; en contacts : `last_reading_exact` (BX2).
Identité terme–contact : `residueTerm_re_from_lastContact`, `pair_at_sharedPrime_from_lastContact`, `pair_value_exact` (BW2).
Histoire du porteur : `K.hist` (tout zéro de rang `< n` est sur la ligne) ; rien sur les rangs `> n`.

## 2. Le type figé de la borne (inchangé depuis E523/E524)

```lean
def TowerLimitAtJunction (K : RHV6Fresh.OffCarrier) : Prop :=          -- Bridge/StepBX1.lean
  ∃ θ : ℝ, θ < 1 / 2 + K.radialShift ∧
    ‖nontrivialZeroResidueTerm (sharedPrime K) (mirrorIndex K)‖ ≤ mirrorWeight K * sharedPrime K ^ θ
```
et sa forme en contacts `ContactLimitAtJunction K` (BX2). Contradiction déjà compilée : `junction_contradiction_tower`,
`contact_contradiction`. Test local : `theorem localBound (K) : TowerLimitAtJunction K` dont la fermeture transitive
n'atteint ni `radial_le_of_remainder_growth`, ni `RiemannHypothesis`/`riemannHypothesis`, ni aucun `no_off_carrier*`
(vérifié par `assert_avoids`) ; version de référence : `own_ceiling` autorisé ; version finale : `own_ceiling` interdit.

## 3. Prévisions écrites avant exécution (à vérifier, non des conclusions)

P1. Avec les seules identités locales, la borne se réécrit `‖S(p) − O(p)‖ ≤ w·p^θ` : c'est une précision d'annulation
    entre la somme sur les premiers et la somme des autres termes au point `p`. Le plafond en `p` borne `‖S(p)‖`, pas
    `O(p)` ; StepN donne une minoration de `‖O(p)‖`. Prévu : pas de preuve directe ; inégalité manquante = contrôle de `O(p)`.
P2. La lecture réelle de la paire en `p` est `2·Re t(p) = −2·w·p^β·cos(T log p − θ)` ; par l'identité de contact, le
    facteur d'angle est `(β+1)cos(πf) + T sin(πf)`, `f` = fraction de cellule en `p`. Prévu : ce facteur s'annule pour
    une fraction `f₀ ∈ (0,1)` ; la valeur réelle de la paire en `p` n'est donc pas minorée sans connaître `f`.
P3. Seuil. `n` est un rang : la hauteur croît avec le rang (comptage porté), donc `w` décroît comme `1/T²`, tandis que
    `p_{n+1}^β < p_{n+1}`. Prévu : pour tout rang assez grand, l'amplitude de la Tour à son propre premier partagé est
    **inférieure** à celle du premier zéro (sur la ligne) au même point : `w·p^β < w₁·p^{1/2}`. Si c'est démontré,
    aucun seuil de dépassement n'est franchi au raccord de `K`, et toute comparaison de tailles en `p` échoue.
P4. Prédécesseurs : par `K.hist`, chaque terme de rang `< n` a pour norme exacte `w_k·p^{1/2}`. Successeurs : aucune
    position connue. Prévu : la somme des autres ne se borne pas sous l'amplitude de la paire par les normes.
P5. Cassure : le saut de pente de la somme sur les premiers en `p` vaut `log p` ; chaque terme de Tour est dérivable
    en `p`. Prévu : le saut n'impose rien à une famille finie de Tours (énoncé déjà au corpus, canal brut, E437) ; à citer.
Prévision d'ensemble : le théorème terminal par cette voie n'est pas attendu ; livrable probable = obstacle établi par
des énoncés compilés (P2, P3, P4), plus le type exact de l'inégalité manquante (P1).

## 4. Lots (deux modules isolés, aucun fichier existant modifié)

* **BY1 `Bridge/StepBY1.lean` (référence, plafond autorisé, transport global interdit).** (a) réécriture de la borne
  figée par l'identité locale ; (b) essais de preuve directe avec `own_ceiling` au point `p`, consignés ;
  (c) la même quantité lue par les trois outils : valeur réelle de la paire en `p` par le dernier contact, la lecture
  exacte d'E524 et la fraction de cellule (formule fermée) ; (d) P2 (annulation du facteur d'angle, énoncé paramétrique) ;
  (e) type exact de l'inégalité manquante ; `assert_avoids` de `radial_le_of_remainder_growth`, RH, exclusions.
* **BY2 `Bridge/StepBY2.lean` (sans Alpöge).** (a) prédécesseurs exacts par `K.hist` ; (b) comptage : minoration de la
  hauteur par le rang, majoration de `p_{n+1}` ; (c) P3 (amplitude au raccord contre celle du premier zéro) ;
  (d) P5 (citation ou énoncé) ; (e) toute borne locale obtenue ; `assert_avoids` du plafond, de RH, des exclusions.

## 5. Critères

Réussite : `localBound` compilé deux fois (BY1 puis BY2) puis `∀ K, False` par `junction_contradiction_tower`.
Obstacle établi : inégalité manquante avec son type exact, et au moins un énoncé compilé montrant pourquoi le contrôle
fait défaut au raccord de `K` (P2 ou P3). Un énoncé fermé par l'absence de porteur ne compte pas.
