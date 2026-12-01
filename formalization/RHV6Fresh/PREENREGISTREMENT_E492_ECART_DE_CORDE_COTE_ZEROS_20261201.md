# Pré-enregistrement E492 : l'écart de corde au premier partagé, écrit exactement du côté des premiers, et sa lecture du côté des zéros (2026-12-01)

Écrit avant compilation. Suite de Q475 après E490 (`StepP`) et E491 (`StepQ`).

Lieu : dépôt privé, branche `q475-ecart-de-corde-cote-zeros`, partie de `main` `c1602150`.
Référence vérifiée pour E490 et E491 : commit `2d6594f`. Paquet `formalization/RHClosure`, Lean `v4.35.0`,
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
Dépendance GRH : `lsernau/grh-lean`, révision `72fead102f663d5c7a407964a13dc0cf9d977207`, dossier `grh-compact`,
arbre propre (Apache 2.0, Levent Alpöge avec Claude).

Fichiers prévus : `Bridge/StepR.lean` (côté premiers), `Bridge/StepS.lean` (analyse, côté zéros),
`Bridge/StepT.lean` (assemblage). Au plus deux essais de compilation par fichier.

## 1. La quantité encadrée dans StepQ (lecture, avant compilation)

Somme d'Alpöge avec Claude : `R_M(x) = primeError d M x`, poids `λ(ν) = Λ(ν)·(1 − χ_K(ν))` si `ν ≡ 1 mod M`,
`0` sinon ; `χ_K` est le caractère quadratique modulo `d`. Noyau : `(1/ν − 1/x)⁺`. Termes correctifs :
`− log x/φ(M)` et la constante `− c`, `c = Re logDerivMean(1)`.

`F(x) = x·R_M(x) + x·log x/φ(M) + c·x = Σ_ν λ(ν)·(x/ν − 1)⁺` (E490, P1).

Écart de corde en `a < p < b` : `D[F] = [(b−p)·F(a) + (p−a)·F(b)]/(b−a) − F(p)`.
StepQ (Q1) le minore par le seul terme `ν = p`. Les autres termes sont laissés de côté par une inégalité.

Différence avec la somme de Zeta24 : notre `rawDemand(x) = ψ(x) − x` a le poids `Λ` sur tous les premiers et
le noyau en marche. La somme d'Alpöge a le poids `λ` (classe `1 mod M`, facteur `1 − χ_K`) et le noyau en rampe.

Les coins de `F` sont aux puissances de premiers `ν ≡ 1 mod M` avec `χ_K(ν) ≠ 1`, pas seulement aux premiers.

## 2. Énoncés visés

Noyau en tente, `a < p < b` : `K(t) = (t−a)(b−p)/(b−a)` pour `a ≤ t ≤ p`, `K(t) = (p−a)(b−t)/(b−a)` pour
`p ≤ t ≤ b`, `0` ailleurs.

| # | Fichier | Énoncé | Dépendances attendues | Réussite |
|---|---|---|---|---|
| R1 | StepR | **Identité exacte, côté premiers.** Pour `x` réel, `0 < a < x < b`, `A` entier `≥ b` : `D[F] = Σ_{ν ∈ [1,A], a < ν < b} λ(ν)·K(ν)/ν`. Égalité, pas inégalité. | E490 P1, leur `primeError_eq_sum` | compilé |
| R2 | StepR | Pour `p` entier, `a < p < b` : `D[F] = λ(p)/p·(p−a)(b−p)/(b−a) + Σ_{a<ν<b, ν≠p} λ(ν)·K(ν)/ν`. Q1 en découle. | R1 | compilé |
| S1 | StepS | **Noyau de Peano pour une puissance complexe.** Pour `ρ ∈ ℂ`, `0 < a < p < b` : `[(b−p)·a^ρ + (p−a)·b^ρ]/(b−a) − p^ρ = ρ(ρ−1)·[(b−p)·∫_a^p (t−a)·t^{ρ−2} dt + (p−a)·∫_p^b (b−t)·t^{ρ−2} dt]/(b−a)` | Mathlib seul | compilé |
| S2 | StepS | **Même identité pour `t·log t`** : `[(b−p)·a·log a + (p−a)·b·log b]/(b−a) − p·log p = [(b−p)·∫_a^p (t−a)/t dt + (p−a)·∫_p^b (b−t)/t dt]/(b−a)` | Mathlib seul | compilé |
| S3 | StepS | **Taille du terme d'un zéro dans la tente.** Pour `Re ρ = β ≤ 1`, `0 < a < p < b` : `‖(b−p)·∫_a^p (t−a)·t^{ρ−2} dt + (p−a)·∫_p^b (b−t)·t^{ρ−2} dt‖ ≤ a^{β−1}·[(b−p)·∫_a^p (t−a)/t dt + (p−a)·∫_p^b (b−t)/t dt]` | Mathlib seul | compilé |
| T1 | StepT | **Identité exacte sur la quantité de Q2.** `[(b−p)·a·R(a) + (p−a)·b·R(b)]/(b−a) − p·R(p) = Σ_{a<ν<b} λ(ν)·K(ν)/ν − (1/φ(M))·∫ K(t)/t dt` | R1, S2 | compilé |
| T2 | tous | aucun énoncé ne dépend de `New.grh`, `riemannHypothesis`, `RiemannHypothesis` ; aucun de R1 à T1 n'appelle `classCeiling` ni `eventually_primeError_le_rpow` | `assert_avoids` | passé |

## 3. Lecture du côté des zéros, écrite avant compilation

Fonctions L en jeu. La série de Dirichlet des poids est
`Σ λ(ν)·ν^{−s} = (1/φ(M))·Σ_ξ [−L'/L(s, ξ) + L'/L(s, ξ·χ_K)]`, `ξ` parcourant les caractères modulo `M`.
Interviennent donc les `φ(M)` fonctions `L(s, ξ)` (dont `ξ` principal : pôle en `s = 1`, terme `x·log x/φ(M)`) et
les `φ(M)` fonctions tordues `L(s, ξ·χ_K)` (jamais principales, sans pôle). Pour `M = 1` : `ζ` et `L(s, χ_K)`.

Multiplicités. Dans le paquet externe, `isPolar_primeError` donne le résidu de la transformée de Laplace de
`R(e^v)` en `ρ` : `m(ρ)/(φ(M)·ρ(1−ρ))`, avec `m(ρ) = Σ_ξ [ord_ρ L̃(ξ) − ord_ρ L̃(ξ·χ_K)]`. Un zéro d'une `L(ξ)`
compte positivement, un zéro d'une `L(ξ·χ_K)` négativement.

Formule visée (**non démontrée, c'est le lemme manquant L1**). Le terme de `ρ` dans `x·R(x)` serait
`m(ρ)·x^ρ/(φ(M)·ρ(1−ρ))`. Par S1 le facteur `ρ(ρ−1)` se simplifie, et la formule serait :

`Σ_{a<ν<b} λ(ν)·K(ν)/ν − (1/φ(M))·∫ K(t)/t dt = −(1/φ(M))·Σ_ρ m(ρ)·∫ K(t)·t^{ρ−2} dt + (termes des zéros triviaux)`.

La tente est continue et affine par morceaux : `∫ K(t)·t^{ρ−2} dt` décroît en `1/|ρ|²`, la somme sur les zéros
convergerait absolument dès que `Σ m(ρ)/|ρ|²` converge.

Ce qui existe déjà : notre formule explicite (`Zeta23Port/ExplicitFormula`) porte sur `ζ` seule, sous hypothèses
`EF_lit` et `GammaFacts` ; E486 donne la sommabilité de `m(ρ)‖ρ‖^{−(1+s)}` pour `ζ` seule. Le paquet externe n'a pas
de formule explicite : son argument passe par Landau (`IsPolar.landau`), qui ne lit que des résidus.
Lemme de transfert nécessaire : la formule explicite pour `L(s, ξ)` et `L(s, ξ·χ_K)`, tous `ξ` modulo `M`.

## 4. Le zéro hors ligne au raccord : ce que la lecture prédit

* Q1 (trace de la cassure `≤ D[F]`) est une conséquence de la convexité, démontrée sans hypothèse. La quantité
  totale ne peut pas la violer, avec ou sans zéro hors ligne. Aucune contradiction ne peut sortir de Q1.
* Q2 à Q4 ajoutent le plafond en `a` et en `b`. Les violer, c'est violer le plafond d'Alpöge avec Claude en un
  point : c'est leur théorème, pas une voie indépendante.
* S3 dit plus : le terme d'un zéro `ρ` (et de son miroir) dans l'écart de corde est au plus `a^{β−1}` fois le
  terme principal `(1/φ)·∫ K/t`. À ce niveau la paire seule ne dépasse rien ; elle est dominée par le terme
  principal d'un facteur `a^{β−1}`.

Attendu : **pas de contradiction**. Si R1, S1, S2, S3, T1 compilent, le livrable est l'identité exacte T1, la
taille S3, et l'énoncé exact des lemmes manquants.

## 5. Règles de lecture, écrites d'avance

* R1, R2, S1 à S3, T1 n'utilisent ni le plafond ni le critère de Landau du paquet externe. Ils utilisent ses
  définitions (`lambdaClass`, `primeError`, `logDerivMean`) et son lemme `primeError_eq_sum` (via E490 P1).
* S1 et S3 portent sur un nombre complexe `ρ` quelconque. Ils ne supposent pas que `ρ` est un zéro et ne
  démontrent rien sur les zéros. Le lien entre `ρ` et la somme (L1) reste à démontrer.
* Aucune affirmation sur la somme des autres zéros n'est faite sans preuve.
* Un énoncé qui ne compile pas en deux essais est consigné comme non compilé, avec ses erreurs exactes.
