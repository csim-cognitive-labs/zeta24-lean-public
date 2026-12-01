# Pré-enregistrement E491 : l'obligation au raccord, plafond global et coût exact de la cassure dans une seule inégalité centrée sur `M_n` (2026-12-01)

Écrit avant compilation. Correction d'approche demandée par l'auteur : le plafond global d'Alpöge avec Claude
s'applique au point de rencontre `M_n` ; ce point n'est pas à relier aux autres échelles par une hypothèse d'écarts,
il porte lui-même une obligation. E490 (convexité, corde) fournit l'outil ; E491 l'applique **au raccord**.

Lieu : paquet `formalization/RHClosure` (Lean v4.35.0), fichier `Bridge/StepQ.lean`, importe `Bridge.StepP`.
`New.grh`, `riemannHypothesis`, `RiemannHypothesis` ne sont pas appelés (contrôle `assert_avoids`).

## Lecture, avant compilation

Somme gardée telle quelle. `F(x) = x·R_M(x) + x·log x/φ(M) + c·x = Σ_ν λ(ν)(x/ν − 1)⁺` (E490, P1).
Soit `p` un entier `≥ 1` et `0 < a < p < b`, `θ = (p − a)/(b − a)`.

Le terme `ν = p` vaut `0` en `a` et en `p`, et `λ(p)(b − p)/p` en `b`. Sa part dans `(1−θ)F(a) + θF(b) − F(p)` est
donc exactement `λ(p)/p · (p−a)(b−p)/(b−a)`. Chaque autre terme y a une part `≥ 0` (poids `≥ 0`, profil convexe).

Aucune estimation sur la taille des écarts n'entre dans cette preuve.

Valeur du poids : `λ(p) = Λ(p)·(1 − (p/d))` si `p ≡ 1 mod M`, `0` sinon. Pour `p` premier, `λ(p) = 2·log p` si
`p ≡ 1 mod M` et `(p/d) = −1` ; `λ(p) = 0` sinon. L'énoncé garde `λ(p)` exact ; quand il vaut `0`, l'inégalité
reste vraie et ne porte plus que la convexité.

## Énoncés visés

| # | Énoncé | Source | Réussite |
|---|---|---|---|
| Q1 trace de la cassure | pour `p : ℕ`, `1 ≤ p`, `0 < a < p < b` : `λ(p)/p · (p−a)(b−p)/(b−a) ≤ [(b−p)F(a) + (p−a)F(b)]/(b−a) − F(p)` | E490 P1, `λ ≥ 0` | compilé |
| Q2 obligation au raccord, forme générale | si `R(a) ≤ B_a` et `R(b) ≤ B_b` : `p·R(p) + λ(p)/p · (p−a)(b−p)/(b−a) ≤ [(b−p)·a·B_a + (p−a)·b·B_b]/(b−a) + (b−a)²/(8·φ(M)·a)` | Q1, E490 P3 | compilé |
| Q3 obligation au raccord, plafond d'Alpöge | pour chaque premier `d` de la classe, il existe `x₀` tel que pour tout `p : ℕ` et tous `x₀ ≤ a < p < b` : Q2 avec `B_a = a^{8ε−1/2}`, `B_b = b^{8ε−1/2}` | Q2, `classCeiling` | compilé |
| Q4 aux rencontres | pour tout `n` assez grand : Q3 avec `a = M_n`, `p = M_{n+1}`, `b = M_{n+2}` | Q3, `meetings_tendsto` | compilé |
| Q5 valeur du poids | pour `p` premier, `p ≡ 1 mod M`, `chiK d p = −1` : `λ(p) = 2·log p` ; pour `p ≢ 1 mod M` : `λ(p) = 0` | définition de `lambdaClass` | compilé |
| Q6 indépendance | aucun énoncé ne dépend de `New.grh`, `riemannHypothesis`, `RiemannHypothesis` | fermeture des constantes | passé |

## Règles de lecture, écrites d'avance

* Q3 et Q4 sont des conséquences du plafond d'Alpöge avec Claude : le plafond global, lu au raccord, avec le coût
  exact de la cassure à gauche. Ils ne prouvent rien de plus sur les zéros que leur théorème.
* Q4 ne suppose rien sur les écarts ; le terme `(b−a)²/(8φa)` y figure tel quel, avec les trois rencontres.
* Le coût de la cassure est non nul seulement pour les rencontres `M_{n+1} ≡ 1 mod 18480q` non résidus modulo `d`
  (Q5). Pour les autres, Q4 reste vraie avec `λ = 0`. Je ne formalise pas ici qu'il y a une infinité de telles
  rencontres.
* Ce que E491 ne fait pas : la lecture de la même différence de corde par les zéros (Q475). L'identité spectrale
  de la somme tordue, avec son reste collectif, n'est pas formalisée ; c'est l'étape suivante, pas un acquis.
* Au plus deux essais de compilation. Tout échec est consigné avec ses erreurs exactes.
