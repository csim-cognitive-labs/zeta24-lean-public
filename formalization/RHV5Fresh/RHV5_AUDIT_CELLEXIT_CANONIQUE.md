# Audit — PCellExitLaw sous la sélection canonique par p_n (2026-09-17)

## Sélection canonique (conséquence de la correction de paradigme)

Le zéro z=(β,T) produit sa Tour complète ; M9 fournit p_n indépendamment ;
la cellule pertinente est l'unique k* avec log I_{k*} ≤ log p_n < log I_{k*+1} :

    k*(z) = ⌊(T·log p_n − arctan(T/β)) / π⌋

Existence et unicité sont triviales (partie entière). Aucune hypothèse n'est
nécessaire pour définir l'état authentique canonique `addressedContacts z k*(z)`.

## Conséquence exacte

Pour un passage consécutif (a,b) avec ancres p_n < p_{n+1} :

    PCellExit(canonique)  ⟺  C⁺_a < C⁻_b  ⟹  p_{n+1} ∉ cellule k*(a) de la Tour de a.

`PCellExitLaw` devient donc une affirmation arithmétique concrète sur les vrais
zéros et les premiers : « aucune cellule de la Tour du n-ième zéro ne contient
deux ancres consécutives ». Largeur de cellule π/T_n ~ (log n)/(2n) ; écart
log(p_{n+1}/p_n) ~ 1/n ; une cellule contient ~ (log n)/2 premiers.

## Test numérique (`audit_cellexit_numeric.py`, mpmath.zetazero, sympy.prime)

120 premiers passages consécutifs de vrais zéros (sur la ligne critique) :

- convention 1-based (ancre p_n) : PCellExit **échoue pour 59/120** passages ;
  premier échec n=6 (p=17,19 ; T=37.59).
- convention 0-based : **échoue pour 57/120** ; premier échec n=17 (p=59,61).

## Verdict

`PCellExitLaw` est **fausse** sous la sélection canonique. Le théorème
`riemannHypothesis_of_cellExitLaw : PCellExitLaw → RiemannHypothesis` reste
correct mais son hypothèse est réfutée numériquement : cette route ne mène pas
à RH.

## Pourquoi aucune variante de cette route ne peut détecter OFF

Tous les objets en aval sont des fonctions continues de (φ_a, φ_b, T, p_n, p_{n+1})
avec φ = arctan(T/β) ∈ (0, π/2). La configuration OFF ne se distingue que par
φ_a ≠ φ_b à T égal ; toute loi vraie sur les paires authentiques (courbe
φ = arctan(2T)) et fausse hors de cette courbe doit mentionner β explicitement —
c'est-à-dire énoncer RH. La seule entrée β-sensible du corpus est la formule
explicite (canal M9a, |x^ρ| = x^β), consommée ici uniquement au niveau des rangs
entiers, où β est intégré. L'exploiter exige un terme d'erreur ψ(x) = x + O(x^{1/2+ε}),
équivalent à RH.
