# E337 — Reconstruction dans le plan unique du comptage

**Statut : DIAGNOSTIC, PAS UNE PREUVE DE RH, PAS UN PRODUCTEUR PREMIERS → ZÉROS.**

Exécuté le 18 octobre 2026, sur x ∈ [2,100]. Reproduction : `python3 run_e337.py` (numpy, scipy, sympy, mpmath, matplotlib).

## Définitions exactes
- `J₀(x) = Σ_{p^k<x} 1/k`, avec demi-poids à l'égalité.
- `F(x) = li(x) − log 2 + ∫_x^∞ dt/[t(t²−1)log t]`.
- `c_j(x) = −2 Re Ei((1/2+iT_j) log x)`.
- Courbes **dans un seul plan (x, valeur de comptage)** : `F`, `F+c1`, `F+c1+c2`, `F+c1+c2+c3`, `J₀`.

## Protocole et observations
35 atomes de puissances premières jusqu'à 100. Les hauteurs connues `T=[14.134725141734693,21.022039638771555,25.01085758014569]` sont des **entrées externes de validation**, jamais une sortie reconstruite des premiers. Les courbes sont calculées sur 260 abscisses. Le résidu `J₀−F−Σc_j` possède un maximum absolu d'environ **0,870565426** et une moyenne absolue d'environ **0,238985449** sur la grille. Les trois zéros ne suffisent pas à reproduire `J₀` ; le complément est indispensable.

Premiers contacts **réels avec le fond** `c_j(x)=0` :
- Z1 : 2.4401285284, 3.0442280063, 3.7991758026
- Z2 : 2.1150232549, 2.4547478629, 2.8494227925
- Z3 : 2.1275144791, 3.0990370131, 3.5133182370

**Ces contacts Ei ne sont pas les contacts tangentiels canoniques `C_k`.** Leur espacement ne doit pas être injecté sans preuve dans les formules de la Tour.

## Limitations méthodologiques décisives
1. Une détection spectrale rétrospective n'est **pas** une mesure à l'arrivée dans le sens premiers → zéros.
2. `x=0` et `x=1` ne sont pas interchangeables ; `li` et `Ei(ρ log x)` demandent des traitements de singularité/branche. Aucune continuation jusqu'à `(0,0)` n'est prétendue.
3. Les sauts de `J₀` sont exacts dans le calcul, mais la figure utilise un échantillonnage régulier et ne localise pas tous les sauts graphiquement.
4. Les signaux individuels sont calculés à partir des zéros connus ; ils ne constituent pas un nouveau théorème de sélection radiale.
5. L'unicité spectrale de RHV6Fresh n'interdit pas un OFF authentique. Aucun test d'insertion OFF n'est ici interprété comme une preuve de RH.

## Suite indispensable
Construire un producteur arithmétique prospectif sans entrée `T` ni `β`, mesurer la stabilité des contacts Ei **dans le plan du comptage**, formaliser la relation (ou la non-relation) avec les contacts tangentiels, puis comparer fenêtres complètes de méta-patterns. Conserver la distinction producteur/validation.

Les figures `counting_plane.png` et `individual_contributions.png` sont générées par le script ; les données de contrôle figurent dans `samples.csv` et `results.json`.
