# E032 — Fidélité par préfixes ordonnés

## Statut

```text
PROOF_PREMISE = false
RIEMANN_HYPOTHESIS_PROVED = false
```

Cette expérience ne cherche pas un nouveau détecteur RH. Elle teste une question d'architecture :

> à quel moment le pont zéro→premiers perd-il l'identité et l'ordre individuels, et une famille de sommes préfixes ordonnées suffit-elle à les préserver ?

## Objet testé

Le test utilise la même forme d'entrée individuelle que le Lean :

```text
zeroPrimeStepContribution(ρ,n,k)
=
nontrivialZeroResidueTerm(p(n+k+1),ρ)
-
nontrivialZeroResidueTerm(p(n+k),ρ).
```

Pour les cinq zéros de contrôle, la multiplicité vaut 1 dans le modèle numérique :

```text
nontrivialZeroResidueTerm(x,ρ)
=
-x^ρ / (ρ(ρ+1)).
```

32 vraies colonnes premières sont utilisées, de `5→7` à la transition terminant en `149`.
Répartition des familles : `0:8`, `2:12`, `4:12`.

Le contrôle OFF à cardinal constant contient, dans l'ordre canonique `(hauteur, partie réelle)` :

```text
Z1
A = .4 + iγ2
B = .6 + iγ2
Z3
Z4
```

avec `A` et `B` distincts à hauteur identique.

## Hypothèse testée

Pour une colonne `c`, soit `a_r(c)` l'entrée de la ligne zéro de rang `r`.

On conserve les préfixes ordonnés :

```text
C(0,c) = 0
C(r,c) = a_0(c)+...+a_{r-1}(c).
```

Alors :

```text
a_r(c) = C(r+1,c)-C(r,c)
```

et le profil d'un passage successif vaut :

```text
a_{r+1}(c)-a_r(c)
=
[C(r+2,c)-C(r+1,c)]-[C(r+1,c)-C(r,c)].
```

La somme n'est donc pas lissante si toute la filtration ordonnée est conservée.

## Résultats

### E032-A — récupération de chaque ligne

Sur les 5 lignes × 32 colonnes :

```text
max error = 1.153052900040838477663125e-82
PASS
```

Les différences de préfixes récupèrent chaque entrée individuelle à la précision de calcul.

### E032-B — récupération de chaque passage

Sur les 4 passages adjacents × 32 colonnes :

```text
max error = 1.679839782146567474814214e-82
PASS
```

Les secondes différences de préfixes récupèrent exactement le profil `ligne suivante - ligne courante`.

### E032-C — le total collectif perd l'ordre

Échange des deux lignes `A` et `B` de même hauteur :

```text
différence du total complet par colonne
= 1.317774742903815403043572e-82
≈ 0

différence du préfixe coupant ENTRE A et B
= 0.04624160319238176404818515
```

Après avoir inclus les deux lignes, les préfixes redeviennent identiques à `1.3e-82`.

Donc :

```text
TOTAL = aveugle à l'ordre A/B
PRÉFIXE INTERNE = sensible à l'ordre A/B
```

### E032-D — contrôle par toutes les permutations

Les `5! = 120` permutations des lignes donnent les mêmes totaux complets :

```text
max total error = 2.946633904165239852556654e-82
```

Mais les histoires de préfixes testées sont toutes distinctes :

```text
120 permutations
120 histoires de préfixes distinctes
```

### E032-E — la troncature par hauteur ne sépare pas une collision

Pour la paire `A,B` de même hauteur, les cardinaux atteignables par seuil strict de hauteur sont :

```text
0, 1, 3, 4, 5
```

Le cardinal `2` est impossible : le seuil de hauteur fait entrer `A` et `B` ensemble.

En revanche l'ordre canonique `(hauteur, partie réelle)` les place à deux rangs adjacents distincts et les préfixes `r=2` puis `r=3` les isolent séparément.

Contrôle ON : avec cinq hauteurs distinctes, les comptes progressent normalement `1,2,3,4,5`.

## Conclusion expérimentale

E032 confirme le diagnostic suivant :

```text
TABLE INDIVIDUELLE                       = fidèle
FAMILLE DE PRÉFIXES ORDONNÉS            = fidèle sur le test
TOTAL COLLECTIF DE COLONNE               = perd l'ordre des lignes
TRONCATURE PAR HAUTEUR SEULE             = perd l'ordre interne same-height
ORDRE CANONIQUE + PRÉFIXES               = sépare les membres same-height
```

Le problème actif n'est donc plus correctement formulé comme :

```text
passage zéro i ↔ colonne première i
```

mais comme :

```text
membre zéro       ↔ ligne complète sur les colonnes premières
passage successif ↔ différence de deux lignes adjacentes
ordre             ↔ filtration par préfixes
```

## Verrou restant

L'expérience ne démontre PAS que l'histoire première fournit chaque préfixe ordonné.

Le prochain verrou formel est précisément :

> construire un pont exact entre l'histoire première et `C(r,c)` pour chaque rang `r`, ou démontrer qu'un autre objet déjà compilé permet de récupérer ces préfixes sans passer par le total collectif.

Si ce pont existe, les individus et les passages sont récupérés par différences élémentaires ; le faux raccord arbitraire `Fin K ↔ Fin K` n'est plus nécessaire.

## Artefacts

```text
research/tour10bc_ordered_prefix_fidelity_20260811/run_experiment.py
research/tour10bc_ordered_prefix_fidelity_20260811/RESULTS.json
research/tour10bc_ordered_prefix_fidelity_20260811/REPORT.md
```
