# Audit T1/T2 — séparation analytique des canaux grammaticaux

## Portée

Ce document ajoute une analyse universelle au travail G4. Il ne transforme
pas une série formellement définie dans le domaine de convergence absolue en
un prolongement analytique déjà présent dans Lean. Les statuts ci-dessous
séparent précisément l'argument mathématique, sa formalisation actuelle et
le verrou du canal commun.

## T1 — canal orienté

Pour les premiers consécutifs supérieurs à trois, poser `a_n = +1` pour
`1 → 5`, `a_n = -1` pour `5 → 1`, et `a_n = 0` pour les maintiens. Le
télescopage donne, pour tout préfixe,

```text
|Σ_{n=m}^N a_n| ≤ 1.
```

Pour `Re z = σ > 0`, le poids complexe

```text
f_z(t) = log(t) t^(-z)
```

tend vers zéro et possède une variation totale finie sur `[5,∞)`, localement
uniforme lorsque `z` varie dans un compact de `σ > 0`. La sommation par
parties appliquée aux positions croissantes `p_n` donne donc une convergence
normale locale de

```text
H(z) = Σ a_n log(p_n) p_n^(-z).
```

Sur le domaine `Re z > 1`, l'identification avec les secteurs est exacte :

```text
H(z) = D₁₅(z) − D₅₁(z).
```

### Statut

* L'identité finie réelle est compilée par G4 et sa version complexe est
  compilée par `TDD_GrammarAnalyticSeparation.lean`.
* Le passage analytique complexe `Re z > 0` et la convergence normale locale
  ne sont pas encore formalisés dans Lean.
* L'argument est indépendant de RH et ne concerne que le canal antisymétrique.
* Il ne donne aucune continuation du canal commun `Σ D_ab`.

La formulation correcte est donc : **T1 est une déduction analytique à
formaliser**, pas encore un théorème Lean compilé ni une preuve de RH.

## T2 — puissances premières

Dans `Re z = σ > 1/2`, la partie des puissances d'ordre au moins deux,

```text
Q(z) = Σ_p Σ_{k≥2} log(p) p^(-kz),
```

converge absolument et normalement sur les compacts de ce demi-plan. Une
majoration correcte est obtenue par

```text
Σ_p log(p) p^(-2σ) / (1 − p^(-σ))
  ≤ (1 − 2^(-σ))^(-1) Σ_{n≥2} log(n) n^(-2σ).
```

La série de droite converge parce que `2σ > 1`. Les contributions finies des
premiers 2 et 3 dans la partie **première** sont entières. En revanche, leurs
puissances d'ordre au moins deux font partie de `Q` et ne doivent pas être
qualifiées d'entières ; elles sont couvertes par la même holomorphie dans
`Re z > 1/2`.

### Statut

* T2 est un lemme analytique standard à formaliser, non un résultat Lean
  actuellement compilé dans ce dépôt.
* T2 n'exclut aucune singularité du canal premier commun.
* La décomposition complète de `-ζ'/ζ` reste une identité dans son domaine de
  convergence absolue, avec les corrections de petites primes et de toutes
  les puissances.

## Conséquence commune

Dans `Re z > 1/2`, les deux routes isolent le verrou restant :

```text
canal orienté : régularité potentiellement étendue à Re z > 0
puissances    : holomorphie à Re z > 1/2
canal commun  : aucune continuation critique démontrée
```

Une relation entre le canal orienté et le canal commun ne peut pas être
postulée. Elle doit venir des certificats de consécutivité et de divisibilité,
et produire une identité ou une borne nouvelle qui élimine effectivement une
liberté du canal commun.

## Effet sur le programme ON

T1 et T2 ne démontrent pas `J_E = 0 → J_L = 0`. Ils réduisent seulement les
composantes analytiques déjà contrôlées. La conservation ON reste ouverte tant
qu'aucune borne indépendante du canal commun centré n'est obtenue.

## Vérifications à effectuer avant formalisation

1. Formaliser la sommation par parties complexe avec convergence normale locale.
2. Formaliser la majoration géométrique des puissances, y compris les primes 2
   et 3.
3. Relier ces lemmes à la convention exacte de `RemainderRepresentation`.
4. Refuser toute étape qui introduirait directement l'holomorphie de
   `-ζ'/ζ - 1/(z-1)` dans `Re z > 1/2` : ce serait une conclusion de force RH,
   non une hypothèse disponible.

## Rectification additive du 24 octobre — convergence de T1

La mention plus haut de convergence normale de la série originale H est trop forte pour l'argument donné. La preuve détaillée et son majorant de queue figurent désormais dans `GRAMMAR_DIRICHLET_ANALYTIC_STABILITY.md` : convergence **localement uniforme** de H, convergence normale de la série transformée par Abel. Cela suffit à l'holomorphie. Aucune sommabilité des normes des termes originaux dans tout Re z>0 n'est revendiquée.
