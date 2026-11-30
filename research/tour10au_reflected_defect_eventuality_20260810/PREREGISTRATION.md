# Tour 10AU — préenregistrement expérimental

## Objet

Tester uniquement la **forme analytique** proposée dans
`RhGapCriterion/Round26AUReflectedDefectEventuality.lean` : pour une paire réfléchie

```text
ρ = β + iγ
σ = 1 - β + iγ,
```

la différence individuelle exacte

```text
Dρ(x) = nontrivialZeroResidueTerm(x,ρ)
      - nontrivialZeroResidueTerm(x,σ)
```

est-elle, pour `β ≠ 1/2`, éventuellement strictement croissante en norme le long des
échelles premières consécutives ?

L'expérience est un **contrôle de falsification et d'algèbre**. Elle n'est jamais une prémisse
de preuve et ne dit rien sur l'existence d'un vrai zéro hors ligne.

## Formule indépendante à contrôler

Avec multiplicité fixée à `1` (une multiplicité positive ne fait que multiplier la norme
carrée par son carré), poser

```text
a = -1 / (ρ(ρ+1))
b = +1 / (σ(σ+1)).
```

Alors, pour `x > 0`, le facteur de phase commun `exp(i γ log x)` disparaît dans la norme et

```text
Q(x) := |Dρ(x)|²
      = A x^(2β) + B x^(2(1-β)) + 2 C x,

A = |a|² > 0,
B = |b|² > 0,
C = Re(a * conj(b)).
```

Sa dérivée candidate est

```text
Q'(x)
 = 2β A x^(2β-1)
 + 2(1-β) B x^(1-2β)
 + 2C.
```

Le script doit calculer `Dρ(x)` directement en arithmétique complexe haute précision ET
`Q(x)` par la forme fermée, puis vérifier leur accord avant tout verdict de monotonie.

## Grille préenregistrée

### β

```text
0.01, 0.10, 0.25, 0.40, 0.49, 0.499, 0.4999,
0.5000,
0.5001, 0.501, 0.51, 0.60, 0.75, 0.90, 0.99
```

### γ

La grille inclut volontairement des contrôles qui ne prétendent pas être des hauteurs de vrais
zéros :

```text
0.001, 0.01, 0.1, 1,
14.134725141734693790457251983562,
21.022039638771554992628479593897,
25.010857580145688763213790992562,
100, 1000
```

Les petites valeurs de `γ` servent à rechercher une éventuelle non-monotonie initiale et donc
à empêcher la promotion abusive d'un énoncé « strict dès x=2 » si seul un énoncé éventuel est
vrai.

## Échelles premières

- les `200000` premiers nombres premiers par défaut ;
- aucune randomisation ;
- un seul processus ;
- `mpmath.mp.dps = 80` ;
- aucune donnée de zéro réelle n'est nécessaire au calcul.

Le coût doit rester très inférieur aux limites CPU du VPS.

## Contrôles obligatoires

### C0 — ligne critique

Pour `β = 1/2`, `ρ = σ`, donc `Dρ(x)=0` identiquement. La stricte monotonie DOIT échouer.

### C1 — symétrie β ↔ 1-β

Les courbes `Q(x)` pour `β` et `1-β` doivent coïncider à l'erreur numérique près.

### C2 — formule fermée

Pour chaque configuration et pour toutes les échelles de contrôle :

```text
|Q_direct(x) - Q_closed(x)| / max(1,Q_direct(x)) <= 1e-60.
```

Tout échec invalide l'expérience avant le verdict.

### C3 — dérivée

Le signe de `Q'(x)` doit être calculé indépendamment. Le script rapporte :

- le dernier indice premier où `Q(p[n+1]) <= Q(p[n])` ;
- le dernier indice où `Q'(p[n]) <= 0` ;
- le premier suffixe observé sur lequel tous les pas sont strictement croissants.

Aucun seuil trouvé numériquement n'est promu en théorème universel.

### C4 — contrôle de portée

Si une configuration `β ≠ 1/2` présente encore des baisses arbitrairement tard dans la fenêtre
préenregistrée, verdict `EVENTUAL_STRICTNESS_NUMERICALLY_CHALLENGED`.

Si toutes les configurations `β ≠ 1/2` deviennent strictes après un rang fini observé, verdict
`EVENTUAL_STRICTNESS_NUMERICALLY_SUPPORTED_NOT_PROVED`.

Si `β=1/2` devient strict, verdict obligatoire `IMPLEMENTATION_INVALID`.

## Sorties

Le script doit écrire dans le même dossier :

```text
summary.json
cases.csv
```

avec au minimum : `beta`, `gamma`, `prime_count`, `last_nonincrease_index`,
`last_nonpositive_derivative_index`, `eventual_suffix_start`,
`max_closed_form_relative_error`, `critical_line_control`, `verdict`.

## Interdictions

- aucune conclusion RH ;
- aucun vrai zéro hors ligne fabriqué comme prémisse ;
- aucune sélection post-hoc de β ou γ ;
- aucune suppression d'un cas négatif ;
- aucune modification des seuils après lecture des résultats ;
- aucune assimilation de validation numérique à une preuve de
  `ReflectedDifferenceEventuallyStrictOnPrimes`.
