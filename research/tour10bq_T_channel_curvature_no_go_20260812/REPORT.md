# E044 / Tour 10BQ — audit de la conservation T contre la courbure radiale

```text
EXPERIMENT_ONLY = false
FORMAL_SCOPE_AUDIT = true
LEAN_PREMISE = false
RH_CLAIM = false
```

## Hypothèse attaquée

H-TCURV : « le mode total T étant conservé par la grammaire, la fibre spectrale associée
est constante sous tout changement continu d'échelle; donc A_gamma''(0)=0 ».

## Audit

Le théorème Stage 11 prouve la fermeture de la grammaire, la décomposition T/B/O et les
identités de conservation internes. Il identifie T au résidu de Chebyshev recentré.
En revanche l'invariance du fingerprint spectral de T entre fenêtres est explicitement
classée comme MESURÉE, non prouvée.

Le fichier M.56 confirme que le raccord exact du window arithmétique vers une somme de modes
zéro est une hypothèse `hdecomp` externe, non démontrée, et que le contrôle subexponentiel
`hWT` reste ouvert/target-strength. Le carré `M(Z)=M × scale` ne fournit pas cette décomposition.

Le finite-scale operator Stage 11 n'est pas isométrique : les canaux internes peuvent changer
d'amplitude; seule la conservation algébrique T est exacte. Une invariance continue de
l'amplitude spectrale ne peut donc pas être déduite de la dimension finie ou de la conservation
combinatoire.

## Verdict

```text
T_GRAMMAR_CONSERVATION_EXACT                = YES
T_SPECTRAL_CONTINUOUS_SCALE_FLATNESS         = NOT_PROVED
T_CONSERVATION_IMPLIES_RADIAL_CURVATURE_ZERO = FALSE_INFERENCE
H_TCURV                                      = REJECTED
```

Le bon verrou reste: construire une identité arithmétique indépendante reliant le canal
atomique/dés-lissé à la fibre de hauteur de façon assez forte pour imposer une saturation
radiale, sans introduire `hdecomp`, `hWT`, `A''(0)=0`, `H2=0` ou une condition équivalente
comme hypothèse.
