# Réaudit ciblé de `anthropics/zeta-23-lean` — global → fini → information OFF

Date : 2026-08-24

## Question

Le dépôt externe contient-il une solution cachée au verrou actuel du projet : transformer une provenance globale de vrai zéro en une contrainte finie qui conserve suffisamment d'information pour distinguer une paire OFF serrée d'un zéro double ON ?

## Verdict

```text
DIRECT_RH_SOLUTION_FOUND = false
GLOBAL_TO_FINITE_METHOD_RELEVANT = true
RADIAL_INFORMATION_PRESENT_BEFORE_COMPRESSION = true
RADIAL_INFORMATION_SURVIVES_USED_CERTIFICATE_STRONGLY_ENOUGH_FOR_RH = false
TIGHTNESS_BARRIER_CERTIFIED = true
```

## 1. Correction importante sur le rôle de `gamma_rho`

Dans `Zeta23/Defs.lean` :

```text
gammaOf(rho) = (rho - 1/2)/i
             = Im(rho) - i (Re(rho)-1/2).
```

Donc `gammaOf` contient à la fois :

```text
hauteur réelle = Im(rho)
défaut radial   = Re(rho)-1/2, comme partie imaginaire de gammaOf.
```

Le vecteur zéro utilisé dans `ZeroSide.lean` est :

```text
u_rho(k) = phiHat(gammaOf(rho) - tau_k).
```

Ainsi le côté zéro **voit bien le défaut radial avant compression**. Le reflet donne le vecteur conjugué :

```text
u_{rho*} = conjugate(u_rho).
```

Il serait donc faux de dire que `zeta-23-lean` ne transporte que la hauteur.

## 2. Où la paire OFF entre dans le certificat fini

La matrice zéro est :

```text
A = sum_rho m_rho u_rho u_rho^T.
```

Pour une paire miroir OFF, `u = x + i y` et `u* = x - i y`, la contribution paire est exactement :

```text
m(uu^T + conjugate(u)conjugate(u)^T)
  = 2m xx^T - 2m yy^T.
```

Donc la paire OFF n'est pas supprimée avant la matrice : elle produit un bloc hyperbolique `positive - negative`.

C'est conceptuellement intéressant pour notre Tour : un défaut radial/orienté peut être injecté dans un objet fini sans être d'abord réduit à un simple comptage.

## 3. Ce que la preuve consomme ensuite

La route `ZeroSide/Mult.lean` et `RankTraceMult.lean` consomme principalement :

```text
trace
Frobenius norm
positive index
rank bounds
multiplicities
number of off-line pairs
Poisson norm bound on evaluation vectors.
```

La contribution OFF est donc ensuite compressée dans des invariants de capacité.

## 4. Barrière de tightness formalisée

`ZeroSide/TightMult.lean` prouve que Lemma R est tight.

À `c=2` :

```text
simple ON atom
ON double zero
OFF tight pair block
```

peuvent être simultanément extrémaux pour les quantités consommées.

Le dépôt dit explicitement que le certificat basé seulement sur ces quantités ne peut pas séparer un zéro double ON d'une paire OFF dans la limite tight.

Donc :

```text
RADIAL INFORMATION ENTERS THE FINITE BLOCK
but
THE USED FINITE INVARIANTS DO NOT RETAIN ENOUGH OF IT TO EXCLUDE ALL OFF PAIRS.
```

## 5. Ce que cela apporte au projet

La vraie leçon n'est pas « utiliser trace/rang ».

La leçon est :

```text
explicit/global analytic source
  -> exact finite zero-side object
  -> finite prime-side estimates
  -> finite inequality
```

Cette architecture montre qu'une contradiction finale n'est pas obligée d'afficher une somme infinie, même si la provenance analytique est globale.

Mais notre certificat fini doit garder une coordonnée que leur compression perd ou ne consomme pas assez :

```text
ordered mirror identity
signed radial defect
oriented direct/reflected gain
phase
true-zero source provenance
prime-power index m
common calibration across scales
```

## 6. Comparaison directe avec notre situation

### `zeta-23-lean`

```text
zerohood/global explicit formula
 -> u_rho(gammaOf rho)
 -> finite Gram/block A
 -> pair hyperbolic block
 -> rank/trace/Frobenius/index
 -> density theorem
```

### notre route recherchée

```text
true zero rho/rho*
 -> C_rho, centered row
 -> q(p,rho)^m / q(p,rho*)^m
 -> Lambda(p^m)*(p^m)^(-rho/-rho*)
 -> global prime channel / pole
 -> exact finite extraction preserving pair orientation/radial data
 -> independent finite exclusion
 -> contradiction
```

## 7. Questions externes encore utiles à auditer

Le prochain Codex doit vérifier si le dépôt externe possède, en dehors de Lemma R :

1. une extraction de principal part/résidu avant compression rang-trace ;
2. une matrice ou forme qui conserve le **signe/orientation** de la paire plutôt que seulement son index ;
3. une quantité finie non tight entre OFF-pair et double-ON ;
4. une construction où le paramètre complexe `gammaOf rho` reste recoverable depuis le certificat fini ;
5. une méthode de localisation d'un terme de formule explicite vers un bloc fini sans confondre les autres zéros ;
6. un contrôle de non-compensation ou une orthogonalité qui pourrait être adapté à notre paquet `(branch,p,m)`.

Si aucune de ces six choses n'existe, statut final externe :

```text
ZETA23_CLASSIFICATION = METHOD_ONLY_NO_DIRECT_CLOSURE
```

## 8. Interdiction d'importation naïve

Ne pas importer comme producteur :

```text
trace-only
Frobenius-only
rank-only
positive-index-only
pair-count-only
```

sans coordonnée anti-tightness supplémentaire.

Toute adaptation doit d'abord construire son contrôle extrémal :

```text
OFF pair d -> 0
vs
ON double zero
```

et démontrer que le nouvel observable les sépare encore.