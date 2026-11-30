# Tour 10X — RAPPORT

Diagnostic d'identifiabilité, prime-only. Aucune preuve terminale n'est tentée.

## 1. Dérivation (gate du §6)

Avec la normalisation EXACTE du Tour 10T (`h_u(r) = 2 cos(ru) exp(-σ²r²/2)`,
échantillonnage en `u` au pas `du`), pour `ρ = β + iγ` et `δ = β − 1/2` :

```text
r_ρ = γ − i δ
pole_argument(ρ) = γ · du
pole_modulus(ρ)  = exp(δ · du)
```

et pour le réfléchi `1 − conj(ρ)` : même argument, module `exp(−δ·du)`.

```text
δ = 0  → orbite à 2 membres → 1 pôle, module exactement 1
δ ≠ 0  → orbite à 4 membres → 2 pôles de MÊME argument, modules RÉCIPROQUES

GENERAL_COMPLEX_POLE_DERIVATION_VALID = true
EXPERIMENT_LAUNCHED = true
```

## 2. Calibration synthétique préenregistrée

Première exécution : `CONTROL_NEAR_COLLISION` en échec aux trois rungs. Diagnostic
et correction en AMENDEMENT 1 du préenregistrement — le défaut était dans le
préenregistrement lui-même (`ANGLE_TOL_RAD = 1e-3` plus grossier que la séparation
testée `≈ 7e-4 rad`), pas dans le récupérateur. Après correction (tolérance à
l'échelle de la précision des pôles, `1e-6`, plus une assertion de cohérence qui
rend un préenregistrement auto-contradictoire impossible), et avec le contrôle
rendu PLUS exigeant, tout passe aux trois rungs :

```text
SYNTHETIC_ONLINE_SINGLE_PASS  = true
SYNTHETIC_OFFLINE_PAIR_PASS   = true
SYNTHETIC_TWO_HEIGHTS_PASS    = true
SYNTHETIC_NEAR_COLLISION_PASS = true
```

Exemple R5, `δ = 0.03`, `γ = 14.13` : deux pôles récupérés au même argument, de
modules `0.9995741` et `1.0004261`, à comparer à `exp(±δ·du) = exp(±4.26e-4)`.
La réciprocité et la hauteur sont retrouvées aux seuils fixés a priori.

Aucun autre seuil n'a été modifié, et aucun contrôle déjà PASS n'a été rejoué
sous un critère plus faible.

## 3. Signal réel prime-only

```text
R5_STATUS  = stable   6 pôles genuins,  0 groupe multiple, err_max 2.0e-3
R10_STATUS = stable  13 pôles genuins,  0 groupe multiple, err_max 1.4e-3
R25_STATUS = stable  29 pôles genuins,  0 groupe multiple, err_max 1.3e-2
```

Tous les pôles retenus vérifient `|log|z|| ≤ 4.7e-5`. Stabilité vérifiée en ordre
ESPRIT voisin (±5) : le nombre de groupes multiples reste 0.

La séparation genuins/parasites utilise le seuil d'amplitude du Tour 10T
(`amp_threshold = 0.3`), pas un critère nouveau.

## 4. Verdict

```text
A. SAME_HEIGHT_MULTIPLICITY_IDENTIFIABLE

PRIME_ONLY_MEMBER_VS_HEIGHT_CARDINALITY_IS_IDENTIFIABLE = true
```

Signification exacte, et rien de plus : l'histoire première contient
expérimentalement un porteur permettant de distinguer le nombre de membres du
nombre de hauteurs. Le contrôle synthétique montre que le pipeline récupère bien
DEUX membres à une hauteur quand ils existent, n'en fabrique pas quand ils
n'existent pas, et ne confond pas deux hauteurs proches avec une hauteur double.

**Ce n'est pas une preuve de RH.**

## 5. Ce qui est explicitement refusé comme verrou

Les formulations

```text
tous les modules valent 1
un seul pôle par argument
```

sont, appliquées à toutes les hauteurs, équivalentes à « tout membre est point
fixe de la réflexion », donc à la ligne critique. Par E1/E3 du Tour 10W-R2 ce sont
des **ÉNONCÉ DE SORTIE**, pas des verrous intermédiaires. Elles ne sont pas
proposées comme nouveau verrou, et l'observation d'un module proche de 1 sur un
échantillon fini ne conclut rien.

De même, aucune conclusion n'est tirée de :

```text
absence observée de paire  → RH
N hauteurs distinctes      → RH
```

## 6. Portée

Le résultat est un diagnostic d'identifiabilité sur un pipeline existant. Il ne
crée aucune grammaire, aucun classificateur, aucune énergie, aucune route
analytique, et ne modifie pas le pipeline canonique du Tour 10T.
