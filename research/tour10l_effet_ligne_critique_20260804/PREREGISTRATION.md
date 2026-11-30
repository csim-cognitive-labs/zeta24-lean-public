# Tour 10L - Effet propre d'un membre hors de la ligne critique

## Objectif

Determiner si, a hauteur egale, la presence de membres hors de la ligne critique produit une premiere difference exacte que la constellation comparable placee sur la ligne critique ne produit pas.

## Hypothese

A hauteur egale, deux constellations comparables qui different uniquement par la presence ou l'absence de membres hors de la ligne critique ne conservent pas necessairement la meme correspondance avec l'histoire des nombres premiers.

## Constellations

Les cinq vrais zeros et leurs symetries sont conserves.

Pour chaque hauteur etudiee, la constellation placee sur la ligne critique ajoute quatre membres comptes separement :

```text
(0.5, +hauteur)
+(0.5, +hauteur)
+(0.5, -hauteur)
+(0.5, -hauteur)
```

Pour chaque hauteur etudiee, la constellation contenant des membres hors de la ligne critique ajoute quatre membres comptes separement :

```text
(gauche, +hauteur)
+(droite, +hauteur)
+(gauche, -hauteur)
+(droite, -hauteur)
```

Les deux constellations conservent le meme nombre de membres, les memes hauteurs, les memes multiplicites, les memes symetries et le meme debut exige. Leur seule difference est la presence ou l'absence de membres hors de la ligne critique.

## Hauteurs

Les hauteurs preenregistrees sont :

```text
les cinq hauteurs des vrais zeros disponibles
100
1000
57 hauteurs deterministes dans l'intervalle ouvert entre la premiere hauteur disponible et 1000
```

Le total est exactement 64 hauteurs distinctes.

## Placements

Les seize placements hors de la ligne critique sont :

```text
(0.49, 0.51)
(0.48, 0.52)
(0.47, 0.53)
(0.46, 0.54)
(0.45, 0.55)
(0.425, 0.575)
(0.40, 0.60)
(0.375, 0.625)
(0.35, 0.65)
(0.30, 0.70)
(0.25, 0.75)
(0.20, 0.80)
(0.15, 0.85)
(0.10, 0.90)
(0.05, 0.95)
(0.01, 0.99)
```

Cela donne 64 constellations placees sur la ligne critique, 1024 constellations contenant des membres hors de la ligne critique et 1024 comparaisons preenregistrees.

## Debut commun

Une comparaison est recevable seulement si les deux constellations retrouvent exactement :

```text
2, 3, 5, 7
```

et les ecarts, transitions, patterns, familles, entrees et sorties, ordre, densite globale et grammaire complete accessibles par les definitions existantes sur ce debut.

## Precision

Toutes les comparaisons sont executees a 160 chiffres. Toutes les comparaisons recevables sont executees a 320 chiffres. Si le calcul principal se termine avant 10 minutes, toutes les comparaisons recevables sont executees a 480 chiffres.

La premiere difference exacte doit rester identique entre les precisions.

## Decisions

Les seules decisions autorisees sont :

```text
EFFET PROPRE OBSERVE DANS LE DOMAINE ETUDIE
EFFET PROPRE NON CONFIRME
PREMIER VERROU TOUJOURS OUVERT
RESULTAT INSTABLE
```
