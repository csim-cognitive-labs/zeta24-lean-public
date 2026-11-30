# Tour 10M — rapport : aucun observable canonique d'orbite avec les prédicats sans paramètre

AUTORITÉ SÉMANTIQUE LUE = true
PREFLIGHT P1–P12 = PASS

## 1. Proposition locale examinée

Existe-t-il une différence exacte, stable et canonique entre les contributions d'orbite des
orbites fixes des vrais zéros connus et celles des paires réfléchies hors ligne fabriquées
uniquement comme contrôles négatifs ?

L'expérience porte sur les contributions d'orbites. Elle ne porte sur aucun placement d'un
membre vers une position première.

## 2. Objets exacts

- orbite fixe : un membre sur la ligne critique est son propre réfléchi, l'orbite a un membre,
  et sa contribution est la contribution successive de ce membre ;
- orbite à deux membres fabriquée : un membre hors ligne et son réfléchi, à la même hauteur,
  et sa contribution est la somme exacte des contributions de ses deux membres.

Domaine : les 47 transitions du domaine exact retrouvé. Hauteurs : les 20 premières du
manifeste certifié. Éloignements fabriqués : 0.25, 0.40, 0.49. Précisions : 80 et 160.

## 3. Prédicats canoniques testés

Seuls des prédicats sans aucun paramètre libre et sans choix arbitraire ont été testés, afin de
n'inventer aucune fonctionnelle :

```text
est_nul
est_reel
est_imaginaire_pur
partie_reelle_positive
partie_imaginaire_positive
```

Un prédicat sépare s'il prend une valeur unique sur toutes les orbites fixes, une valeur unique
sur toutes les paires fabriquées, et que ces deux valeurs diffèrent. Aucune exception n'est
tolérée.

## 4. Décision

```text
DECISION = C_AUCUN_OBSERVABLE_CANONIQUE_EXACT
NOMBRE_DE_SEPARATEURS_PONCTUELS = 0   (aux deux précisions)
PREMIERE_TRANSITION_SANS_SEPARATEUR = 0
PREDICATS_SEPARANT_PARTOUT_ET_STABLES = []
```

Aucun prédicat ne sépare, même à une seule transition.

## 5. La raison exacte de l'échec

Le diagnostic est plus instructif que le verdict.

- `est_nul`, `est_reel` et `est_imaginaire_pur` prennent la MÊME valeur sur les deux classes :
  les orbites fixes et les paires fabriquées y sont indiscernables.
- `partie_reelle_positive` et `partie_imaginaire_positive` prennent les DEUX valeurs à
  l'intérieur de chaque classe : ce qui les fait varier est la hauteur, et non le type
  d'orbite.

Or la hauteur est constante sur une orbite et commune aux deux classes par construction, une
paire fabriquée étant placée exactement à la hauteur de l'orbite fixe qu'elle remplace.

**Le type d'orbite n'est visible dans aucun prédicat canonique sans paramètre de la
contribution d'orbite.**

## 6. Portée exacte

Expérience finie : cinq prédicats, vingt hauteurs, trois éloignements, quarante-sept
transitions, deux précisions. Résultat stable aux deux précisions.

Elle écarte la famille testée et identifie la raison structurelle de l'échec.

Elle n'établit PAS qu'aucun observable n'existe. Elle n'établit aucune impossibilité générale.

## 7. Conséquence sur le plan

L'obligation D reste ouverte. L'observable recherché devrait distinguer le type d'orbite alors
que la hauteur, seule quantité canonique constante sur l'orbite, est commune aux deux classes.

```text
OBSERVABLE_ORBITE_DETERMINE_PAR_LES_PREMIERS_TROUVE = false
TYPE_D_ORBITE_VISIBLE_DANS_UN_PREDICAT_SANS_PARAMETRE = false
IMPOSSIBILITE_GENERALE_PROUVEE = false
RIEMANN_HYPOTHESIS_PROVED = false
TERMINAL_THEOREM_EVALUATION = NOT_RUN
```
