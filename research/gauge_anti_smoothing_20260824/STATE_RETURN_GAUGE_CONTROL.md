# Contrôle destructif — « même état grammatical => même calibration »

Date : 2026-08-24

## Question

Une tentative naturelle de répondre à Q0 serait :

> la calibration des deux orientations dépend seulement de l’état grammatical `1/5`; lorsqu’un premier retour revient au même état, la même calibration doit être récupérée.

Si cette règle était indépendante et vraie, OFF serait immédiatement exclu car le facteur radial entre le début `M` et la fin `N` d’un retour vaut

```text
(p_N/p_M)^(-d)
```

et ne peut valoir `1` pour `M < N` et `d != 0`.

Cette expérience teste si cette règle possède réellement une spécificité première ou si elle n’est qu’un nouveau socket générique.

## Données

- 200 000 premiers, dernier `2 750 159` ;
- états `p_n mod 6` à partir de `p_2 = 5` ;
- un premier retour est pris entre deux changements successifs : départ dans un état, changement vers l’autre état, puis prochain changement de retour au premier état ;
- nombre de retours : `115 139`.

## Résultat sur vrais premiers

Pour chaque retour et `d != 0`, on mesure

```text
L = |d * log(p_finish/p_start)|.
```

C’est zéro exactement si le facteur radial de retour vaut `1`.

Résultats :

```text
d = 1e-6 : 0 / 115139 zéros ; min L = 2.18e-12
d = 1e-3 : 0 / 115139 zéros ; min L = 2.18e-9
d = 1e-2 : 0 / 115139 zéros ; min L = 2.18e-8
d = 1e-1 : 0 / 115139 zéros ; min L = 2.18e-7
```

Donc le readout détecte OFF sur tous les retours testés.

## Contrôle destructif

On conserve **exactement les mêmes indices et les mêmes labels de retour**, mais on remplace les valeurs premières par la suite strictement croissante

```text
q_n = 1000 + n.
```

Résultat :

```text
d = 1e-6 : 0 / 115139 zéros
d = 1e-2 : 0 / 115139 zéros
d = 1e-1 : 0 / 115139 zéros
```

Le mécanisme survit intégralement à la destruction des valeurs premières.

## Verdict

```text
SAME_STATE_RETURN_READOUT_DETECTS_OFF = true
SAME_STATE_CALIBRATION_IS_PRIME_SPECIFIC = false
PROMOTE_AS_EXCLUSION_LAW = false
CLASSIFICATION = GENERIC_TERMINAL_DETECTOR / FORBIDDEN_AS_PREMISE
```

La règle « même état => même calibration » ne peut donc pas être supposée. Pour rendre Q0 utile, il faut une **raison première indépendante** fixant une calibration commune, ou un observable multi-bloc dont la calibration commune est déjà canonique par construction.

Ce contrôle renforce la doctrine anti-lissage : conserver le trouble ne suffit pas ; la propriété qui l’exclut doit encore être véritablement `prime-forced`.
