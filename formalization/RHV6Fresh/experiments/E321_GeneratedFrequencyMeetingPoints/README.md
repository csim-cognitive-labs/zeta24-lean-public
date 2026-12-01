# E321 — des écarts exacts vers les fréquences engendrées et leurs points de rencontre (2026-10-16)

Mission de l'auteur : « la seule flèche manquante est celle des écarts exacts vers les fréquences engendrées et leurs points de
rencontre (aucune en dessous d'une demi) ; écrire, côté premiers, que les écarts exacts n'engendrent aucune fréquence à rencontre
sous une demi ; dériver les rigidités dans l'autre sens, premiers vers zéro ». Proposition d'expérience validée (« je valide »).

Sens unique : écarts exacts ⟶ fréquences engendrées ⟶ point de rencontre ⟶ position radiale forcée. Aucun zéro fabriqué, aucun
OFF à une hauteur de zêta ; aucune hauteur publiée n'entre avant la validation finale ; le monde témoin `ζ(s−δ)ζ(s+δ)` et le
contrôle ON (termes exacts des 300 zéros publiés à `β = 1/2`) servent respectivement de contrôle de séparation et de calibration de
la méthode, jamais de source d'inférence sur zêta.

Fichiers : `e321_generated_frequency_meeting_points.py` (357 s, `X = 10⁸`), `e321_output.md` (table et contrôles),
`e321_modes.csv`, `e321_channels.csv`, `e321_metrics.json`, `e321_meeting_points.png`, `e321_channels.png`,
`REGLES_RENVERSEES_E321.md` (règles R1'–R11' et leur statut compilé), `e321_run.log`.

## Résultat (11 PASS, 0 FAIL, 9 mesures)

- **Fréquences engendrées** : vingt modes extraits successivement de la courbe des écarts exacts seule (trois paramètres libres :
  fréquence, pente d'amplitude, phase), relus après nettoyage mutuel ; les vingt sont les vingt premières hauteurs de zêta
  (`|ΔT| ≤ 0,012`, rangs 1 à 20 distincts).
- **Point de rencontre** : la translation `log λ̂` de la rencontre par rapport à la position de la ligne est, à chaque fréquence,
  égale à celle lue sur le contrôle ON par le même pipeline (biais de méthode ; mode 1 : `−1,5·10⁻⁵` sur zêta et sur le contrôle) :
  aucune fréquence engendrée n'a de rencontre sous une demi à la résolution calibrée. Positions radiales exclues par la rencontre
  (borne compilée `meeting_shift_detects`) : `β ≤ 0,495` (mode 1), `0,484`, `0,481`, puis plus faible (la sensibilité de la rencontre
  à `β` est en `1/T²`, compilé : `abs_log_radialFactor_le`).
- **Besoin** : pente d'amplitude `1/2` à chaque fréquence, égale au contrôle ON ; positions exclues par le besoin `β ≤ 0,4992`
  (mode 1) à `0,477` (mode 18).
- **Verrou du couple** : les deux lectures de `β` (rencontre, besoin) concordent à l'erreur calibrée près aux dix-huit fréquences où
  la phase s'inverse.
- **Un seul signal** : le paquet authentique à paire miroir, libre en `β` sur grille, revient à `d̂ ≤ 0,02` sans gain de résidu
  (`≤ 0,01 %`) aux vingt fréquences ; le monde témoin donne `d̂ = 0,08…0,105` et un gain de `0,5 %` à `32 %` (séparation).
- **Porteur dans les écarts** : parts signées des classes d'écart (0 / 2 / 4) dans le signal de chaque fréquence (mode 1 :
  `+0,30 / +0,35 / +0,35`), les classes 2 et 4 (transitions BA et AB) contribuant à l'identique ; aucun canal ne porte seul une
  fréquence ; dans les trois mondes de contrôle côté premiers (rangs seuls, tailles permutées dans chaque classe, tailles permutées
  par blocs de mille) aucune des six premières fréquences de zêta ne survit : le porteur est la suite des tailles exactes dans leur
  ordre.
- **Résolution** : ce qu'une mesure finie établit à chaque fréquence est l'exclusion d'une position radiale assez basse, jamais d'une
  position arbitrairement proche d'une demi (`meeting_shift_blind`).

## Ce que l'expérience établit et ce qu'elle laisse

Établi : la forme exacte de la règle manquante côté premiers (un seul signal, rencontre à la position de la ligne, besoin constant, à
chaque fréquence engendrée), son porteur (tailles exactes et ordre), sa séparation du témoin, sa résolution par fréquence ; les
règles renversées R1'–R11' sont compilées (`Terminal/GeneratedFrequency.lean`, 15 théorèmes, axiomes standard) et composées dans la
chaîne, dont le but devient : le point de rencontre du signal engendré à la fréquence du zéro suivant est à la position de la ligne.

Laissé : cette règle sur tout l'horizon à la fréquence du zéro suivant ; quantifiée sur toutes les fréquences engendrées elle a la
force de RH (`noMeetingBelow_iff_riemannHypothesis`). Aucune mesure finie ne la démontre.
