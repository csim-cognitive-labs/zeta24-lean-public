# E322 — reconstruction du comptage des premiers autour de li(x) (2026-10-16)

Reprise de E321 sur les quatre points de l'auteur (vérification : `../E321_GeneratedFrequencyMeetingPoints/VERIFICATION_E321_20261016.md`) :
« partir de li(x), ajouter successivement les contributions des fréquences extraites des premiers, mesurer les rencontres avec le fond,
leurs déplacements, les amplitudes et les résidus de reconstruction ; examiner la propriété nulle part dérivable sur la limite de la
reconstruction collective ; la question centrale : la reconstruction exacte du comptage autour de li impose-t-elle une loi de
synchronisation qui interdit à une fréquence de modifier son amplitude normalisée ? »

Sens unique : premiers ⟶ `J(x) − fond` ⟶ fréquences engendrées (trois paramètres libres) ⟶ rencontre de chacune avec le fond, déplacement,
besoin ⟶ position radiale. Aucun zéro fabriqué, aucun OFF à une hauteur de zêta ; les zéros publiés n'entrent qu'après l'extraction
(validation) et comme contrôle de méthode (contributions exactes `−2 Re Ei(ρ log x)` des 5000 premiers zéros à `β = 1/2` exact, même
pipeline). Le canal `J` n'est pas formalisé en Lean : toute mesure ici est numérique ; le but de la chaîne reste sur le canal lissé.

Fichiers : `e322_counting_reconstruction_around_li.py` (`X = 10⁸`, 20 fréquences, 421 s), `e322_output.md`, `e322_modes.csv`,
`e322_profiles.csv`, `e322_metrics.json`, `e322_reconstruction.png`, `e322_meetings_profiles.png`, `e322_run.log`.

## Objets

- `J(x) = Σ_{p^m ≤ x} 1/m` exacte (crible), fond `F = li(x) − log 2 + Σ_{k≥1} E1(2k log x)` (identité avec `∫_x^∞ dt/(t(t²−1) log t)`
  vérifiée), résidu `D = J − F = −Σ_ρ li(x^ρ)` aux points de continuité, normalisé `D̃ = D · log x / √x` (amplitude asymptotique d'une
  contribution `x^β/(|ρ| log x)`, normalisée `x^{β−1/2}/|ρ|`).
- Contribution exacte d'une paire `(β, T)` : `−2 Re Ei(ρ log x)`, forme normalisée `−2 e^{(β−1/2)u} Re[e^{iTu} S(ρu)/ρ]`,
  `S(z) = 1 + 1/z + 2/z² + 6/z³ + 24/z⁴` (écart `10⁻⁹` avec `scipy.expi`). Modèle séparé : `m e^{bu}` (besoin) × forme exacte de phase
  (rencontre). Rencontre avec le fond = zéro de la contribution (la courbe `F + b_j` recoupe `F`).
- Méthode : la fonction en escalier est MOYENNÉE exactement par cellule (échantillonnée, l'erreur de Riemann aux sauts est blanche en
  fréquence, `~10⁻⁴` relatif, et déplaçait les phases de `~5·10⁻³ rad`) ; chaque mode est lu par différence fenêtrée (Hann, `L = 4`) avec le
  modèle exact de ligne (fréquence, phase au centre, enveloppe), jamais par ajustement non linéaire sur l'horizon (déplacé en fréquence
  de `~10⁻²` par les fréquences non modélisées) ; nettoyage mutuel en deux passes.

## Résultat (16 PASS, 0 FAIL)

- **Fréquences** : les vingt fréquences engendrées par la courbe de comptage seule sont les vingt premières hauteurs de zêta (rangs 1–20,
  `|ΔT| ≤ 0,011`).
- **Rencontres avec le fond et déplacements** : le déplacement `Δu` des rencontres par rapport à la position de la ligne est, à chaque
  fréquence, égal à celui lu sur le contrôle ON (première fréquence : `+2·10⁻⁸ ± 2·10⁻⁸` sur ζ, `−7·10⁻⁸` sur le contrôle) ; positions
  exclues par la rencontre `β ≤ 0,49996` (mode 1), `0,499` (modes 2, 3, 6), `0,468`, `0,466`, puis plus faibles (sensibilité `1/T²`) ;
  la différence ζ − contrôle (zéros au-delà du 5000e, RMS 0,015) projette à `≤ 1,6·10⁻⁵` du mode sur chaque fréquence.
- **Amplitudes (besoin)** : pente de la dépendance normalisée `b = 0 ± 10⁻⁵` aux huit premières fréquences, égale au contrôle ; exclusions
  par le besoin `β ≤ 0,4999…0,49998` (modes 1–8), `0,49` et au-delà pour les modes faibles.
- **Résidus de reconstruction** : RMS normalisé après `N` fréquences ajoutées au fond, `0,2154 → 0,1189` (`N = 0 → 20`) sur ζ, `0,2149 →
  0,1181` sur le contrôle (rapport 1,002–1,007) : ce qui reste après vingt fréquences est, à la queue près, la somme des contributions
  de ligne des hauteurs suivantes (validation après coup, pas une inférence).
- **Une fréquence change sa position radiale** (les autres fixées, amplitude libre) : minimum du résidu à `β = 0,500` pour les six premières
  fréquences, sur ζ et sur le contrôle ; surcroît de résidu à `β = 0,40` ou `0,60` : 26 %, 18 %, 15 %, 12 %, 11 %, 10 % (ζ = contrôle).
- **Un seul signal** : paquet à paire miroir libre `d̂ = 0`, gain `0,00 %` aux six premières fréquences (`≤ 0,02` jusqu'à la 19e) ; témoin
  `ζ(s−δ)ζ(s+δ)`, `δ = 0,1`, canal `J` : `d̂ = 0,06…0,105`, gain `1,5 %` et `0,8 %` aux deux premières, besoin `b = 0,085`.
- **Limite de la reconstruction collective** : la limite est `J − F`, dérivable hors des puissances de premiers (dérivée
  `−1/log x + 1/(x(x²−1) log x)`), sauts `1/m` ; `S_N → D` au sens de Cesàro en des points de continuité (écart `< 0,05`) ; la série dérivée
  terme à terme ne converge pas (termes de module constant `2x^{−1/2}/log x`) ; pente maximale des sommes partielles au premier 1009 :
  `0,015 / 0,024 / 0,244 / 1,622` pour `N = 10 / 100 / 1000 / 5000`, Landau `T_N/(πp) = 1,719` à `N = 5000`. « Nulle part dérivable »
  est réfuté sur la limite.

## Ce que l'expérience établit et ce qu'elle laisse

Établi (mesure, horizon `10⁸`) : sur le canal de comptage autour de li, à chacune des vingt fréquences que la courbe des premiers engendre,
la rencontre avec le fond est à la position de la ligne, le besoin est constant, une seule position radiale minimise le résidu de
reconstruction (`1/2`), un seul signal ; ζ et le contrôle de ligne coïncident à la queue près. C'est la forme mesurée de la loi de
synchronisation demandée. Laissé : la loi sur tout l'horizon ; quantifiée sur toutes les fréquences engendrées elle a la force de RH
(compilé, `singleSignal_law_iff_riemannHypothesis`, `noMeetingBelow_iff_riemannHypothesis`) ; une mesure finie n'exclut à chaque fréquence
qu'une position assez basse (`meeting_shift_blind`). Rien n'est démontré ici ; le canal `J` n'est pas formalisé.
