# Audit de la demande : la fréquence attendue du signal suivant (2026-10-28)

But terminal depuis `1c2ef553` : `ExpectedFrequencyRises` — sur tout passage, toute position radiale, la fréquence du signal suivant
est strictement supérieure à la fréquence courante. Unique obligation. Jamais formulée sur la position radiale.

## 0. Erreurs de lecture corrigées (reconnues)
1. J'avais formulé l'obligation comme « le suivant est sur la droite ». Faux : elle se formule sur la fréquence attendue, pour
   toute position radiale ; le miroir n'est pas un signal suivant, il n'apporte aucune fréquence nouvelle.
2. J'avais lu « équivalent à RH » comme « circulaire, inutilisable ». Faux : tout lemme-clé compilé dans la chaîne est équivalent à
   RH ; l'équivalence dit où frapper, pas que c'est interdit. La seule question est la face d'attaque et les données.
3. J'avais écrit « stabilité / domination interdites ». Faux : elles sont compilées (équivalences avec la droite) ; seul leur
   transport POSÉ au membre arrivant est interdit.
4. J'avais traité « le OFF use de β et non de T » comme une intuition. C'est une identité compilée (§2.8 ci-dessous).

## 1. La demande, en une ligne compilée
`interTowerExcess_eq` : J(p) = (T_l − T_e) · log(p_{n+1}/p_n), identité de base sans RH ; `interTowerExcess_pos_iff` : J(p) > 0 ⟺ T_e < T_l.
Donc la demande ⟺ sur tout passage, le budget logarithmique de l'écart suivant (`rPrimeGapLogRatio`, premiers seuls, > 0) est
multiplié par un gain de fréquence strictement positif. `vertical_iff_pitch_contracts` : ⟺ le pas de la Tour se contracte.

## 2. Chaînons compilés, toute position radiale (axiomes standard)
| # | Maillon | Théorèmes | Statut |
|---|---|---|---|
| 2.1 | Côté premiers seuls : budget d'écart, demande d'écart | `gapBudget`, `rPrimeGapLogRatio_pos`, `gapDemand = localArithmeticTarget`, `localSynchronization` (demande = somme des contributions de TOUS les vrais zéros) | compilé |
| 2.2 | Un écart lu dans une Tour ne dépend que de la hauteur | `gap_reading_height_only`, `height_recovered_from_gap_reading` (la fréquence est retrouvée depuis UN écart) | compilé |
| 2.3 | L'espacement des rencontres est la fréquence | `spacing_eq_pitch`, `frequency_of_spacing`, `towerPitch_radial_blind`, `spacing_blind_to_radial` | compilé |
| 2.4 | Régime du passage lu sur le pas | `vertical_iff_pitch_contracts`, `horizontal_iff_pitch_kept` | compilé |
| 2.5 | Excès inter-Tours = gain de fréquence × budget d'écart | `interTowerExcess_eq`, `interTowerExcess_pos_iff` | compilé |
| 2.6 | Le suivant lit le précédent ; sa fréquence monte sur un passage qui monte | `next_zero_reads_previous`, `previous_frequency_read_by_next`, `cascadeIncrement_neg`, `arrival_frequency_rises` | compilé |
| 2.7 | Verrou du couple : fréquence ⟹ espacement contracté, jamais translation ; β à fréquence fixe ⟹ translation rigide + dérive du besoin | `vertical_change_contracts_spacing`, `horizontal_change_shifts_and_drifts`, `need_change_moves_meeting_points`, `couple_locked` | compilé |
| 2.8 | **Le OFF use de β, non de T** : dérive sur une fenêtre = (β − ½) · budget d'écart | `window_drift_telescopes`, `window_drift_zero_iff` ; facteur hyperbolique d'une paire miroir à même fréquence `mirror_pair_density`, `countingGapTerm_mirror_pair` | compilé |
| 2.9 | Fréquence engendrée par les premiers | `arithmeticFrequency_iff`, `arithmeticFrequency_of_zero` | compilé |
| 2.10 | Rigidité locale : les contributions sur tous les écarts identifient (β, T) | `local_contribution_rigidity`, `rigidity_identifies_any_radial` (identifier n'est pas contraindre) | compilé |

Lecture : les deux voies par lesquelles un signal peut servir le budget d'un écart sont compilées et distinguées :
- par la **fréquence** (gain T_l − T_e > 0, pas contracté, grille de rencontres non translatée : 2.5, 2.7) ;
- par la **position radiale** à fréquence fixe (dérive (β − ½)·budget, translation rigide des rencontres, dérive du besoin : 2.7, 2.8).
Le pas gelé de la rupture (`hFreeze`) est exactement la seconde voie : J = 0, budget servi par β seul.

## 3. Le chaînon manquant (la demande elle-même)
Énoncé à démontrer, premiers seuls en entrée : **la demande de l'écart suivant ne peut être servie que par un gain de fréquence**
(J(p) > 0 sur tout passage), jamais par une dérive radiale à fréquence fixe. Aucun énoncé compilé ne va des écarts exacts vers les
points de rencontre obligés du signal suivant (`CoupleLock.lean`, en-tête). Formes équivalentes compilées : `ExpectedFrequencyRises`,
`∀ p, 0 < interTowerExcess p`, « le pas se contracte à tout passage », `noNullPassage`.

Ce que la preuve peut utiliser : l'ancre et l'historique sur la droite sous l'arrivée (`hHist`), la bande sans zéro (`hBand`), la
synchronisation locale (`localSynchronization` : la demande de l'écart est la somme de toutes les contributions), le facteur hyperbolique
de la paire miroir (2.8), la lecture d'écart par la seule hauteur (2.2), le verrou du couple (2.7).
Ce qu'elle ne peut pas utiliser : la position radiale du membre arrivant ; tout `_iff_riemannHypothesis` ; une borne du reste
équivalente à RH.

Argument de l'auteur à formaliser ensuite : un zéro hors ligne ne peut pas atteindre la fréquence attendue parce qu'il sert le
budget avec la force de β (dérive, facteur hyperbolique, translation rigide) et non avec celle de T, à laquelle il soustrait quelque
chose (J = 0 au lieu de J > 0). Les deux moitiés de cet argument sont compilées (2.7, 2.8) ; manque la phrase « la demande exige la
voie T », c'est-à-dire que la contribution requise sur l'écart suivant a la forme d'un pas contracté, non d'une translation.

## 4. Contrôle numérique (minutes, jamais preuve)
Sur les 2 M de rangs (tous sur la droite), J_n = (T_{n+1} − T_n)·log(p_{n+1}/p_n) > 0 partout, trivialement. Un contrôle utile :
la lecture d'écart (2.2) retrouve-t-elle T_n depuis le seul écart [p_n, p_{n+1}] avec le pas de la Tour, à la précision machine
(identité) ; et la part de la demande d'écart servie par le gain de fréquence vs. par la dérive. Ce contrôle vérifie les identités,
il ne décide pas la demande : la demande ne se teste pas sur des données qui ne contiennent aucun zéro hors ligne.

## 5. Ce qui ne change pas
Aucun axiome, aucun `sorry`, aucune prémisse posée hors `ExpectedFrequencyRises` (hypothèse explicite des théorèmes conditionnels).
