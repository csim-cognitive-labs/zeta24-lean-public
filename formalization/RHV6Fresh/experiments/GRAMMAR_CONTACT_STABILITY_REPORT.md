# Rapport — grammaire des écarts premiers reconstruite depuis les Tours, et stabilité des contacts (E427, 2026-11-04)

Directive de l'auteur (deux messages du 2026-11-04). Chaîne définitive :
**zéros authentiques → Tours → contacts réels → valeurs et succession des contacts → reconstruction des états →
reconstruction des transitions → alternance → correction des dérives → conservation géométrique → contraintes sur les Tours
et les zéros.** Premier verrou : faire apparaître la grammaire depuis les Tours, les premiers ne servant qu'à valider.
Aucune projection spectrale posée comme hypothèse, aucune hypothèse OFF, aucune contradiction cherchée, aucune prémisse
équivalente à RH.

Pièces : `Terminal/GrammarContactStability.lean` (isolé, 64 déclarations, aucun `sorry`, axiomes standards, journaux
`E427_GrammarContactStability/logs/lean_attempt{1,2,3}.log`, cible par défaut `logs/lake_build_default.log`) ;
`E427_GrammarContactStability/README.md` (pré-enregistrement, commit d2e86049 (6331004d avant rebasage sur deux suppressions distantes sans rapport)), `RESULTS.md`, `data/`, `logs/`.

## 1. Audit — ce qui existait (réutilisé, jamais reconstruit)

| Obligation de la directive | Théorème existant (fichier) | Statut |
|---|---|---|
| deux états des premiers > 3 | `prime_goodMod6`, `state6` (Grammar/Mod6Rigidity) | compilé |
| quatre transitions canoniques, classe 0/4/2 | `PrimeTransition`, `pairTransition`, `transitionOf_cls` (TransitionRigidity) | compilé |
| raccord exact, alternance des croisements | `raccord_exact`, `exists_t51_between`, `exists_t15_between` (TransitionRigidity) | compilé |
| télescopage et confinement de N15 − N51 | `orientation_telescopes`, `orientation_abs_le_one` (GrammarDwellDecomposition) | compilé |
| séjours ≠ orientation | `dwell_balance_eq_occupancy_minus_orientation` (idem) | compilé |
| reconstruction spectrale des premiers | `reconstructedPrimeEvent_iff`, `reconstructedPrimeAtRank_eq_primeAtRank`, `contact_accumulation_reconstructs_prime_gaps` (RawEventReconstruction, PrimeGapReconstruction) | compilé, inconditionnel |
| contacts authentiques, valeurs signées, amplitudes | `contactRealValue` et E420–E423 ; `crossAmplitudeRatio` E424–E425 ; `towerRe`, réseaux lent/rapide E426 | compilé, mesuré |
| dérive aux points de rencontre | `meeting_drift`, `meeting_drift_eq_one_iff`, `alternation_drift` (GrammarDrift) | compilé |

Manquaient : l'orientation signée des transitions comme objet, le bilan orienté d'un mot et son retour exact, le
dénombrement 8 192, la grammaire **sur la suite reconstruite**, et tout énoncé reliant orientation et contacts.

## 2. Compilé (`GrammarContactStability.lean`)

* Orientation : `orientation` (+1 / −1 / 0), `orientation_eq_ind` (différence d'indicatrices : c'est ce qui télescope),
  `orientation_eq_zero_iff`.
* Bilan d'un mot valide : `orientedBalance_telescopes` (bilan = indicatrice initiale − indicatrice finale),
  `orientedBalance_abs_le_one` (confinement), `orientedBalance_eq_zero_of_same_state`, `crossings_cancel_15_51`,
  `crossings_cancel_51_15` (retour exact, indépendant des séjours), `orientedBalance_dwell` (neutralité des maintiens),
  `confinement_not_dwell_equality` (le confinement ne dit rien des nombres de séjours).
* Dénombrement : `validWordEquivPath` (mots valides ≃ chemins d'états), `card_validWords_twelve` = 8 192.
* Référence arithmétique : `eventBalance_telescopes`, `eventBalance_abs_le_one`, `eventBalance_return`,
  `eventOrientation_of_gap` (orientation ⟺ écart ≡ 4, 2, 0 mod 6).
* **Niveau 1, suite reconstruite** (prédicat spectral `ReconstructedPrimeAbove`, aucun premier injecté) :
  `reconstructedState`, `reconstructedTransition`, `reconstructedBalance` ; `reconstructedPrimeAtRank_prime`,
  `reconstructedState_goodMod6` (deux états dès le rang 1 ; le rang 0 porte 3), `reconstructedTransition_cls` (classe =
  écart reconstruit mod 6), `reconstructedWord_valid` (raccord), `reconstructedBalance_telescopes`,
  `reconstructedBalance_abs_le_one`, `reconstructedBalance_return` ; validation `reconstructedTransition_eq_actual`.
* **Niveau 2** : `weightedBalance_abs_le`, `eventWeightedBalance_abs_le`, `contact_weighted_balance_abs_le` (somme d'Abel,
  pour tout (β, T)) ; `logRatio_not_determined_by_transition`, `amplitude_ratio_not_determined_by_transition` ;
  `segment_drift`, `return_drift_eq_one_iff` (sur un segment de bilan nul, dérive neutre ⟺ β = ½).

## 3. Mesuré (E427, voir `RESULTS.md`)

* (a) grammaire exacte sur 5 761 453 premiers ≤ 10⁸ : 0 violation partout ; 8 192 mots valides, tous réalisés ; jumeau exact.
* (b) **niveau 1 réussi** : depuis les 2 001 052 zéros (canaux brut et intégré), 61 + 4 + 2 premiers reconstruits sur W1–W3,
  états, transitions et bilans **sans aucun désaccord** avec la grammaire des vrais premiers ; route par contacts
  authentiques (1,2 million de contacts) identique à 5,6·10⁻¹⁴ ; contrôles de séparation en échec (β = 0,3 : 32/61 ;
  densité seule : états faux dès 4, 6, 10, …) ; jumeau mpmath 2,3·10⁻¹³.
* (c) **niveau 2 négatif** : borne d'Abel jamais violée (identité) ; aucun candidat (décalage d'indice de contact,
  log-amplitude, valeur au contact) n'est une fonction de l'orientation ; dérive neutre sur 100 % des segments à β = ½
  et 0 % à β ≠ ½, que le bilan soit revenu ou non ; résultats identiques pour les Tours de séparation.

## 4. Tableau de traçabilité

| Obligation | Théorème existant | Théorème nouveau | Expérience | Verdict |
|---|---|---|---|---|
| Grammaire (états, transitions, raccord) | `prime_goodMod6`, `transitionOf_cls`, `raccord_exact` | `orientation_*`, `validWordEquivPath`, `card_validWords_twelve` | E427(a) | établi (identités) |
| Orientation bornée | `orientation_telescopes`, `orientation_abs_le_one` | `orientedBalance_telescopes`, `orientedBalance_abs_le_one`, `crossings_cancel_*`, `confinement_not_dwell_equality` | E427(a) | établi (identités) |
| Contacts authentiques | E420–E424 (`contactRealValue`, `crossAmplitudeRatio`), E426 (`towerRe`) | `meetingContactValue` | E427(b)(c) | réutilisés ; aucune information arithmétique propre aux contacts (découpage) |
| **Reproduction (niveau 1)** | `reconstructedPrimeAtRank_eq_primeAtRank`, `contact_accumulation_reconstructs_prime_gaps` | `reconstructedState_goodMod6`, `reconstructedTransition_cls`, `reconstructedWord_valid`, `reconstructedBalance_*`, `reconstructedTransition_eq_actual` | E427(b) | **réussi** : grammaire retrouvée depuis les zéros authentiques, échec des familles synthétiques |
| Transport aux contacts | `meeting_drift`, `contact_accumulation_eq_endpoint_difference` | `weightedBalance_abs_le`, `contact_weighted_balance_abs_le`, `logRatio_not_determined_by_transition`, `amplitude_ratio_not_determined_by_transition` | E427(c) | **négatif** : seule une identité d'Abel ; aucune grandeur fonction de l'orientation |
| Correction des dérives | `meeting_drift_eq_one_iff` | `segment_drift`, `return_drift_eq_one_iff` | E427(c) | **négatif** : neutralité ⟺ ligne, indépendante du retour du bilan |
| Confinement géométrique | — | `contact_weighted_balance_abs_le` (borne par la variation des poids) | E427(c) | identité, pas une loi ; vraie pour tout (β, T) |

## 5. Audit de non-tautologie

* **Niveau 1** : la conclusion n'est pas dans les définitions — `reconstructedState`, `reconstructedTransition` sont définis
  sur `Nat.nth ReconstructedPrimeAbove`, prédicat spectral (primitive spectrale = fond + canal des zéros). La liaison aux
  premiers est **démontrée** (`reconstructedPrimeEvent_iff`, formule explicite lissée compilée). Mais il faut dire ce qui est
  retrouvé : le collectif des Tours reconstruit ψ, donc les premiers, donc leur grammaire. Les contacts n'apportent rien
  de plus que la valeur des Tours aux bords (identité compilée, mesure 5,6·10⁻¹⁴, E419 : découpage indifférent). Le
  raccord, l'alternance, le confinement et le retour sont des **identités sur toute suite d'entiers** ; la seule
  information de niveau 1 est la position des premiers eux-mêmes, et elle vient des hauteurs authentiques (test de
  séparation : familles déplacée et pseudo-aléatoire en échec).
* **Niveau 2** : la borne d'Abel est une somme télescopique ; les contacts y interviennent comme poids, mais la borne vaut
  pour tout poids. Test de séparation : les mêmes lois (borne jamais violée, candidats non fonctions de l'orientation,
  neutralité ⟺ ligne) valent pour β = 0,3 et 0,7 et pour toute hauteur. **Information arithmétique manquante** pour une
  contrainte propre aux zéros : une grandeur des contacts d'une Tour dont la variation à travers un écart dépende du résidu
  de l'écart modulo 6 et non seulement de sa longueur. Les contacts d'une Tour ne dépendent que de (β, T)
  (`contactAt`), l'écart n'y entre que par T·log(p'/p) (phase) et β·log(p'/p) (amplitude) : deux fonctions de la longueur
  logarithmique de l'écart, aveugles au résidu (`logRatio_not_determined_by_transition`). Aucun théorème du corpus ne
  fournit une telle grandeur, et la directive interdit de la poser.

## 6. Verdict (trois niveaux demandés)

* **Niveau 1 — reproduction : OUI.** Les Tours des zéros authentiques (somme collective de leurs valeurs signées, lue aux
  contacts ou aux bords) reproduisent les deux états, les quatre transitions, leur ordre, l'alternance, le bilan borné et le
  retour exact de la grammaire des écarts premiers, compilé en limite (`reconstructedTransition_eq_actual`) et mesuré sans
  désaccord à troncature finie sur W1–W3 ; les familles synthétiques ne les reproduisent pas. Résultat nouveau pour
  RHV6Fresh au sens de la directive ; honnêtement, c'est la formule explicite relue en grammaire.
* **Niveau 2 — conservation : NON.** Le confinement et la correction des dérives sont retrouvés sur la suite reconstruite
  (identités) ; ils ne se transportent à aucune grandeur des contacts ; la seule « conservation géométrique » exacte
  (dérive d'amplitude neutre) caractérise la ligne et ignore la grammaire.
* **Niveau 3 — conséquences : aucune.** Aucune contrainte nouvelle sur les Tours ni sur β ; aucune cherchée.

Chaîne active inchangée (§19.40) ; prochaine étape non présumée : une grandeur radialement sensible aux contacts qui lise
le résidu d'un écart et non sa longueur, à chercher d'abord dans le corpus, jamais à poser.
