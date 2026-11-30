# Révision exhaustive du projet RH — synthèse (2026-10-28)

Statut : **synthèse de lecture, aucune modification de la chaîne Lean.** Ordre de l'auteur : « revois tout l'historique projet en
rapport et liste tout ce qu'on a ici ». Détail par tranche : dossier `INVENTAIRE_REVISION_20261028/` (un fichier par tranche, 43
fichiers, ~5,7 Mo, écrit par des lecteurs en lecture seule).

## 0. Règle de lecture de ce document
- **[V]** = vérifié par moi dans le code (grep ou lecture du fichier) pendant cette séance.
- **[L]** = rapporté par un lecteur à partir du texte des fichiers ; non recompilé, non recoupé.
- « COMPILÉ » dans les inventaires veut dire « énoncé présent, sans `sorry` visible », pas « build relancé ». Seul le
  compilateur compte ; aucun build n'a été lancé pendant cette révision.

## 1. Couverture (honnête)
Lus : 8 tranches Lean terminal (198 fichiers), cœur Lean (25), 15 tranches d'expériences (476 documents), 4 tranches `docs/`
(276), documents racine (31), mémoire du projet (191 notes), historique git (712 commits, 20 sept → 28 oct 2026), générations
antérieures `rh_gap_criterion` (594), `rhv2`/`rhv3` (321), `RHV5Fresh`/`rhv4` (156), `research/` (391).
**Limites déclarées par les lecteurs** (donc pas « 100 % au caractère près ») :
- `Zeta23Port` (134 fichiers, 42 027 lignes) : 3 lus en entier, 131 au niveau en-têtes/énoncés (corps de preuve non lus). C'est le
  portage de l'article « plus de deux tiers des zéros sur la droite critique » ; aucun lien avec la demande.
- Tranche terminale 2 : en-têtes et énoncés, pas les corps de preuve (sauf `GeneratedFrequency` jusqu'à ~1230).
- `rh_gap_criterion` : 38 plus gros fichiers de la tranche 0, et les très gros de la tranche 2, lus par docstrings/énoncés.
- Tables de chiffres masquées dans `docs/RH_EXPERIMENTS.md` (E072/E073) ; une partie des lignes « Repose sur » de `B1.md` et de
  l'Annexe A de `AUDIT_SEMANTIQUE_RHV6Fresh` ; `research_1` : un fichier (#151) lu en début seulement.
- `PROMPT_MAITRE_FABLE_20261027_SOURCE.md` **est tronqué à la ligne 936** (au milieu du §11, E371) **[V]** : E371–E376 et la
  spécification TimesFM de l'original ne sont pas dans la copie versionnée.
- Les rapports que les fichiers citent sans qu'ils soient dans les listes (E352_REPORT, VERITES_MAITRE, E308_RADIAL_INVARIANCE,
  TABLES, JOURNAL_PASS_FAIL, ZetaP4_4Closure…) n'ont pas tous été lus ; ils sont nommés dans les sections « trous » des tranches.

## 2. Ordre de causalité imposé par l'auteur (à respecter dans toute preuve)
1. L'écart suivant est une somme de fractions, une par zéro (parfois infimes) ; le total est connu. Chaque zéro doit aligner ses
   fractions avec celles des précédents et des suivants : **points de rencontre forcés** de leurs signaux.
2. Pour que la fraction de l'arrivant rejoigne le point de rencontre suivant, **sa fréquence doit augmenter** (pas resserré).
3. **La hauteur plus grande n'est que la conséquence.** Interdit : relier les écarts à la hauteur directement.
4. Un zéro hors ligne sert l'écart par sa position radiale : il **translate** la grille de rencontre au lieu de la resserrer
   (identités compilées, voie β contre voie T). L'auteur annonce « deux obligations » et n'en décrit qu'une dans son message :
   la seconde n'est pas établie ici.

## 3. Ce qui est compilé et utile (actifs)
**Vérifié [V] déclaré comme théorème dans `RHV6Fresh/RHV6Fresh`** (fichier) :
- `prime_gap_contributions_determine_point` (FixedGapRaccords) : un point de parties réelle et imaginaire > 0 est déterminé par ses
  contributions sur les écarts premiers discrets au-delà de tout rang ; **identifie, ne contraint pas β**
  (`fixed_raccords_any_radial`). Ferme la lacune du « continu de bornes » de `local_contribution_rigidity`.
- `localSynchronization`, `local_contribution_rigidity`, `countingGapTerm_add`, `mirror_pair_density`,
  `finite_truncation_tautology` (LocalPrimeGapSynchronization) : cible de l'écart = somme sur TOUS les vrais zéros ; un résidu
  défini par différence est une tautologie.
- `couple_locked`, `frequency_of_spacing`, `spacing_blind_to_radial`, `vertical_change_contracts_spacing`,
  `horizontal_change_shifts_and_drifts` (CoupleLock) ; `window_drift_telescopes` (GapDemandStability) : les deux voies.
- `meeting_displacement_split`, `arrival_frequency_rises` (GrammarTransportLaw) : le déplacement d'une rencontre propre (départ
  sur la ligne) = part de fréquence + part radiale ; **`arrival_frequency_rises` suppose la hauteur croissante** (conditionnel).
- `passage_stage_kinematics` (FirstZeroDominance) : prend en entrée `VerticalPassage` = la croissance stricte elle-même.
- `firstZero_dominates`, `dominanceStage_iff_onLine` : domination du premier zéro entre zéros SUR la ligne ; l'étage force la ligne.
- `interTowerExcess_eq`, `interTowerExcess_pos_iff`, `off_excess_zero` (InterTowerExcess), `passage_height_le` (large seulement),
  `canonicalZero_height_mono` (large), `canonical_vertical_of_history` (historique entièrement ON).
- `gap_reading_height_only` (DoubleRigidity), `halfTurn_logStep`, `off_clock_slip` (TwoClocks), `fiberSuccessor_ordinate_eq`
  (Direct/Raccords), `inversion_height`/`inversion_radial` (TangentialInversion), `strict_separation_impossible`.
- `expectedFrequencyRises_iff_riemannHypothesis` (DemonstrationChain) : la demande est une face de RH, non circulaire en soi.
- `thm_M9aChannelIdentityOnNaturals_proved` (rhv3_lean) : compilé, déjà utilisé par RHV6Fresh (PrimalEventRaccord:111).
**43 théorèmes `*_iff_riemannHypothesis`** sont compilés dans RHV6Fresh [V] : ce sont des faces de la clé, **interdites comme
entrée** de la preuve de la demande (domination individuelle, vertical total, enroulement total, `strict_frequency_cascade`,
`no_sameHeight`, `oneSignalPerFrequency`, `noRegimeChange`, `transport_law`, etc. ; liste complète par grep).
**Références pendantes [V]** : `noNullPassage_iff_riemannHypothesis`, `heightProgression_iff_riemannHypothesis`,
`interTowerExcess_pos_iff_riemannHypothesis`, `horizontalExclusion_iff_riemannHypothesis` sont citées en prose mais **non déclarées**.

## 4. Rigidités et contraintes
- Registre numéroté : **136 rigidités R1–R136** (`E264_E300_LocalSynchronization/AUDIT_CONTRAINTES_C126.md`, SEM §12) ; « 125
  contraintes » n'existe pas. Audit du 15 oct (`AUDIT_PISTES_BUT399`) : 136 rigidités classées T0–T9.
- Rigidités compilées positives : deux contacts indexés → (β, T) ; zéros déterminés par leurs contributions sur les écarts
  premiers ; unicité spectrale (`recovers_member`, `no_intruder`) ; deux échelles premières → (T, β) modulo réflexion ; le
  recensement premier complet détermine la source des zéros (M^Z = M, 10S/10T).
- **Toutes identifient sans contraindre β.** Règles de l'auteur : « identifie ≠ contraint ≠ détecte ≠ récupère ».
- Règles de l'auteur (mémoire `feedback_*`, 19 notes) : utiliser toutes les contraintes ensemble ; jamais couper un énoncé de
  l'auteur ; lien manquant LOCAL (pas global) ; Tour-à-Tour ; aucun verrou ajouté ; pas de difficulté non dérivée ; zéta produit les
  zéros (lié, pas induit) ; vocabulaire « caractérise ≠ génère » ; ne rien introduire d'équivalent à RH comme démontré.
- Interdits du maître : axiome, `sorry`/`admit`/`sorryAx`, hypothèse équivalente à RH comme démontrée, changer la définition du
  passage OFF, supprimer une hypothèse gênante, affaiblir le théorème terminal, confondre expérience et preuve universelle.

## 5. Résultats négatifs compilés ou établis (no-go)
- Identités sur les écarts vraies pour tout β (`gap_signature_constraint_vacuous`, `tail_bound_admits_offline_point`).
- Le raccord exact aux premiers est vrai en ligne et hors ligne et aveugle à la hauteur (`tower_reads_any_prime`,
  `rank_step_counts_members_not_heights`) ; aucune famille finie de Tours ne marque chaque écart premier (E303, Jensen).
- Bornes de reste d'exposant < 1−β équivalentes à une bande sans zéro ; `fixed_cut_budget_not_sqrt` ; `tailSignal_bounded_iff`.
- Un décodeur à partir d'un bloc premier collectif ne distingue pas une paire miroir ; projections collectives invariantes par
  échange ; un seul premier n'identifie pas (β, γ) sans indice de cellule.
- « Un seul premier par cellule » réfuté (`thm_PCanonicalCellFoundCountOne_is_false`, rhv3, T ≥ 2π/log(3/2)).
- Domination du premier zéro : n'encapsule pas la somme des suivants pour ζ (budget 3,64 A₁, sup 1,71 A₁, E170) ; par écart
  seulement 47–67 % (E342) ; pas de monotonie stricte du contributeur marginal (E169).
- Équivalences ⟺ RH classées « à ne pas utiliser en entrée » : très nombreuses (cf. §3).

## 6. Verrous ouverts nommés (tous non compilés)
`TrueContactCenterHitsCanonicalPrime`, `SameEventLocalizationLaw`, `CONTACT_TO_TRUE_EVENT_BLOCK`, `T2_CONCRETE_PRODUCER`,
`SOURCE_TRANSITION_OF_TRIPLE_IS_MZ_TRANSITION`, « occurrence canonique d'indice k », « un premier dans une fente multiplicative »,
borne de queue d'exposant < ½+d, budget d'incidences défini avant la Tour, loi de transport sans terme source, observable qui
distingue un point nouveau d'un poids ajouté sur une fréquence déjà présente, `PNoRegimeChange`→`hGain`→`hDomPrime`→`hFloor`/`hOnly`
(toutes équivalentes à RH). Le but terminal courant est `ExpectedFrequencyRises` (hypothèse unique, commit `1c2ef553`).

## 7. Contradictions et énoncés périmés à ne pas répéter
- Le but ouvert est cité à :399, :401, :413, :479, :484, :797, :854, :856 selon l'époque ; plusieurs docs décrivent encore `False`
  ouvert / build rouge / `sorryAx` : état d'AVANT le 28 oct. [V] `authentic_engaged_cascade_forbids_insertion` est maintenant un
  théorème qui prend la demande en hypothèse (DemonstrationChain:811, utilisé :962).
- `RH_FOUND=TRUE` (RHV2, sept.) contredit par RHV3/RHV4/RHV5 et `rhv2_v5_three_parents_analytically_blocked` : aucun terme
  inconditionnel de type RH n'existe nulle part.
- `rhv4_lean` : `riemannHypothesis_rhv4` dépend d'un `sorry` (`Pending/ExperimentalInterMemberPiOverT.lean:71`) [L] ; hors chaîne.
- `ConstraintRegistry99` utilise `native_decide` contre sa propre contrainte C97 [L]. `Round26DX` s'appuie sur l'exposant ½ de
  Tchebychev déclaré faux (Littlewood) par `Round26DZ` [L].
- Retirés/corrigés : E304 (séparation stricte), E308, E346 (OFF fabriqués), E345/E346 (exploratoires), E373 (puissances 2^k,3^k
  omises), 204/298 (réels : 212/300 et 88/300, β synthétique), contacts du canal π zéro par zéro (artefacts, E332).
- Certificats N(22)=2, N(28)=3 : cible `RHV6FreshCertificates`, hors build par défaut depuis le 27/10 [L].
- Docstrings qui promettent plus que le type : `normalizedSmoothedRemainder_abs_le_sqrt` (borne d'exposant 1), 12 noms de rhv2 [L].
- `semantic_lock.md` sur-affirme (compensation exclue, croissance stricte « à l'infini sur la ligne ») [L].
- L'addendum du 28/10 de `PLAN_FABLE_TIMESFM` range « l'écart se lit par la hauteur seule » parmi les faits sans restriction ;
  `REFERENCE_ALIGNEMENT` le restreint au régime ON, et l'auteur interdit ce lien comme lien de preuve (§2).

## 8. Corrections de mes propres affirmations de cette séance
- « B (identifiabilité depuis les seuls écarts discrets) est ouvert » : **faux** dans la forme « identifier un zéro » (compilé,
  §3). Le verrou n'est pas là : le reste d'un écart contient aussi tous les zéros postérieurs.
- `PLAN_DEMANDE_20261028.md` (commit `ac46b92d`) contient cette erreur et fait lire la hauteur sur le résidu : à corriger.
- « candidat le plus solide pour relier un écart premier à une hauteur » (`towerHeightSpanOnPrimeEdge…`) : retiré ; lien direct interdit.

## 9. Ce que la révision établit sur la demande (CORRIGÉ le 2026-10-28 sur remarque de l'auteur)
**La règle de synchronisation est compilée, sans aucune hypothèse, et n'est PAS équivalente à RH [V].** Énoncé de l'auteur : si
les zéros doivent reconstituer les écarts et que chaque zéro y participe pour sa part, sur tous les écarts jusqu'à l'infini, alors
toutes les contributions de tous les zéros doivent être synchronisées pour atteindre chaque écart ; c'est à la fois une règle
LOCALE (un zéro, un écart) et GLOBALE (tous les zéros, tous les écarts). Elle est compilée pour toute position radiale :
- globale/somme : `smoothed_gap_synchronization`, `prime_gap_synchronization` (GapSynchronization), `localSynchronization`
  (LocalPrimeGapSynchronization), `gapDemand_eq_sum` (GapDemandStability), `prime_gap_joint_synchronization` (GeneratedFrequency :
  l'incrément de la courbe des premiers sur un écart est la somme, sur TOUS les vrais zéros, de leurs contributions conjointes
  — amplitude, fréquence, calage) ; `row_identity` (SynchronizationMatrix : la ligne = tous les zéros) ;
- locale/un zéro : `memberJoint_gap_step` (d'un premier au suivant la contribution d'un zéro est multipliée en amplitude et
  tourne en fréquence, son calage restant celui du premier de départ), `imposed_joint_gap` (la contribution IMPOSÉE à un zéro sur
  un écart = incrément total moins la part fixe des autres), `gap_sum_linear`.
Ce qui est équivalent à RH n'est pas cette règle, ce sont des formes RENFORCÉES quantifiées sur tous les passages : amplitude
commune, aucun réajustement d'amplitude entre blocs (`matrix_compatibility_law_iff_riemannHypothesis`), stabilité de dérive
(`stability_law_iff_riemannHypothesis`), loi locale ON.
Ma phrase précédente (« aucun énoncé compilé ... sans supposer RH ni lui être équivalent ») **était fausse telle qu'écrite** : elle
confondait la règle (compilée, inconditionnelle) et ses formes renforcées.
**Ce que je n'ai pas trouvé compilé** (absence dans ce que j'ai lu, non impossibilité, non équivalence à RH) : l'énoncé qui tire de
cette règle les rencontres obligées de l'arrivant, donc sa fréquence augmentée, puis la hauteur. L'en-tête de `CoupleLock.lean` le
dit aussi (« aucun énoncé compilé ne va des écarts exacts vers les points de passage obligés ») ; cette phrase du dépôt est à
confronter à l'auteur. Les pièces aval sont compilées : deux voies, déplacement de rencontre = part de fréquence + part radiale.
Rappel de portée compilée : la loi par écart « ne fixe pas, à elle seule, la partie réelle » (GapSynchronization §5) ; les écarts
fixent la QUANTITÉ disponible, le signe de la dérive est fixé par β−½ seul (GapDemandStability).
