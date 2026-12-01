# E211 — Journal du compilateur : trois sondes d'induction du régime ON (2026-10-13)

Fichier sonde : `OnRegimeInductionProbe.lean` (ce répertoire ; texte, HORS du graphe de build : non importé, non glob).
Compilation : `lake env lean experiments/e211_on_regime_induction_probe/OnRegimeInductionProbe.lean` → EXIT=1, trois erreurs
`unsolved goals`, exactement une par sonde, aux lignes 37, 85 et 115 (sortie brute : `probe_raw.log`). Aucun `sorry`, aucun
`admit`, aucun axiome. Le build principal (`lake build RHV6Fresh`) ne compile pas ce fichier ; ses erreurs sont un instrument.

Module permanent créé pour les théorèmes effectivement prouvés : `RHV6Fresh/Terminal/OnRegimeInduction.lean` (17 théorèmes,
2 objets, axiomes standard), importé par `RHV6Fresh.lean` et composé dans la transmission (`hRegimeProbes`, `hFiberParity`,
`hLowFiber` dans `radial_conservation_anchored`).

## Étape A — ancrage

Réutilisé, non recréé : `anchor_canonical_one : β(canonicalZero 1) = 1/2` (`Terminal/DemonstrationChain.lean`), composé de
`upperCountWithMultiplicity_fifteen : N(15) = 1` (rectangles de ζ certifiés dans Lean, `zeta_box_certificate_fifteen`,
`no_zero_at_height_fifteen`) et de `anchor_of_count_one` (`AnchorStructure`). La chaîne contient le but ouvert de la
transmission, donc aucun `.olean` : la sonde reçoit l'ancre en hypothèse nommée `h₁`, comme `radial_conservation_anchored`.

## Étape B–D — hypothèses d'induction et réduction

Hypothèses communes aux trois sondes : `h₁` (ancre), `p : TZeroPassage`, `hE : 0 < T_e`, `hV : VerticalPassage p`,
`hOn : β_e = 1/2`, `hHist : ∀ w, w précède l → β_w = 1/2` (tout l'historique ON). Jamais en hypothèse : `β_l = 1/2`, la
simplicité, une fibre à un point, la consécutivité du miroir, RH.

Composé en contexte (noms Lean) : `anchor_constraints_at_passage` (10 champs : premier membre dans le raccord),
`engaged_passage_profile` (9 champs : miroir annulé au départ, `β_l ≤ 1/2`, rang + 1, `M^Z = M` (`hBond`), pas contracté,
fenêtre de phase, `λ ≥ 1`, contacts, enveloppes, sollicitations, `λ = 1 ⟺ β_l = 1/2`), `regime_probes_equivalent`,
`offLine_fiber_contribution_even`, `passage_count_step_eq_fiber`, `passage_lineDefect_eq_fiber`, `mirror_precedes`,
`mirrorMember_ne`, `one_le_lowCount_of_low`, `one_le_lowFiberCount_of_low`, `two_le_fiberCount_of_low`,
`radialFactor_gt_one_iff`, `exists_fiberSuccessor`, `rank_step_counts_members_not_heights`, `count_step_iff_on_unique_simple`,
`arrival_contact_geometry` (ContactSensitivity), `gap_envelope_le_onLine_of_low` (PrimeGapLedger), `onFiberCount_eq`,
`onLine_double_breaks_count_step`, `engaged_mirror_annulled`, `zetaZeroMultiplicity_mirrorPoint`, `passage_entry_radial_le_half`.

## Étape E–F — les trois buts résiduels, tels que Lean les écrit

### Sonde 1 — conservation radiale (`probe_radial_conservation`, ligne 37)

But initial : `⊢ rZeroRadialPosition p.zLaterMember = 1 / 2`. Réduction : `apply le_antisymm hLe` (côté haut exclu),
`by_contra` → `hBelow : β_l < 1/2`, puis toutes les conséquences. Dernier but :

```
hBelow : rZeroRadialPosition p.zLaterMember < 1 / 2
hMirrorFollows : PZeroMemberPrecedes ↑⟨p.zLaterMember, hL⟩ ↑(mirrorMember ⟨p.zLaterMember, hL⟩)
hMirrorNe : mirrorMember ⟨p.zLaterMember, hL⟩ ≠ ⟨p.zLaterMember, hL⟩
hDeficitAtArrival : 2 ≤ zeroCountDeficit (rZeroHeight p.zLaterMember)
hLowFiber : 1 ≤ lowFiberCount (rZeroHeight ↑⟨p.zLaterMember, hL⟩)
hFiberTwo : 2 ≤ fiberCountWithMultiplicity (rZeroHeight ↑⟨p.zLaterMember, hL⟩)
hLambda : 1 < radialFactor ⟨p.zLaterMember, hL⟩
hq : HorizontalPassage { zEarlierMember := p.zLaterMember, zLaterMember := ↑s, hConsecutive := hCons }
hCountIff : N(T_l) < N(T_e) + 2 ↔ β_l = 1/2 ∧ (∀ w, T_w = T_l → w = l) ∧ m_l = 1
hContactGeometry : ReducedContactSystem β_l T_l ∧ (1/2 − β_l)/(T_l² + 1/4) ≤ log λ_l ∧ log λ_l ≤ (1/2 − β_l)/T_l²
⊢ False
```

(contexte complet : `probe_raw.log`, lignes 1–162). Aucune hypothèse du contexte ne contredit `hBelow` : toutes sont des
identités ou des lectures vraies pour toute position radiale, ou des conséquences de `hBelow` elle-même.

### Sonde 2 — conservation du comptage (`probe_counting_conservation`, ligne 85)

But initial : `⊢ lineDefect T_e T_l = 0` (c'est `ΔN = ΔN₀`). Réduction démontrée : `ΔD = fibre(T_l) − fibre_ON(T_l) =
2·fibre_BASSE(T_l)` (`passage_lineDefect_eq_fiber`, `offLine_fiber_contribution_even`), puis `lowFiberCount_eq_zero_iff`.
Dernier but :

```
z : TrueZero
hz : rZeroHeight ↑z = rZeroHeight p.zLaterMember
⊢ rZeroRadialPosition ↑z = 1 / 2
```

c'est-à-dire : TOUT membre de la fibre d'arrivée est ON. C'est la forme la plus faible atteinte par réduction : elle est
strictement plus faible que le pas de comptage `N(T_l) < N(T_e) + 2` (qui exige en plus l'unicité du point et la simplicité,
`hCountIff`) et équivalente à `β_l = 1/2` sous `hHist` (`regime_probes_equivalent`).

### Sonde 3 — conservation du miroir (`probe_mirror_conservation`, ligne 115)

But initial : `⊢ mirrorMember ⟨l, hL⟩ = ⟨l, hL⟩`. Réduction : `← hProbeMirror` puis `mirror_fixed_iff_onLine`. Dernier but :

```
⊢ zeroPoint ⟨p.zLaterMember, hL⟩ = 1 - (starRingEnd ℂ) (zeroPoint ⟨p.zLaterMember, hL⟩)
```

le point fixe `ρ = 1 − ρ̄`. Le miroir de l'arrivée a même hauteur et même multiplicité (`hMirrorHeight`, `hMirrorMult`) ; rien
dans le contexte ne force l'égalité du point.

### Comparaison des trois buts

`regime_probes_equivalent` (démontré) : sous `hV`, `hL`, `hHist`, les trois cibles sont équivalentes :
`β_l = 1/2 ⟺ ΔD(T_e, T_l) = 0 ⟺ mirror(l) = l`, et `ΔD = 0 ⟺ fibre_BASSE(T_l) = 0`. Aucune n'exige de condition
supplémentaire de multiplicité ou de classement : l'équivalence est exacte sous les hypothèses de l'induction. Seul le pas de
comptage `N(T_l) < N(T_e) + 2` exige en plus la simplicité et l'unicité du point (`count_step_iff_on_unique_simple`,
`onLine_double_breaks_count_step`) : il est strictement plus fort.

## Étape G — extraction de la propriété manquante

| Sonde | 1. Dernier but | 2. Plus faible proposition suffisante trouvée | 3. Preuve de suffisance | 4. Hypothèses de la suffisance | 5. Équivalente à RH ? | 6. Démonstration indépendante | 7. Contre-modèle du système réduit |
|---|---|---|---|---|---|---|---|
| 1 radiale | `False` sous `hBelow` | `ΔD(T_e, T_l) = 0` | `lineDefect_invariant_suffices` | `hE`, `hV` | OUI une fois quantifiée sur tous les passages d'historique ON (`lineDefect_invariant_iff_riemannHypothesis`) | aucune : aucune borne sur `S(T)`, aucune lecture de `N₀` indépendante des zéros dans le dépôt | `reducedContactSystem_not_identifying` : le système réduit des obligations de contact est satisfait par `β = 1/4` ; toutes les identités du contexte valent pour toute `β ≤ 1/2` |
| 2 comptage | `∀ z, T_z = T_l → β_z = 1/2` | `fibre_BASSE(T_l) = 0` (identique au but) | `lowFiberCount_eq_zero_iff`, `offLine_fiber_contribution_even` | aucune au-delà de `hV` | OUI (même énoncé que 1 sous `hHist`) | aucune : le principe de l'argument compte la fibre entière, aveugle au côté (`box_order_sum`) | paire miroir hypothétique à `T_l` : même `ΔN = 2` qu'un ON double (`onLine_double_breaks_count_step`) |
| 3 miroir | `ρ_l = 1 − ρ̄_l` | `β_l = 1/2` (identique, `mirror_fixed_iff_onLine`) | `mirrorMember_eq_self_iff` | aucune | OUI (⟺ sonde 1) | aucune : l'involution conserve hauteur et multiplicité, elle ne fixe pas ses points (H1 : commuter avec une involution ne conserve pas les points fixes) | la paire `(ρ, 1 − ρ̄)` satisfait toutes les identités du miroir (`mirrorPoint_nontrivial`, `zetaZeroMultiplicity_mirrorPoint`) |

Hypothèse supplémentaire exhibée pour H1 (action du passage sur les points fixes du miroir) : il faudrait que l'opérateur de
passage envoie un point fixe sur un point fixe, c'est-à-dire exactement `hLaw` de `canonical_onLine_of_history_conservation` ;
aucun opérateur de passage agissant sur les zéros n'existe dans le dépôt (le successeur est une fonction de classement,
`passage_successor_unique`, `engaged_successor_determined_by_height`).

## `exact?`

Non lancé sur le but `False` de la sonde 1 (contexte de 60 hypothèses : la recherche par `exact?` n'y trouve qu'une
contradiction syntaxique, aucune n'existe puisque toutes les hypothèses sont satisfaites par le profil `β = 1/4`). Sur la
sonde 2, le but `β_z = 1/2` pour un `z` de la fibre n'a aucun terme candidat : `hHist` ne s'applique pas (un membre bas de
la fibre à la hauteur de `l` ne précède `l` que si `β_z < β_l`, et `β_l` n'est pas connu).

## Résultat

- `FIRST_UNSOLVED_LEAN_GOAL` (chaîne principale, après composition) : `⊢ radialFactor ⟨p.zLaterMember, hL⟩ = 1`
  (`Terminal/DemonstrationChain.lean`, `radial_conservation_anchored`) ; forme équivalente la plus faible atteinte par les
  sondes : `∀ z : TrueZero, rZeroHeight z = T_l → rZeroRadialPosition z = 1/2` (fibre d'arrivée entièrement ON).
- `MISSING_MATHEMATICAL_PROPERTY` : une lecture de `N₀` (la ligne) indépendante de la position des zéros : sous l'historique ON,
  `ΔD(T_e, T_l) = 0`, c'est-à-dire fibre d'arrivée sans membre bas. Quantifiée sur tous les passages d'historique ON elle est
  équivalente à RH ; aucun invariant strictement plus faible (variation d'argument, parité, Gram, comptage par signes) ne la porte.
