# Passe EV du 2026-09-18 — faits, sans interprétation

## 1. Passe déléguée — rejetée et non conservée

Une passe déléguée avait proposé `canonicalEvent z := Nat.count Nat.Prime (countingAnchor z)`
avec le raccord `count(countingAnchor z) = nZeroSourceIndex z.1`. Ce raccord est
numériquement faux (`rank_vs_index.py`, sortie `RANK_VS_INDEX_2026-09-18.txt` : 20/200,
première rupture au membre 21) ; le fait compilé est l'inégalité `thm_chain_rank_ge_index`.
Ses fichiers ne sont pas conservés dans le dépôt.

## 2. Correspondance S2–S7 compilée (Opus, @cf741371, `RHV5Fresh/Event/SameEvent.lean`)

Build PASS, 0 sorry, `#print axioms` = `[propext, Classical.choice, Quot.sound]` pour
`thm_S7_scope`, `thm_S3_heightWeld_implies_riemannHypothesis`, `thm_S6_offMirror_distinct_event`.

| étape | théorème | statut |
|---|---|---|
| S2 | `thm_S2_member_progression`, `thm_S2_member_injective` | compilé |
| S3 Tour | `thm_S3_tower_transports_progression`, `thm_S3_tower_anchor_in_cell`, `thm_S3_tower_dominates_member` | compilé |
| S3 hauteur (non-incrément) | `thm_S3_height_no_increment` | compilé |
| S4 | `thm_S4_MZ_read`, `thm_S4_MZ_progression`, `thm_S4_prime_distinct` | compilé |
| S6 | `thm_S6_offMirror_distinct_event` | compilé |
| S3-hauteur/S7 (même événement membre ↔ hauteur) | `thm_S7_scope : (∀ z w, T(w)=T(z) → n(w)=n(z)) ↔ RiemannHypothesis` | portée compilée ; étape non transcrite |

## 3. Rejet des représentations candidates (règle : rupture d'un maillon = rejet)

- `nZeroSourceIndex` : maillon hauteur non transcrit (`thm_S7_scope`).
- `nZeroHeightEventIndex` : maillon membre rompu (`thm_sameHeight_passage_indices_diverge`).
- `Nat.count Nat.Prime (countingAnchor z)` : maillons membre (numérique) et hauteur rompus.

## 4. Rapport six champs de l'étape manquante

```
FILE                = RHV5Fresh/Event/SameEvent.lean
THEOREM             = S7 : ∀ z w, rZeroHeight w.1 = rZeroHeight z.1 → nZeroSourceIndex w.1 = nZeroSourceIndex z.1
GOAL                = nZeroSourceIndex w.1 = nZeroSourceIndex z.1  (hH : même hauteur)
AVAILABLE_FACTS     = S2, S3, S4, S6 ci-dessus ; thm_upperZero_ext ; thm_heightNodeWeld_iff_indices_eq ;
                      thm_sameHeight_phaseWindow
MISSING_INTERFACE   = un E lu sur Tour/fibre, +1 au changement de membre consécutif ET fonction de T seule ;
                      son existence est compilée ⟺ RH (thm_S7_scope) ; aucune composition du corpus ne le produit
ARCHITECTURAL_LAYER = Event (raccord membre ↔ hauteur), en amont de M^Z=M
```

Aucune prémisse posée. Aucun maître réfuté par un échec Lean ; ce document mesure la portée.

## 5. Reprise de S3 comme contrat de transport (`Event/Transport.lean`)

Consigne : ne plus viser `sameHeight → nZeroSourceIndex égal` ; ne modifier aucun maître ;
n'ouvrir aucune analyse β ; retrouver dans la chaîne pré-OFF les constructions qui
**transportent** l'identité de l'événement et formaliser leur composition. Les index
historiques sont des lectures, pas l'événement.

Transports trouvés dans le corpus (tous compilés, sans hypothèse), sur un **même état**
`S : TTrueHarmonicTowerState z` :

| couche | transport | théorème |
|---|---|---|
| Z → Tour | état porté par le membre ; `chainState z` = état de réception de la transition du prédécesseur | `chainState`, `thm_countingAnchor_of_consecutive` |
| contacts → membre | loi tangentielle + largeur : `(β,T)` décodés | `thm_T1_state_transports_member`, `thm_T1_decoded_member_injective` |
| contacts → fibre | largeur `π/T` seule : nœud de hauteur lu sur l'état (aveugle à β) | `stateHeightNode`, `thm_T2_*` |
| contacts → M | place comptée, écart engagé, ancre du suivant | `thm_T3_chain_contacts_to_M` |
| membre → M^Z | Seam sur l'occurrence portée par l'état | `thm_T4_state_to_MZ` |
| fibre → M^Z | occurrence du nœud dans le même M^Z | `thm_T5_node_to_MZ` |

Nouveau (absent du corpus avant) : `thm_T2_consecutive_heightChange_node_succ` — sur un
couple consécutif dont la hauteur change, le nœud est le successeur (aucun nœud ne
s'interpose sans qu'un membre s'interpose) ; `thm_T2_consecutive_node_dichotomy` — sur tout
couple consécutif, le transport fibre lit `+1` (hauteur change) ou le même nœud (même
hauteur), le transport membre lit toujours `+1`.

Composition : `thm_transport_consecutive` (couple consécutif, toutes couches) ;
`thm_transport_offPair` (couple consécutif de même hauteur produit par un vrai OFF, **même
état** `chainState b` lu par les trois transports : membre → `p_(n(a)+1)`, nœud → nœud de
`a`, comptage → avance) ; `thm_transport_M1_pair_to_False` (M1 aux deux membres du couple
⇒ M2–M7 ⇒ False, sans autre ingrédient ; pas un terminal).

Axiomes : `[propext, Classical.choice, Quot.sound]` ; sorry = 0 ; `lake build` PASS.

État du raccord M1 dans le langage des transports :

```
FILE                = RHV5Fresh/Event/Transport.lean
THEOREM             = thm_transport_M1_pair_to_False (hypothèses hM1a, hM1b)
GOAL                = pour m ∈ {a, b} : (grammarOccurrenceOfState (chainState m)).terminalPrimePosition.val
                      = nHeightEventMZOccurrence (stateHeightNode (chainState m))
                      (lecture membre et lecture nœud du MÊME état = même occurrence M^Z)
AVAILABLE_FACTS     = T1–T5 ; thm_transport_consecutive ; thm_T2_consecutive_node_dichotomy ;
                      thm_transport_offPair
MISSING_INTERFACE   = le transport qui identifie, sur un même état, l'occurrence lue par décodage
                      complet (β,T) et l'occurrence lue par décodage de largeur (T) ; les deux
                      lectures existantes de M^Z sont indexées par deux compteurs (membres / nœuds)
                      qui ne diffèrent que par les pas de même hauteur (dichotomie ci-dessus)
ARCHITECTURAL_LAYER = Event/Transport (contacts → M^Z), en amont du terminal
```

Aucune prémisse posée ; aucun maître modifié ; aucun index choisi comme événement.

## 6. Huitième raccord S3 (Tour/fibre → lecture hauteur) : dérivation et transport T6

Ordre : dérivation phrase du maître → construction déjà prescrite → transport → théorème
inconditionnel ; aucune désignation demandée ; aucun objet `R` « index membre ∧ fonction
de T » recherché ; consommateur inchangé.

| phrase | construction fixée | transport | théorème |
|---|---|---|---|
| §1 « F(T) organise les membres authentiques à hauteur commune » ; math §1 `F(T) = {w : T(w)=T}` | appartenance `z ∈ F(T(z))` ; nœud `⟨T, ∃ z, T(z)=T⟩` | fibre → nœud (T2) et nœud → fibre (T6a) : même relation | `thm_T6_fibre_iff_node` |
| S3 « le comptage … lecture du même EV » ; math §4 « M^Z.primeAt » | rangs dans le même `M^Z` | ordre transporté fibre → hauteur : `h(z) ≤ n(z)` (chaque hauteur habitée sous `T(z)` est portée par un membre sous `z`) | `thm_T6_height_rank_le_member_rank` |
| composition sur un état | T4 ∘ T1, T5 ∘ T2, T6b | les deux lectures d'un même état = deux rangs `p_h`, `p_n` du même `M^Z`, `h ≤ n` | `thm_T6_two_readings_same_MZ` |

Build PASS, 0 sorry, axiomes `[propext, Classical.choice, Quot.sound]`.

Correction (ordre utilisateur) : la chaîne hauteur `stateHeightNode → nHeightEventMZOccurrence
→ fnPrimeAtRank` (T5, `thm_heightEventMZOccurrence_eq_canonicalPrime_unconditional`,
`thm_rhv4_betaChange_does_not_increment_primeEvent`) est une lecture légitime du même EV ;
ma classification « EV_HE interdite » de T5 est retirée. Le but `n ≤ h` issu de
`thm_transport_M1_pair_to_False` est abandonné (besoin d'un consommateur, pas du maître).

## 7. Raccord SAME_EVENT (M1) intégré — `Event/SameEventRaccord.lean`

Les deux chaînes sont compilées : membre → Tour/contacts → `p_{n(z)}` (T1, T4) et
fibre/nœud → `p_{h(z)}` (T2, T6, T5). Le raccord entre elles déjà établi par S2–S3 est
local (couple consécutif : `n` avance de 1 ; `h` avance de 1 si la hauteur change, reste
sinon — `thm_T2_consecutive_node_dichotomy`). Il est intégré en une identité globale,
sans hypothèse :

| théorème | énoncé |
|---|---|
| `thm_M1_member_eq_height_add_fibreLater` | `n(z) = h(z) + d(z)`, `d(z) = #{w ≤ z : w n'est pas le premier membre de sa fibre}` |
| `thm_M1_preOff_same_reading` | `d(z) = 0 → n(z) = h(z) ∧ Occ_MZ z = nHeightEventMZOccurrence (heightEventOf z)` (M1 sur la grammaire pré-OFF, lecture de `d = 0`) |
| `thm_fibreLaterCount_consecutive` | couple consécutif : `d(b) = d(a) + [T(b) = T(a)]` |
| `thm_M1_offPair_defect_succ` | couple OFF `(a,b)` : `n(b) = n(a)+1`, `h(b) = h(a)`, `d(b) = d(a)+1`, `b` membre postérieur de sa fibre |
| `thm_fibreLaterCount_pos_of_fibreLater` | membre postérieur de fibre ⇒ `d > 0` |

Build PASS (4020 jobs), 0 sorry, axiomes `[propext, Classical.choice, Quot.sound]`.

Lecture : les deux représentations du même EV coïncident exactement sur la grammaire
pré-OFF ; leur écart `d` est un cardinal de la grammaire Z porté uniquement par les
membres postérieurs de fibre. Sur le piège OFF, la lecture membre avance, la lecture
hauteur reste, et l'écart est porté par `b`. Aucune prémisse ; aucun index choisi comme
événement ; aucun théorème conditionnel nouveau (l'hypothèse `d(z) = 0` de
`thm_M1_preOff_same_reading` est une lecture de l'identité, pas une condition terminale).

## 8. Passe de reconstruction du début — P0 + P1 + P2 + P3 (`Event/Foundation.lean`, `Event/TowerReading.lean`)

Ordre utilisateur : reconstruire le socle depuis les seuls maîtres sémantique (S1–S3) et
mathématique (§1, §2, §5), sans OFF, miroir, terminal, premier, M1 ni consommateur ;
classer tout le Lean postérieur (T2–T6, M9, `thm_transport_offPair`, `SameEventRaccord`
`n = h + d`, terminaux) MILIEU — À REVALIDER, sans le supprimer ni le réparer.

| Étape | Phrase exacte (maître) | Construction mathématique | Théorème Lean | Dépendances | Compilé | Fidélité |
|---|---|---|---|---|---|---|
| P0 | S1 « Prendre exclusivement un vrai zéro non trivial de zêta » ; §1-Z « β(z)=Re, T(z)=Im, ordre_Z » ; math §1 « Z⁺ totalement ordonné (lexicographique hauteur puis position radiale) », « n(z) = #{w ∈ Z⁺ : w < z} » | `TNonTrivialZetaZero` (ζ(ρ)=0, 0<Re<1) → `TUpperNonTrivialZetaZero` (Im>0) → (β,T) projections du support → `LinearOrder` sur Z⁺ relevé par `fnZeroOrderKey` injective → `n(z) = ncard (Iio z)` | `thm_P0_member_is_true_zero`, `thm_P0_coordinates_determine_member`, `instLinearOrderUpperMember`, `thm_P0_lt_iff_precedes`, `thm_P0_lt_iff_height_radial_lex`, `thm_P0_consecutive_iff` (consécutivité interne à Z⁺), `thm_P0_index_eq_ncard_Iio` | RHV3 TrueZero, ZeroGapGrammar, MemberZeroSourceOccurrence (finitude de la fenêtre de zéros) | oui | exacte (objets réutilisés tels quels ; l'ordre devient une instance `LinearOrder`, pas une relation ad hoc) |
| P1 | S2 « un seul et même événement grammatical canonique EV, lu ensuite par les différentes représentations » ; math §1 « l'index d'un membre est n(z) » ; math §5 « n(b)=n(a)+1 ⇒ E(b)=E(a)+1 », « E(a) ↦ p_{n(a)} » | EV(z) := position de z dans la grammaire ordonnée = segment initial `{w ∈ Z⁺ : w < z}` ; succ := adjonction du membre traversé ; index := cardinal | `sCanonicalEvent`, `fnEventSucc`, `nEventIndex`, `thm_P1_event_determines_member`, `thm_P1_event_ssubset_iff` (a<b ↔ EV(a)⊂EV(b)), `thm_P1_eventIndex_eq_zeroSourceIndex` (index_EV = n, **démontré**, pas choisi), `thm_P1_eventIndex_strictMono` | P0 | oui | exacte : EV est un objet de la seule grammaire Z ; `nZeroSourceIndex` n'est que sa lecture d'index (math §1) |
| P2 | S2 « Consecutive_Z(a,b) → EV(b) = succ(EV(a)) → index_EV(b) = index_EV(a)+1 » | Iio b = insert a (Iio a) sur un couple consécutif ; cardinal +1 | `thm_P2_consecutive_event_succ`, `thm_P2_consecutive_eventIndex_succ`, `thm_P2_consecutive_zeroSourceIndex_succ` (redérivé, sans `thm_zeroSourceIndex_succ_of_consecutive`), `thm_P2_consecutive_events_distinct` | P0–P1 | oui | exacte |
| P3 | §1-T « Chaque vrai membre z possède une seule Tour intrinsèque trueTowerOf z … état(z,k), contacts(z,k), cellule(z,k) » ; S3/S5 « lectures ou transporteurs du même EV », « ces lectures doivent conserver l'identité de EV fixée à S2–S4 » ; math §2 « états, cellules et adresses sont des coordonnées internes de cette Tour » | z → EV(z) → `trueTowerOf z` → `towerStateAt z k` → contacts `(I_k, I_{k+1})` / `terminalCell` ; ce que la Tour conserve : (β,T) entier, donc la clé d'ordre, donc EV ; ce qu'elle n'ajoute pas : l'adresse k | `thm_P3_T1_state_transports_member` (T1), `thm_P3_T1_decoded_member_injective`, `stateOrderKey`, `thm_P3_state_decodes_orderKey`, `thm_P3_states_order_iff`, `thm_P3_same_contacts_same_event`, `thm_P3_same_orderKey_same_event`, `thm_P3_cell_decodes_member`, `thm_P3_tower_state_chain`, `thm_P3_address_is_not_event`, `thm_P3_consecutive_states_read_succ` | P0–P2, Tower/StateAddress (`towerStateAt` déplacé en amont depuis `Tower/SelectedState.lean`, hors de toute ancre première) | oui | T1 fidèle : conservé (énoncé identique, hébergé en amont ; le double de `Event/Transport.lean` reste, MILIEU) |

Direction des dépendances certifiée (`Diagnostics/P0P3DepAudit.lean`, clôture transitive
des constantes de chaque théorème, type + preuve) :

```
P0, P1, P2 : modules RHV touchés = {TrueZero, ZeroGapGrammar, MemberZeroSourceOccurrence,
             ZeroSourceReconstruction (uniquement la fenêtre finie de zéros :
             sSymmetricZeroWindow, finsetSymmetricZeroWindow, compacité du segment), Event.Foundation}
P3         : + {HarmonicTower, TrueTowerState, AlgebraicAxis (type de cellule), Tower.TowerOfTrueZero,
             Tower.AuthenticContacts, Tower.StateAddress, Event.TowerReading} et, du module
             Zeta.TrueOffMirror, la seule constante thm_trueMember_height_positive (= z.2, projection)
constantes interdites (Off, Mirror, RiemannHypothesis, Terminal, CellExit, Fibre, M9, Prime, Seam,
Occurrence, HeightEvent, Counting, Anchor, Law, Passage, MZ, Node) dans la clôture : AUCUNE
#print axioms : [propext, Classical.choice, Quot.sound] pour chaque théorème P0–P3
```

Classement : `Event/SameEvent.lean`, `Event/Transport.lean` (T2–T6, `thm_transport_offPair`,
`thm_transport_M1_pair_to_False`), `Event/SameEventRaccord.lean` (`n = h + d`), M9, terminaux :
MILIEU — À REVALIDER contre P0–P3 ; rien supprimé, rien réparé dans cette passe.

## 9. Passe P4–P6 (milieu, de P3 à M^Z = M) — 2026-09-18

Ordre utilisateur : produire/revalider en une passe le milieu, de P3 jusqu'à `M^Z = M`,
sans toucher au terminal OFF/RH. Nouveaux modules : `Event/FibreReading.lean` (P4),
`Event/OccurrenceReading.lean` (P5–P6), `Diagnostics/P0P6DepAudit.lean` (certificat).
`Event/Transport.lean` et `Event/SameEventRaccord.lean` revalidés : T1/T2/T6 et `n = h + d`
hébergés en amont, doublons remplacés par des alias, commentaires surclamants corrigés.

### 9.1 Quatre objets, jamais confondus (P4)

| objet | Lean | nature | détermine EV ? |
|---|---|---|---|
| EV(z) | `sCanonicalEvent z = Set.Iio z` | événement canonique complet | — |
| index_EV(z) | `nEventIndex (sCanonicalEvent z)` = `n(z)` | cardinal de EV | **oui** (`thm_P4_eventIndex_determines_event`, P0–P1 seuls) |
| heightNode(z) | `heightEventOf z = ⟨T(z), _⟩` | observable `T` de EV | ssi fibre singleton (`thm_P4_heightNode_determines_event_iff_fibre_singleton`) ; avec la position dans la fibre : oui (`thm_P4_heightNode_fibrePosition_determine_event`) |
| h(z) | `nZeroHeightEventIndex (heightEventOf z)` | #hauteurs distinctes des membres de EV(z), hors T(z) (`thm_P4_heightIndex_reads_event`) ; `h(w)=h(z) ⇔ T(w)=T(z)` | ssi fibre singleton (`thm_P4_heightIndex_determines_event_iff_fibre_singleton`) |

Verdict des anciens transports : T1 transporte (β,T), qui **détermine** EV ; T2 et T6
transportent **seulement l'observable** `T` (`thm_P4_T2_transports_observable_only`) ;
T4 transporte l'occurrence de EV (`thm_P5_T4_state_event_occurrence`) ; T5 transporte
l'occurrence **à l'index de hauteur** `p_{h(z)}`, égale à l'occurrence de EV ⇔ `d(z)=0`
(`thm_P5_T5_occurrence_eq_event_occurrence_iff`). Aucun ne transporte EV « lui-même » sauf
via (β,T) (T1) ou l'index (P4).

### 9.2 `index_EV(z) = h(z) + d(z)` (Production B)

`thm_P4_eventIndex_eq_heightIndex_add_fibreLater` (forme `n` :
`thm_P4_zeroSourceIndex_eq_heightIndex_add_fibreLater`) ; `d(z)` lit `succ_z(EV z)`
(`thm_P4_fibreLaterCount_reads_event`) ; `h + d` reconstruit **EV lui-même**
(`thm_P4_heightIndex_fibreLater_determine_event`) parce que l'index détermine EV. Cette
identité est une décomposition de l'index ; elle n'est **pas** baptisée SAME_EVENT.
`d = 0 ⇔ index_EV = h` (`thm_P4_eventIndex_eq_heightIndex_of_noFibreLater`, réciproque).
Consécutif : `d(b) = d(a) + [T(b)=T(a)]` (`thm_P4_fibreLaterCount_consecutive`, sans chainState).

### 9.3 Tableau P0–P6

| Étape | Phrase exacte (maître) | Construction mathématique | Théorème Lean | Dépendances | Axiomes | Compilé | Fidélité |
|---|---|---|---|---|---|---|---|
| P0–P3 | (cf. §8) | | | | std | oui | exacte |
| P4 | §1 « La fibre de hauteur organise les membres authentiques à hauteur commune. Elle n'est pas une nouvelle grammaire » ; S3 « Tour/fibre … lectures ou transporteurs du même EV » ; math §1 `F(T)={w∈Z⁺ : T(w)=T}` | `sHeightFibre T` ; nœud `⟨T(z),_⟩` observable ; `nFibrePosition z = #(EV z ∩ F(T z))` ; `h(z) = #(T''EV z \ {T z})` ; `d(z)` ; `index_EV = h + d` ; index détermine EV | `thm_P4_heightNode_iff_sameHeight`, `thm_P4_event_determines_heightNode`, `thm_P4_heightNode_determines_event_iff_fibre_singleton`, `thm_P4_heightNode_fibrePosition_determine_event`, `thm_P4_heightIndex_reads_event`, `thm_P4_heightIndex_eq_iff_sameHeight`, `thm_P4_heightIndex_le_eventIndex`, `thm_P4_consecutive_height_dichotomy`, `thm_P4_T2_transports_observable_only`, `thm_P4_fibreLaterCount_reads_event`, `thm_P4_eventIndex_eq_heightIndex_add_fibreLater`, `thm_P4_fibreLaterCount_consecutive`, `thm_P4_eventIndex_determines_event`, `thm_P4_heightIndex_fibreLater_determine_event`, T2/T6 (`stateHeightNode`, `thm_T6_fibre_iff_node`, `thm_T6_height_rank_le_member_rank`) | P0–P3, RHV3 HeightEventPrimeGap (`TZeroHeightEvent`, `nZeroHeightEventIndex`, `thm_consecutiveHeightEvents_index_succ`) | std | oui | exacte : la fibre n'est pas une grammaire (aucun index de fibre n'est un événement) ; le nœud est une observable |
| P5 | §2 « riemannZeta → vrais zéros → formule explicite → ψ → rPsiZeroChannel → fnReconstructGrammar → M^Z » ; math §4 « Occ_MZ(z) := M^Z.primeAt(n(z)) » | `occurrenceOfEvent E := (fnReconstructGrammar rPsiZeroChannel).primeAt (nEventIndex E)` ; `occurrenceOfEvent (EV z) = Occ_MZ z` | `eventReconstructedGrammar`, `occurrenceOfEvent`, `thm_P5_occurrenceOfEvent_chain`, `thm_P5_occurrenceOfEvent_eq_memberMZOccurrence`, `thm_P5_T4_state_event_occurrence`, `thm_P5_T5_node_occurrence`, `thm_P5_T5_occurrence_eq_event_occurrence_iff`, `thm_P5_two_readings_same_MZ` | P0–P4, Global/M9Port (RHV3 MemberSensitiveMZCorrespondence, ZeroSourceExplicitFormulaChannel) | std | oui | exacte : l'occurrence passe par la reconstruction, jamais par `fnPrimeAtRank` posé côté zéro |
| P6 | S4 « le Seam établit M^Z=M … EV_n ↔ événement premier canonique n … p_n → p_(n+1) deux occurrences successives et distinctes » ; math §5 « E(a) ↦ p_n, E(b) ↦ p_(n+1) ; donc, avant toute hypothèse OFF, p_n ≠ p_(n+1) » | Seam consommé : `M^Z.primeAt = fnPrimeAtRank` (`thm_M9a_M9b_components_unconditional`, issu de `smoothed_riemann_explicit_formula` → `psiRecoveredFromZeros_eq_psi` → `thm_M9aChannelIdentityOnNaturals_proved`) | `thm_P6_occurrenceOfEvent_eq_primeAtRank`, `thm_P6_occurrenceOfEvent_isPrime`, `thm_P6_occurrence_determines_event`, `thm_P6_consecutive_occurrence_succ`, `thm_P6_consecutive_occurrence_eq_primeSuccessor`, `thm_P6_prime_succ_ne`, `thm_P6_full_chain` | P0–P5, chaîne analytique RHV3 (non réécrite) | std | oui | exacte ; produit avant OFF |

### 9.4 Certificat (`Diagnostics/P0P6DepAudit.lean`)

Clôture transitive (type + preuve) : P4 = 59 746 constantes, modules RHV5 = {Foundation,
TowerReading, FibreReading, Prime.HeightEventPrimeGap} ; P5 = 65 689, + {M9Port,
OccurrenceReading} et la chaîne analytique RHV3 (PerronPort, P4Port, ZetaPerron*,
ZetaSmoothed*, ZeroSourceExplicitFormulaChannel, MemberSensitiveMZCorrespondence) ;
P6 = 65 668. Constantes/modules interdits (`Off`, `trueOffMirror`, `RiemannHypothesis`,
`S7`, `S8`, `S9`, `FibreOccurrenceLaw`, `CellExitLaw`, `ProgressionLaw`, `Terminal`,
`sorryAx`, `SameEventRaccord`, `Event.Transport`, `RHV5Fresh.Bridge`, `CountingChain`,
`SelectedState`, `M1_pair`) : **aucun** dans les trois clôtures. `#print axioms` =
`[propext, Classical.choice, Quot.sound]` pour P4–P6, `thm_M9aChannelIdentityOnNaturals_proved`
et `smoothed_riemann_explicit_formula`. `lake build` PASS (4026 jobs), 0 sorry.

## 10. Passe « piège » (A–F) — 2026-09-19

### 10.1 A — armement (`Event/PreOffTrap.lean`, compilé, clôture sans OFF)

`thm_preOff_trap (hab : consécutifs a b) (Sa) (Sb)` regroupe : `EV b = succ EV a` (P2) ;
`Oa.terminalCell = Sa.terminalCell`, `Ob.terminalCell = Sb.terminalCell` (rfl) ;
`Oa.terminalPrimePosition.val = Occ_MZ a = occurrenceOfEvent (EV a) = p_n` ;
`Ob.terminalPrimePosition.val = Occ_MZ b = occurrenceOfEvent (EV b) = p_{n+1}` ;
`Oa.terminalPrimePosition.val ≠ Ob.terminalPrimePosition.val`.
Clôture : Event.{Foundation, FibreReading, OccurrenceReading, PreOffTrap}, Bridge.MemberSensitivePreOffWeld,
Global.M9Port, Prime.DiscreteEvents ; interdits (PIsOffCriticalLine, Off.*, trueOffMirror, RH, S7–S9,
lois, Terminal, sorryAx) : aucun. Axiomes standard. **PRE_OFF_TRAP = COMPILED.**

### 10.2 B — application (`Off/TrapApplication.lean`)

`thm_off_exists_fibre_passage` (trueOffMirror → passage consécutif a,b dans la fibre de z, sans supposer
z, z* consécutifs) ; `thm_off_passage_trap_advance` : sur ce passage, ∀ Sa Sb, pointeurs distincts.

### 10.3 C — ce que la géométrie OFF livre (compilé) et ce qu'elle ne livre pas

* `thm_off_passage_height_reading_invariant` : même nœud, même h, même `p_h` — la lecture hauteur
  ne saute pas (c'est la lecture S7 du maître, sur EV_height).
* `thm_off_passage_two_readings` : le pointeur `terminalPrimePosition` est la lecture EV ;
  lecture hauteur = lecture EV en m ⇔ d(m)=0 ; d(b)=d(a)+1 ; les deux coïncidences sont incompatibles.
* `thm_noJump_target_iff_false` : sur tout passage consécutif, `Oa.tPP = Ob.tPP ↔ False`.
  La cible C n'est pas un énoncé OFF-spécifique dérivable des Tours/contacts/cellules : c'est
  la négation de A.
* `thm_offNoJump_iff_noOff z : (OFF z → POffNoJump z) ↔ ¬ OFF z` ;
  `thm_offNoJump_forall_iff_riemannHypothesis : (∀ z, OFF z → POffNoJump z) ↔ RiemannHypothesis`.

**Proposition manquante exacte** (provenance : maître sémantique S3, contrat `EV_Z = EV_height`,
et S7 `EV(z*) = EV(z)`) : pour z OFF et son passage extrait a<b de même hauteur,
`sCanonicalEvent b = sCanonicalEvent a` lu *comme* l'égalité des nœuds de hauteur — c'est-à-dire
que la lecture hauteur soit la lecture arithmétique de b (`d(b)=0`). P4 prouve
`thm_P4_heightNode_determines_event_iff_fibre_singleton` : ce contrat vaut ssi la fibre est un
singleton ; sur la fibre OFF il équivaut à ¬OFF. Il n'est dérivable d'aucun théorème Tour/contact/
cellule du corpus (A24–A29 : tous compatibles, cf. mémoire) ; il n'est pas posé en hypothèse.

**OFF_NO_JUMP = NOT DERIVED (portée compilée : ≡ ¬OFF ≡ RH). OFF_FALSE = NOT COMPILED. RH_FOUND = FALSE.**
