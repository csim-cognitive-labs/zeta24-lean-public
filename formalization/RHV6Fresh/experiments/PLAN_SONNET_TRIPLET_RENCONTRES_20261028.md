# PLAN SONNET — rencontres obligées, fréquence attendue, amplitude sur fenêtres (2026-10-28)

Rédigé par Fable 5.1 à la demande de l'auteur, à partir du graphe de causalité collé le 2026-10-28, après vérification de
chaque nom et chaque chiffre contre le dépôt. Formalisation en mots : `RHV6final_STRATEGIE_SEMANTIQUE.md` §15.
Exécutant : Sonnet 5.5. Règles en vigueur : aucun `sorry`/`admit`/axiome ; aucune hypothèse équivalente à RH posée comme
acquise ; aucune modification de la chaîne terminale sans plan soumis ; jumeau déterministe pour toute conclusion numérique ;
aucune exécution longue (minutes, `nohup`, protocole borné) ; TimesFM suspendu ; hauteur jamais lue directement depuis les écarts.

## 0. Vérification du texte inspirant (faite)

| Élément cité | État dans le dépôt |
|---|---|
| `imposed_joint_gap`, `gapDemand_eq_sum`, `remainder_growth_of_blocks`, `HorizontalMirrorRealization`, `ExpectedFrequencyRises` | existent (GeneratedFrequency, GapDemandStability, PrimeBlockDecomposition, HorizontalExclusion, DemonstrationChain) |
| `expected_le_counted_lt_expected_false`, `thm_mirrorPhaseDisplacement_abs_lt_halfStep`, `authenticTowerAddress`, `AdmissibleResponse`, `SpectralZero`, `DyadicBound` | n'existent pas |
| énoncés voisins réels | `expected_le_counted` (DemonstrationWithoutRH.lean:99), `mirror_counted_lt_expected_iff` (Direct/MirrorCount.lean:164), `countedPrimeAt_lt_expected_of_contact`, `mirror_contacts_never_coincide`, `mirror_amplitude_ratio`, `amplitude_exponents_eq_iff_onLine` (HorizontalExclusion.lean), `interlacing_frequency_reading` (InterlacingLink.lean:45) |
| 2 000 000 zéros, τ15 = 25 572, τ51 = 25 571 | réels : `experiments/data/odlyzko_zeros6_2001052.txt` (36 Mo, SHA-256 2ef7b752…), E2M 88 055 transitions ; l'inventaire dit « ne pas appeler ce lien causal » |
| « contradiction terminale certifiée dans Lean 4 » | FAUX : `riemannHypothesis_terminal` est conditionnel à `ExpectedFrequencyRises`, elle-même ⟺ RH (l.971) |
| ΔE(X) = E(X) − ½E(X/2) − 3/8·X², « invariant dyadique Q(T) de Luna » | n'existent pas dans le dépôt ; la borne O(X^{3/2+ε}) sur le reste intégré est ⟺ RH (compilé : `remainder_growth_of_blocks` + `smoothedRemainder_growth_bounds_zero` ⇒ Re ρ ≤ θ) |
| pentes d'amplitude 0,057 / 0,155 | E387 contrefactuel SYNTHÉTIQUE (β = 0,55 / 0,65), pas des écarts réels ; sur réel : pentes par rang −0,05…+0,08 (bruit) ; amplitude par bloc 0,56–1,41 (exact) |

Verdict sur les quatre hypothèses : H1 contrôle seulement ; H2 à mesurer (E388) ; H3 interdite (RH déguisée) ; H4 plan préalable.
Verdict sur les expériences : Exp 1 retenue (E388) ; Exp 2 (TimesFM) suspendue ; Exp 3 retirée (mesure numérique de RH, sans valeur de preuve).
Verdict sur les tentatives Lean : L1 sans `sorry` (forme prémisse nommée) ; L2 après E388 ; L3 inutile (déjà compilé, prémisse = RH) ; L4 = changement de la chaîne, plan d'abord.

## 1. Hygiène (immédiat)
- Bandeaux de retrait sur `E386_ServiceEcartVoieT_VoieBeta/README.md` et `MODELE_CAUSAL_SERVICE_ECART_20261028.md` (faits dans ce commit).
- Toute citation d'E387 distingue réel / jumeau / synthétique.

## 2. E389 — rencontres obligées et fréquence attendue (priorité 1, sens du graphe)
But : mesurer, depuis les écarts réels seuls, si la demande résiduelle après les k premiers membres impose les positions des
rencontres du membre k+1, et si l'espacement de ces rencontres (donc la fréquence attendue) est strictement plus fin que celui du
membre k. Protocole : pré-enregistrement (`E389_PREREG.md`) ; premiers ≤ 3·10⁵ (même fenêtre qu'E387) ; pour k = 1..7, résidu
R_k = demande des écarts − somme des k contributions imposées ; lecture des cassures de R_k (positions des rencontres obligées) ;
espacement médian en coordonnée logarithmique ; fréquence attendue = π / espacement ; comparaison à la hauteur réelle du membre
k+1 (contrôle a posteriori, jamais entrée). Jumeau déterministe : même lecture sur la formule explicite tronquée. Contrefactuel :
remplacer le membre k+1 par une paire miroir synthétique à la même fréquence (β = 0,45/0,55) et vérifier que l'espacement lu ne
change pas (fréquence insensible) mais que la somme en chaque rencontre n'est plus exacte (amplitude). Durée cible < 5 min.
Sortie : `e389_results.json`, `e389_run.log`, `README.md` avec les trois statuts (réel / jumeau / synthétique).

## 3. E388 — multi-membres, résolution d'amplitude (H2)
But : taille minimale K* de fenêtre de membres consécutifs telle que la somme vectorielle des amplitudes dépasse le bruit par bloc
(0,56–1,41 sur un membre) pour une dérive radiale injectée δ ∈ {0,01 ; 0,03 ; 0,05} sur UN membre de la fenêtre.
K ∈ {10, 50, 100} ; zéros Odlyzko (5 000 suffisent) ; jumeau déterministe ; mêmes blocs qu'E387. Isolation du membre par ses
voisins en fréquence, pas par bloc (proposition E387). Résultat attendu : courbe K* (δ). Durée cible < 5 min, `nohup`.

## 4. Lean — module isolé `RHV6Fresh/Terminal/TripletReadings.lean` (non importé par la chaîne)
Contenu, sans `sorry` :
- définitions en mots-code des trois lectures d'un membre sur un écart à partir de `jointTerm`/`smoothingPhase` : lecture
  d'amplitude (rapport des poids aux deux bords = (p'/p)^β), lecture de fréquence (avance de phase = T·log(p'/p)), lecture de
  calage (phase au bord) ;
- théorème compilé « trois lectures, deux inconnues » : les lectures d'amplitude et de fréquence déterminent (β, T) ; corollaire :
  si la lecture d'amplitude vaut exactement la racine carrée de la largeur relative, alors β = 1/2 (réutilise
  `amplitude_exponents_eq_iff_onLine`) ;
- L1 en forme prémisse : `def AmplitudeImposedByGaps (w) : Prop` (la lecture d'amplitude du membre est celle qu'impose
  `imposed_joint_gap` sur tout écart) ; `theorem off_triplet_incompatible (hOFF : β ≠ 1/2) (h : AmplitudeImposedByGaps w) : False`
  n'est écrit QUE si sa preuve est complète ; sinon on écrit la réduction compilable
  `theorem radial_half_of_amplitudeImposed (h : AmplitudeImposedByGaps w) (hExact : …) : β = 1/2` et l'on déclare ce qui manque
  en prémisse nommée. `#print axioms` sur chaque théorème ; build de ce seul module (`lake build RHV6Fresh.Terminal.TripletReadings`).
- Interdit : importer ce module dans `DemonstrationChain.lean` sans plan séparé soumis à l'auteur.

## 5. Ordre, livraison, arrêt
Ordre : §1 → §2 (E389) → §4 (Lean) → §3 (E388). Après chaque étape : commit + push sur `main` (pas de vérification Haiku).
Chaque rapport à l'auteur : en mots, sans formule ; réel / jumeau / synthétique séparés ; aucune évaluation de RH.
Arrêt obligatoire et question à l'auteur : seconde obligation (énoncée par l'auteur, non décrite) ; toute modification de la chaîne.
