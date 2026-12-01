# Rapport maître — reconstruction des écarts premiers par accumulation spectrale exacte des Tours
(mission de l'auteur, exécutée le 2026-11-03 ; dépôt `csim-cognitive-labs/zeta24-lean`, branche `main`)

## 1. Méthode mathématique (chaîne §2 de la mission, avec statut de chaque flèche)

Zéros → Tours → Contacts → Intervalles → Contributions signées → Accumulation collective → Cassures → Événements premiers
→ Écarts premiers. Chaque flèche a reçu définition, justification, implémentation numérique (`E414_…/scripts/contact_common.py`),
déclaration Lean, statut de preuve et test indépendant ; le détail est dans `CONTACT_ACCUMULATION_CIRCULARITY_AUDIT.md` §3.

* **Tour** : `towerValue ρ x = x^ρ/ρ` ; canal intégré `integratedTower ρ x = x^ρ/(ρ(ρ+1))` = Tour divisée par `ρ+1`
  (`integratedTower_eq_geometric_div` : c'est la transformation de phase exacte entre les deux canaux, décalage −arg(ρ+1)).
* **Contacts** : `contactAt β T k = exp((arctan(T/β)+kπ)/T)` (réutilisé de `windingContact`) ; rapport e^{π/T}, pas
  logarithmique π/T, intervalle positif ; **`contact_is_axis_passage`** : au contact, Im(x^ρ/ρ) = 0 (passage sur l'axe réel).
  La position dépend de β par la phase (en (½−β)/T², E418), le pas de T seul.
* **Accumulation** : `contactVariation` (valeur complexe conservée), `accumulationFrom` (bords obligatoires) ;
  **`contact_accumulation_eq_endpoint_difference`** : A_ρ(a,x) = F(x) − F(a) pour toute F ; `_partition_independent`.
* **Collectif** : `collectiveAccumulation` sur une famille finie, chaque Tour sur ses propres contacts ; égal à la différence
  spectrale finie ; additif, enchaînable, découpable, indépendant de l'ordre ; **réel** sur une famille stable par conjugaison
  (`finite_contact_accumulation_real`, multiplicité conservée par `zetaZeroMultiplicity_conj`). Convention : liste des
  hauteurs positives ⇒ facteur 2·Re.
* **Somme infinie** : canal intégré absolument convergent, limite par hauteur compilée
  (`integrated_accumulation_limit`, `tendsto_lowFrequencies_atTop`) ; canal brut : série non absolument convergente,
  formule explicite brute ISOLÉE comme prémisse nommée `RawExplicitFormulaAt x` (définition `Prop`, jamais un axiome) ;
  théorèmes conditionnels `raw_contact_limit_at_continuity`, `raw_contact_limit_at_jump`,
  `contact_limit_preserves_arithmetic_jump` ; inconditionnel : `psi_half_difference` (ψ(n+½) − ψ(n−½) = Λ(n)).
* **Cassures** : `spectralPrimitive = fond + canal des zéros` (défini côté spectral) ; **`reconstructedPsi_eq_psi`**
  (N ≥ 2, formule explicite lissée compilée) ; `reconstructedVonMangoldt_eq` (N ≥ 3).
* **Événements premiers** : opérateur arithmétique supplémentaire **`vonMangoldt_eq_log_iff`** : Λ(N) = log N ⟺ N premier
  (une puissance pᵏ porte log p < log N) ; `reconstructedPrimeEvent_iff`.
* **Écarts** : `reconstructedPrimeAtRank` (Nat.nth sur le prédicat spectral), **`reconstructedPrimeGap_eq_actualGap`**,
  `reconstructedPrimeSuccession`, **`contact_accumulation_reconstructs_prime_gaps`**.
* **Composition terminale** (`ContactAccumulationChain.lean`) : `contact_chain_arithmetic`,
  `psiRemainder_limit_contact_accumulation` (le reste brut d'E405 est la limite des accumulations moins N),
  `riemannHypothesis_of_contact_accumulation_bound` (conditionnel, prémisse ⟺ RH), `off_member_forces_contact_excess`.

## 2. Audit historique (phase 1)

22 expériences auditées (tableau complet reproduit ci-dessous, §9). Faits saillants : les contacts exp((arctan(T/β)+kπ)/T)
étaient déjà calculés (E302, E342, E401–E403 avec 2 001 052 zéros) ; les sommes x^ρ/ρ (E404, E405) et x^ρ/(ρ(ρ+1))
(E402, E403, E406–E411) aussi ; **aucune expérience ne reconstruisait Λ(n) point par point ni les écarts sans fournir le premier
suivant** (E404 lisait le saut log p sur des écarts choisis ; E332/E336 le canal de comptage J). Module Lean manquant cité par la
mission : `StrictRaccordHierarchy.lean` n'existe pas (il y a `TowerHierarchy.lean`, `TowerRaccord.lean`) ; E413 absente.
Aucun résultat compilé n'a été recréé : `windingContact`, `rawBackground`, `chebyshevMidpoint`, `lowFrequencies`,
`channel_eq_packet_add_complement`, `smoothedZeroPrimitive_nat_difference` sont réutilisés ; quatre collisions de noms
évitées (`conjIndex`, `geometricTower`, `contact_ratio`, `contact_log_step` existaient avec d'autres sens).

## 3. Expériences exécutées (pré-enregistrées au commit 40b21a0a, exécutées ensuite ; chaîne 06:04–06:11 UTC, 7,5 min)

| Exp. | Objet | Résultat | Fichier |
|---|---|---|---|
| E414 | identité des accumulations, 3 → 2 001 052 zéros, jusqu'à 32 M de contacts | 12/12 à l'arrondi (erreur ≤ 7e−15, borne d'arrondi 1e−11) ; float32 : 8e−6 | `E414_…/RESULTS.md` |
| E415 | Λ̂ depuis les zéros, 4 approches, 11 troncatures, 3 fenêtres | B : rms·T_max = 323 constant ; W1 rms 2,9e−4 à 2 001 052 zéros ; C = D à 6,7e−16 | `E415_…/RESULTS.md` |
| E416 | écarts sans premier suivant, règle sans seuil | **60/60 écarts de W1 exacts dès 1 000 zéros ; W2 dès 10⁵ ; W3 dès 10⁶** ; divergences aux petites troncatures aux rangs 3, 7, 15, 30, 50 | `E416_…/RESULTS.md` |
| E417 | limite, Gibbs, largeur | largeur 10–90 % = 0,82–0,95 × πp/T_max ; Gibbs ≈ 9 % constant ; B ∝ 1/T_max | `E417_…/RESULTS.md` |
| E418 | quartet OFF synthétique (rangs 1, 100, 2000 ; β 0,3/0,45/0,49) | défaut ≤ borne démontrée (max 0,54 borne) ; 0 erreur de primalité sur 18 cas ; compensation possible par amplitudes réelles (3e−15) | `E418_…/RESULTS.md` |
| E419 | raccord avec la grammaire | découpage indifférent (4e−16) ; une valeur par écart contre 4 M de paramètres ; **aucune contrainte nouvelle** | `E419_…/RESULTS.md` |

## 4. Théorèmes compilés (six modules isolés, NON ajoutés à `RHV6Fresh.lean`, 102 déclarations, aucun `sorry`,
axiomes [propext, Classical.choice, Quot.sound] sur tous les `#print axioms`)

`Terminal/ContactValueGeometry.lean` (22), `Terminal/CollectiveContactAccumulation.lean` (23),
`Terminal/ContactSpectralLimit.lean` (21), `Terminal/RawEventReconstruction.lean` (15),
`Terminal/PrimeGapReconstruction.lean` (15), `Terminal/ContactAccumulationChain.lean` (6).
Commande : `lake build RHV6Fresh.Terminal.ContactAccumulationChain` (9 045 jobs, succès). La cible par défaut
`lake build RHV6Fresh` échouait depuis le 2026-10-20 (`windowProjection` déclaré deux fois, dans
`SpectralWindowProjection.lean` et `GapTranslationInvariance.lean`) ; corrigée le 2026-11-03 sur ordre de l'auteur
par renommage `windowProjection → logWindowProjection` dans le module E350 et son seul dépendant `GapDemandStability`
(aucun énoncé modifié, `DemonstrationChain` et ses imports intacts) : `lake build RHV6Fresh` réussit (9 064 jobs).

## 5. Objectifs ouverts et prémisses isolées

1. **`RawExplicitFormulaAt x`** (formule explicite brute, convergence symétrique vers ψ₀) : classique, non compilée ; isolée
   comme hypothèse explicite des trois théorèmes du canal brut. Elle n'est pas équivalente à RH.
2. **La borne aux rencontres** (`∀ ε, ∃ C, |ψ̂(E) − E| ≤ C E^{1/2+ε}` aux deux côtés de chaque événement brut) : prémisse de
   `riemannHypothesis_of_contact_accumulation_bound`, équivalente à RH, JAMAIS posée. C'est le même manque unique que §19.35.3
   et §19.36.5.
3. `raw_contact_limit_at_jump` ne couvre que les demi-entiers ; la valeur exactement au saut (convention ψ₀) n'est pas lue.

## 6. Analyse de convergence
Canal intégré : erreur rms de Λ̂ = 323/T_max sur trois décades (E417), aux événements comme hors ; lisibilité d'une fenêtre
autour de x dès T_max ≳ πx. Canal brut : largeur de transition πx/T_max (vérifiée à 5–18 % près), dépassement de Gibbs fixe
≈ 9 % du saut, jamais décroissant ; la cassure est localisée, non reproduite exactement, par toute troncature.

## 7. Analyse OFF (E418, E419, Lean)
Un membre OFF déplace ses contacts de (½−β)/T² (invisible pour T grand), change son amplitude en x^β, et pour la paire
miroir ajoute un membre d'amplitude x^{1−β} qui domine. Le défaut sur Λ̂ est borné par 2[(n−1)^{−½} + Σ(n−1)^{Re ρ−1}]
(tenu 18/18), dépasse le résidu de troncature, mais ne change pas la lecture des cassures ni les écarts reconstruits, et il
est compensable à 3e−15 par des amplitudes réelles de 1 000 zéros de ligne (non entières). Lean : un membre OFF force un
événement brut où la limite des accumulations moins E dépasse C·E^θ (`off_member_forces_contact_excess`, E405 réécrit) ;
la contradiction exigerait la borne du §5.2. **Aucune rigidité nouvelle** : l'accumulation par contacts est un télescopage.

## 8. Non-circularité et conséquences pour RH
Voir `CONTACT_ACCUMULATION_CIRCULARITY_AUDIT.md`. Résumé : définitions reconstruites purement spectrales (vérifié par grep) ;
validation après coup ; aucun seuil ; données tronquées déclarées ; hauteurs sur la ligne = hypothèse de données du jumeau
numérique seulement. **Niveaux atteints : 1, 2, 3 (canal intégré ; canal brut conditionnel), 4, 5 (à troncature finie sur
les fenêtres testées, et en limite par théorème). Niveaux 6 et 7 : NON atteints.** RH n'est pas démontrée ; aucune prémisse
équivalente à RH n'est posée.

## 9. Prochaines obligations de preuve, précisément identifiées
* Le manque unique reste : une majoration du NIVEAU du reste brut aux rencontres (exposant ½+ε) qui lise les phases et non
  le comptage (§19.36.5) ; l'accumulation par contacts ne la fournit pas (télescopage).
* Si l'auteur veut le canal brut compilé : porter la formule explicite brute (prémisse `RawExplicitFormulaAt`), travail
  analytique indépendant de RH, qui ne change pas le manque unique.
* E418 §4 : chercher une borne excluant la compensation par des multiplicités ENTIÈRES à hauteurs conservées est possible
  numériquement (programmation entière), mais ne dit rien de hauteurs différentes ; non lancé (hors mission).

## 10. Inventaire d'audit (phase 1, 22 expériences)

| Objet | Fichier | Théorème ou expérience | Résultat réel | Réutilisable | Limite |
|---|---|---|---|---|---|
| Raccords par écart premier | `E305_FixedGapRaccords/README.md` | Lean `FixedGapRaccords` (16 théorèmes) ; reconstruction aveugle (β,T) depuis 600 écarts | T3 FAIL (grille trop courte) ; T3b PASS 12/12 à 2e−13 | `prime_gap_contributions_determine_point` | Identifie β, ne le contraint pas |
| Sommes S_N sur les mêmes écarts | `E332_SuccessiveSumsSameGaps/README.md` | S_3 à S_5000 contre D_n, 167 écarts | RMS 0,488 → 0,015 ; Gibbs 0,086–0,090 non décroissant | script, CSV | Rien ne fixe β |
| Inversion premiers → zéros | `E334_InversePrimeSpectralReconstruction/README.md` | Transformée fenêtrée, 106 modes | 100/100 fréquences, β̂−½ ≤ 1,4e−8 ; C v1 et J1 ÉCHEC | `common.py` | Requalifié par E336 |
| Matrice locale/globale | `E336_LocalGlobalGapMatrix/README.md` | 24 contrôles P1–P4 | 21 PASS, 3 FAIL ; aucune contrainte au-delà du télescopage | identités P1/P2 | Aucune fréquence locale |
| Mission E342 | `E342_InversionAndPrimeProof/MISSION_OPUS.md` | cahier des charges | aucun résultat | non | — |
| Amplitude sous RH | `E342_OnAmplitudeCheck/OnAmplitudeCheck.lean` | `amplitude_constant_of_riemannHypothesis` | équivalence compilée amplitude constante ⟺ β = ½ | lemmes | conditionnel à RH |
| Inversion trois zéros | `E342_PrimeInversionThreeZeros/REPORT.md` | moindres carrés ; contacts Z/D/C | 123 PASS, 2 FAIL ; contacts à 9e−15 | producteur, validateur | prior N(30) = 3 ; `:484` ouvert |
| Inversion depuis les écarts | `E343_GapInverseCountingPlane/README.md` | courbes −2Re Ei | 13 PASS, 1 FAIL ; ρ1–ρ3 à 5e−3 | règles R1–R4 | précision 1e−2 |
| Deux rencontres, 5000 écarts | `E349_TwoMeetingInversion5000Gaps/README.md` | canal lissé, 5 modes | β̂ 0,498–0,520 ; étape 4 NÉGATIVE | identification | β lisible sur l'horizon entier seulement |
| Registre des trois Tours | `E401_ThreeTowersRegister/README.md` | 168 écarts, canaux brut/Ei/lissé | télescopage ≤ 2e−30 ; 0/168 égalités (prévu) | registre | aucune conclusion sur β |
| Contacts collectifs | `E402_CollectiveContacts/README.md` | 1229 écarts, 2 001 052 zéros ; paire 0,3/0,7 | identité 1,44e−7 ; 0/468 au-dessus des bornes ; rigidité non obtenue | `CollectiveContactRigidity.lean` | `CrowdRadialRigidity` ⟺ RH |
| Amplitudes aux rencontres | `E403_AmplitudeMeetings/README.md` | dépôts −x^ρ/(ρ(ρ+1)) ; OFF rang 2000 | β lu à 1e−12 ; 0/1229 au-dessus des bornes | lecture radiale | exige la liste complète |
| Profil le long des écarts | `E404_ContactSumProfile/README.md` | canaux brut/lissé ; blocs OFF | montée = écart, chute = log p (≤ 0,06) ; P-E2 FAUSSE | décomposition par fréquence | cassure exige T ≈ πp |
| Reste brut aux rencontres | `E405_RawMeetingRemainder/README.md` | identités `RawMeetingRemainder` | exactes jusqu'à 2e6 ; A tautologie, B morte | identités | constance par membre ⟺ RH |
| Canal brut spectral | `E406_E411_RawSpectralChannel/README.md` | 37 déclarations | résidu 2,4e−2 à 4,3 ; borne K(H) lâche | décomposition fréquentielle | E411 sans borne |
| Trois Tours en 3D | `E302_…/README.md` | 1235 contacts | 82 PASS ; RMS J 0,687 → 0,031 | `contacts.csv` | ON seulement |
| Synchronisation par écart | `E309_…/README.md` | 5000 zéros, insertions ON/OFF | 0/1229 raté ; configurations fabriquées : défaut partout | protocole | ON fabriqué échoue autant qu'un OFF |
| Reconstruction autour de li | `E322_…/README.md` | 20 fréquences (X = 1e8) | 16 PASS ; β exclu ≤ 0,49996 (mode 1) | cellule moyennée | canal J non formalisé |
| Résultante de dix zéros | `E331_TenZeroResultant/README.md` | 3 contre 10 zéros | RMS 0,525 → 0,437 | partiel | pas de liaison contact → premier |
| Premiers → comptage | `E338_PrimeToCountingPlane/README.md` | pics + amplitudes libres | β 0,41–0,54 : négatif | non | amplitude libre (erreur de méthode) |
| OFF nouvelle hauteur | `E347_…/README.md` | paire 0,3/0,7 à T = 35,5 | RMS 0,31 ; résidu requis 0,55 | diagnostic | pas une borne de queue |
| Somme exacte aux rencontres | `E391_SommeExacteAuxRencontres/README.md` | N parts, 5000 zéros | erreur relative 3e−4 à 0,064 | oui | hauteurs connues en entrée |
