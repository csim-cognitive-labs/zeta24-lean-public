# Inventaire old_gap_1 — génération antérieure `rh_gap_criterion` (Lean)
Racine : /opt/zeta24-lean/formalization/rh_gap_criterion/ (abrégé `R/`). Méthode : docstrings de module + énoncés de théorèmes extraits de chaque fichier de la liste (149 fichiers
  .lean, aucun .md dans la liste). Le statut COMPILÉ n'est PAS vérifié ici (aucun build, lecture seule) : il signifie « énoncé présent comme théorème sans `sorry` visible dans le
  fichier » ; seul le compilateur tranche.

## A. Petits fichiers d'audit / contrats (axiomes, `#print axioms`, `example`)
- `R/RiemannHypothesisProof/RHV2OffContradiction.lean` : une seule ligne de doc : « V2 s'arrête à S29 ; aucune prémisse de fidélité équivalente à RH n'est admise pour fabriquer S81 ».
  Statut : NO-GO / garde-fou (pas de contenu théorème). Interdit d'importer une prémisse ÉQUIVALENTE-À-RH.
- `R/RhGapCriterion/PrimeDeterminesZetaAndZerosAudit.lean`, `Round23TerminalClosureAudit.lean`, `ZetaExactModalProjectionP5Audit.lean`, `ZetaNontrivialZeroResidueSeriesP4_5Audit.lean`,
  `ZetaTrivialZeroResidueSeriesP4_5Audit.lean`, `ChebyshevThetaAbelBridgeAudit.lean` (Round 25-G1 pont Abel chebyshevθ/piReal), `ZetaSmoothedExplicitFormulaP4_6Audit.lean`,
  `Round26B4ConstellationRefinementTableAudit.lean`, `PerronPort/Audit.lean` : audits `#print axioms` (docstring seule) des chaînes correspondantes ; attendu : axiomes standard
  [propext, Classical.choice, Quot.sound]. Statut : COMPILÉ-AUDIT (le résultat du `#print` n'est visible qu'au build). PerronPort/Audit : la formule de Perron prouvée est LISSÉE, noyau
  x^s/(s(s+1)) : pour x>1 intégrale = 1−1/x, pour 0<x<1 intégrale = 0 ; jamais la formule brute de ψ(x) (donc pas de lecture directe des écarts premiers).
- `R/RhGapCriterion/OfflineZeroIncompatibilityAudit.lean` : audit de la chaîne « incompatibilité d'un zéro hors-ligne » (étapes 25-A..G, M.37, M.44). Dit : 4 déclarations
  inconditionnelles dépendantes de ρ (25-A, 25-B/C amplitude, 25-F), 3 corollaires globaux M.37 indépendants de ρ qui NE déchargent PAS 25-C/D/E ; 2 déclarations CONDITIONNELLES
  (théorème de clôture 25-G et corollaire trivial) dépendant d'hypothèses explicites `hWT`, `hnoncancel` (arguments de fonction, invisibles au `#print axioms`). Round 25-G2 (M.44) :
  pont exact amplitude/mode/résidu lissé-non lissé, inconditionnel. PRÉMISSES OUVERTES : `hWT`, `hnoncancel`.
- `R/RhGapCriterion/Round23TerminalClosureContract.lean`, `ZeroPrimeTerminalReconstructionContract.lean` : `example`s de contrat : compte pondéré des zéros = π pondéré
  (zerosWeightedCount x = PiWeighted x (canonicalPiCutoff x), x≥2) ; zerosPrimeCountReal x = piReal x ; zerosPrimeCount n = piCount n ; zerosPrimePosition n = p n (n-ième premier) ;
  zerosPrimeGap n = gnat n (écart premier). Statut : COMPILÉ-CONTRAT (exemples), mais l'objet « zerosPrime* » est une reconstruction des premiers depuis les zéros (sens zéros →
  premiers), pas premiers → zéros.
- `R/RhGapCriterion/Round26BASemanticGlobalClosure.lean` : deux théorèmes CONDITIONNELS : si un schéma de loi de rigidité de passage indépendant (`IndependentPassageRigidity` du raccord
  structurel sémantique canonique, pour tout z avec z+2 ≤ card des représentants positifs de hauteur ≤T) tient, alors tous les zéros positifs de hauteur ≤ T sont sur la droite critique
  (independent_passage_law_scheme_forces_bounded_critical_line) et globalement tout zéro non trivial a Re = 1/2 (independent_passage_law_scheme_gives_global_critical_line). La loi est
  une HYPOTHÈSE (non démontrée ici) : statut ÉQUIVALENT-À-RH / OUVERT (clé, pas entrée).
- `R/RhGapCriterion/Round25M52MellinZetaIdentity.lean` : mission M.52 §10, « EN COURS, non terminé » : cible psiErrorMellin s = 1/(s−1) + ζ'/ζ(s)/s pour Re s>1 : NON ATTEINT (aveu
  explicite dans la doc). Seul premier maillon compilé : ∫_1^∞ x^{-s}dx = 1/(s−1) pour Re s>1 (integral_Ioi_one_cpow_neg). Statut : OUVERT sauf le maillon (COMPILÉ).
- `R/RiemannHypothesisProof/PrimeGrammarStrictPositivity.lean` : RIGIDITÉ POSITIVE de la grammaire première : tout écart premier est strictement positif
  (PrimeGrammarGapIsStrictlyPositive, PrimeGrammarExcludesNullGap), idem à toute place d'un bloc M (PrimeGrammarBlockGapIsStrictlyPositive), deux positions premières distinctes ont
  séparation >0 (DistinctPrimeHistoryPositionsHavePositiveSeparation), et l'histoire première est immuable (PrimeHistory n = p n) (PrimeGrammarIsImmutableAndExcludesNullity). COMPILÉ.
  Pertinent (c) : écarts premiers discrets strictement positifs ; la séparation de positions est un auxiliaire d'ordre, non un écart grammatical.
- Ports Mathlib/PNT+ (commit 6739793…) : `P4Port/MeasureTheory/Integral/IntegrableOn.lean` (IntegrableOn.mono' : domination presque partout),
  `P4Port/Analysis/Meromorphic/DivisorHolomorphic.lean` (Differentiable.divisor_nonneg : diviseur d'une fonction entière ≥ 0), `P4Port/Analysis/Complex/AbsMax.lean`
  (norm_le_of_mem_ball_of_forall_sphere_norm_le : majoration sur le disque par celle du cercle). COMPILÉ, outils analytiques, sans lien direct avec la demande.
- `R/audit/RiemannHypothesisProofAxioms.lean` : liste de `#print axioms` du paquet `RiemannHypothesisProof`, classée en couches, qui sert de CARTE des théorèmes clés de l'ancienne
  génération : couche analytique (riemannZeta_conj ; FunctionalMirrorForZeroIsZeroNonTrivial ; FunctionalMirrorPreservesMultiplicity ; NonCentralFunctionalQuartetHasFourDistinctZeros) ;
  changement de régime (ZeroTrivialMultiplicityIsOne ; ZeroTrivialHasNoContactGeometry ; FunctionalQuartetDoesNotModifyZeroTrivialFamily) ; grammaire zéro et collision OFF
  (NonCentralFunctionalMirrorCreatesActualGZGap ; …CreatesActualZeroGrammarNullPassage) ; inversions tangentielles : les contacts récupèrent γ, β et l'identité du zéro
  (ContactsRecoverGamma/Beta/ZeroIdentity ; SameRealContactPairGivesSameZero ; NonCentralFunctionalMirrorCannotShareSameContacts) ; tour harmonique canonique sans sélecteur public
  (HarmonicTower.recoversZeroIdentity/Gamma/Beta) ; rigidité première/von Mangoldt (GapForPrime_pos ; PrimeGrammarExcludesNullGap ;
  ZerosReconstructPrimePositions/GapForPrime/WholePrimeGrammar) ; « même événement » (NonCentralMirrorHasActualNullZeroPassageAndPositivePrimePlace ; …SameEventContactsRecoverMember ;
  …SameEventVonMangoldtGapLock ; …SameEventPrimeGrammarIsCanonical) ; AUDIT DE FORCE terminal : `False_of_SamePassageNullityFidelity`,
  `RiemannHypothesis_of_SamePassageGrammaticalRelationIsPreserved`, et surtout `SamePassageGrammaticalRelationIsPreserved_iff_RiemannHypothesis` (la relation grammaticale de même
  passage préservée ⟺ RH : ÉQUIVALENT-À-RH, donc face de la clé) ; terminal CONDITIONNEL actuel (…_of_samePassageComposition : NonCentralFunctionalMirrorContradiction,
  ZeroNonTrivialIsCentral_proved, RiemannHypothesis_proved) avec le commentaire « Codex doit construire le producteur puis exposer le terminal sans argument » = TROU explicite : le
  producteur de la composition de même passage n'existe pas.
- `R/RhGapCriterion/Audit/PrintAxiomsCore.lean` : audit axiomes de la « colonne sémantique active R1–R14 / C6–C9 » (SemanticTransportClosure20260821, FullyAlignedSameEventContext) ;
  carte des noms : défauts de ligne de départ/fin, soudure du porteur Perron direct/réfléchi, rayon |Re−1/2| de la moitié droite identifiée, `samePairForcesGlobalRightHalfDefect_pos`
  (même paire de contacts ⇒ défaut global de moitié droite >0), égalités de multiplicités alignées (gauche = droite, total = ligne + 2 droite, droite = nprime/2),
  `sameObjectDiscreteArgumentLift_gap_ge_two` (le saut de relèvement d'argument discret ≥ 2), identités de rectangle d'argument sur la moitié droite,
  `rightHalf_weighted_defect_lt_half_mul_nprime` et `strictRightHalfBarycentricBound`, `firstReturnTotalCurl_eq_*` (courbure du premier retour = différence d'extrémités = forme close de
  Perron complexe = factorisation par rapport d'extrémités), `grammarVoiceRow_difference_eq_weight_mul_*`, `reflectedResidueDifference_eq_coeff_mul_cpow`. Attendu : seulement [propext,
  Classical.choice, Quot.sound]. Statut : COMPILÉ-AUDIT (à vérifier au build).
- `R/RhGapCriterion/Audit/AVSourceReplay.lean` : rejeu indépendant (sans importer AV) de la première formule porteuse de AV : le terme résiduel de zéro non trivial en x vaut un
  coefficient de rangée (auditedReflectedRowCoeff ρ) fois x^ρ (replay_nontrivialZeroResidueTerm_eq_coeff_mul_cpow), et la différence résiduelle réfléchie (ρ vs conj-reflet) s'écrit
  coeff(ρ)·x^ρ − coeff(refl ρ)·x^{refl ρ} (replay_reflectedResidueDifference_complex_closedForm). Seul ce premier étage est certifié ; la chaîne norme-carrée/monotonie éventuelle N'EST
  PAS marquée rejouée (DAG d'audit lisible machine). COMPILÉ partiel.
- `R/RhGapCriterion/ZetaP5Closure.lean` : théorème P5_complete (4 volets, tout COMPILÉ si le build passe) : (1) la somme de von Mangoldt pondérée par les zéros retrouve le compte
  pondéré des premiers (π pondéré avec coupure ⌊log x / log 2⌋) ; (2) pour tout zéro non trivial l'amplitude de mode explicite est non nulle ; (3) le canal projeté de la formule
  explicite = mode du zéro avec cette amplitude ; (4) le reste de la formule explicite (Tour 22) est sous-exponentiel en U. Pertinent (c) : lien zéros → premiers, un zéro hors-ligne a
  un mode non nul.
- `R/RhGapCriterion/OfflineZeroOrbitDecompositionAudit.lean` : audit axiomes M.37 items 2–5, M.39 A/B, M.40 II/IV, Round 25-G2 (M.44) : décomposition orbite/reste (scission de tsum,
  propagation Π_𝒵, réduction de Möbius), canal de zéro, `hdecomp` prouvé, propagation Abel/Möbius, loi de croissance exacte de l'énergie quadratique de l'orbite, canal de zéro = partie
  zéros non triviaux remise à l'échelle de la somme de von Mangoldt lissée, décomposition exacte d'énergie quadratique (cas Im ρ ≠ 0). Conditionnel :
  offline_zero_channel_incompatible_conditional (avec hWT, hnoncancel).
- `R/RhGapCriterion/Round25G2CCorrectedTEmbeddingAudit.lean` : contrats anti-vacuité : correctedTAtPrime m = Tmode m + (g 0 − log p 0) + p 0 − log p m ; = orbitTContribution +
  restTContribution ; correction de bord de Tchebychev dépend de m (non constante) et |correction(10)| ≤ |3−log 2| + log p 10. Lien écarts premiers g n ↔ log p n ↔ modes de zéro
  (pertinent (c)). COMPILÉ (exemples).
- `R/RhGapCriterion/Round26CIGrammarQAdapter.lean` : adaptateur grammaire première → canal Q, sans hypothèse analytique : le poids grammatical vaut −1,0,+1 et son carré = indicateur 0/1
  de « place de changement de famille » (famille gnat%6 : 0 → 0 ; 2 ou 4 → 1) (grammarWeight_sq_eq_changeIndicator) ; signe adjacent = 1 − 2·poids² (+1 maintenance, −1 changement ;
  …_of_family_zero/two/four). Donc le canal Q = complément de variation quadratique des places de changement ; aucune densité asymptotique supposée. COMPILÉ. Pertinent (c) :
  discrétisation de la grammaire des écarts mod 6.
- `R/RhGapCriterion/OfflineZeroIncompatibilityContract.lean` : contrats M.12 / M.37 : 25-A (conj d'un zéro est zéro non trivial, même multiplicité ≥1), 25-B (e^{-U/2}·terme résiduel en
  e^U = mode du zéro d'amplitude offlineZeroAmplitude), 25-C amplitude (ρ hors-ligne Re>1/2 ⇒ amplitude ≠ 0), 25-F (croissance exponentielle du mode de taux Re ρ − 1/2) : COMPILÉ
  ρ-dépendants ; 25-C/D/E en général OUVERTS (M.37 a rétrogradé les anciens offline_zero_propagates_to_* en corollaires globaux ρ-indépendants : zerosPrimePosition n = p n,
  zerosPrimeGap n = gnat n, somme sur familles {0,2,4} des (g n − log p n) = Tmode b − Tmode a) ; 25-G CONDITIONNEL (False à partir d'un zéro hors-ligne si WT sous-exponentiel et
  `WindowRemainderNonCancellation R ρ.re`) : PRÉMISSE OUVERTE (LEMMA-ROUND25-SINGLE-ZERO-NONCANCELLATION). `offline_zero_incompatible_with_exact_prime_gap_metapattern` (False
  inconditionnel) est DÉLIBÉRÉMENT ABSENT : non prouvé.
- `R/RiemannHypothesisProof/PrimeEnvironment.lean` : environnement premier du même événement (autorité docs/RH_STRATEGIE_SEMANTIQUE.md §15–17) ; ne calcule JAMAIS un premier depuis
  floor L, moyenne, médiane, plus proche premier ou rang de zéro. Cellule = entre deux vrais points de contact ; centre = vrai premier central de l'événement canonique identifié (pas
  (L+R)/2). RIGIDITÉS : le même premier central détermine le même événement premier (SameCentralPrimeDeterminesSamePrimeEvent), donc le même environnement (…SamePrimeEnvironment) ;
  EncZ=M sur l'événement (CentralPrimeDeterminesSameEncZAndMEvent) ; gaps entrant et sortant strictement positifs. COMPILÉ. NB : le premier central est IDENTIFIÉ, pas calculé depuis la
  hauteur : c'est la face « identification », pas la lecture hauteur→premier.
- `R/RhGapCriterion/PrimeDeterminesZetaAndZeros.lean` : Round 23 : toute continuation méromorphe de F dite « déterminée par les premiers » (IsPrimeDeterminedZetaContinuation, produit
  d'Euler) coïncide avec ζ hors de 1 (primes_determine_zeta_meromorphic_continuation) et a le même multiensemble de zéros non triviaux (primes_determine_nontrivial_zero_multiset).
  COMPILÉ. Rigidité « premiers (au sens Euler complet) ⇒ ζ ⇒ zéros » : c'est la totalité des premiers, pas des écarts discrets locaux.
- `R/RhGapCriterion/ZetaRightVerticalTailsP4_5Contract.lean` : contrats P4.5 : pour x>1, σR>1 l'intégrande de Perron est intégrable sur la droite verticale, l'intégrale verticale =
  queue basse + segment [−T,T] + queue haute, et les deux queues → 0 quand T→∞. COMPILÉ (exemples). Outil analytique.
- Ports PNT+ : `P4Port/Analysis/SpecialFunctions/Exp.lean` (x ≤ exp x ; majorants exponentiels), `P4Port/Analysis/Calculus/Deriv/Polynomial.lean` (dérivée logarithmique de exp(P) = P' ;
  dérivée constante si deg ≤1), `P4Port/Analysis/Complex/LocallyUniformLimit.lean` (convergence uniforme préservée par multiplication par fonction bornée),
  `PerronPort/EulerMaclaurin.lean` (formule d'Euler-Maclaurin d'ordre 1 : B1 x = x−⌊x⌋−1/2, |B1|≤1/2, somme = intégrale + terme de bord + ∫ f' B1 ; sum_eq_integral_add_integral_deriv).
  COMPILÉ, outils.

## B. Fichiers de longueur moyenne (arithmétique des premiers, V2, rebuild)
- `R/RhGapCriterion/Round25G2CNormalizedWindowEnergyAudit.lean` : contrats M.49 (anti-vacuité) : l'horizon canonique T(U) domine : e^U/2 ≤ p(T(U)+1) (pour r≥1) ; poids de fenêtre de
  Gram nul à r=1 (fenêtres confondues) et >0 à r=4 sur fenêtre chevauchant une hauteur première ; énergie de fenêtre brute = somme de poids de Gram × R(j+1)² ; énergie normalisée ≥ 0 ;
  dictionnaire d'exposants : si |R(j+1)| ≤ 3e^{βU} sur les indices actifs alors énergie normalisée ≤ 9·e^{(2β−1)U} (exposant 2β−1) ; énergie de la correction de bord de Tchebychev
  bornée ; partition grammaticale (paires de Transform6) reconstruit exactement la même énergie. COMPILÉ (exemples). Pertinent (c) : fenêtre discrète indexée par les premiers, exposant
  2β−1 lié à β.
- `R/RhGapCriterion/ScaleDifference.lean` : Round 14, réduction par différence d'échelle : D₄(x) = 3x/4 − (θ(x)−θ(x/4)) = Q(x) − Q(x/4) ; identités : x−θ(x) = défaut local + erreur à
  l'échelle précédente (scale_four_discrepancy_reconstructs) ; contraction (d+s/2)² ≤ 2d²+s²/2 ; récurrence énergétique contractante E(n+1) ≤ 2A(n+1)+E(n)/2, A ≤ C·G ⇒ E ≤ (B+4C)G
  (contractive_energy_recurrence) ; |z|<1 ⇒ 1−z ≠ 0 (z = 4^{−ρ} pour Re ρ>0). COMPILÉ. OUVERT : la borne arithmétique asymptotique sur l'énergie de D₄ (obligation ouverte, dite telle
  dans la doc).
- `R/RhGapCriterion/Round26B4GlobalPrimeLawLowDegree.lean` : développement explicite à bas degré du score de Laguerre fini côté premiers (indice 4) : score(4) = trend(4) − (somme
  pondérée par von Mangoldt d'un polynôme cubique en la position + polynôme quartique de bord en log N − 1) (finitePrimeLaguerreScore_four_eq) ; incrément 5−4 explicite ; positivité du
  score(4) ⟺ une inégalité explicite cubique/quartique (…four_nonneg_iff). COMPILÉ (algèbre exacte). L'inégalité elle-même est la cible (OUVERT).
- `R/RhGapCriterion/Round26B4GlobalPrimeLawRecursiveLaguerre.lean` : noyau de Laguerre récursif (L_{n+1}=L_n − x/(n+1)·P_{n+1}, P_{n+2}=P_{n+1}+L_{n+1}), identités exactes, récurrence
  du score fini et monotonie du score sous une inégalité de domination (recursiveLaguerreScore_mono_of_domination) : sans hypothèse analytique. COMPILÉ ; la domination est la CONTRAINTE
  à vérifier (OUVERT). Lien (e) : monotonie en n d'un score construit sur écarts/poids premiers (croissance stricte potentielle) mais la domination n'est pas démontrée ici.
- `R/RiemannHypothesisProof/ChebyshevVonMangoldt.lean` : RIGIDITÉ DE M : von Mangoldt non nul ⟺ puissance première (VonMangoldtRelationDeterminesPrimePresence) ; poids = log p sur le
  n-ième premier ; variation locale de Tchebychev ψ(x+1)−ψ(x) = Λ(x+1) ; le canal zéro reconstruit exactement compte premier, positions premières, chaque écart grammatical
  (zerosPrimeGap n = GapForPrime n) et toute la grammaire (gaps, transitions, pattern, famille ; VonMangoldtReconstructsWholePrimeGrammar) ; RIGIDITÉ : une suite de premiers portant les
  mêmes poids de von Mangoldt que l'histoire première EST l'histoire première (VonMangoldtRelationRigidifiesPrimeHistory). Ne sélectionne ni zéro, ni contact, ni centre, ni étage.
  COMPILÉ. Pertinent (c) : identifiabilité de la suite des premiers/écarts depuis les poids, mais sens zéros → premiers.
- `R/RhGapCriterion/ZetaPerronAdmissibleHeightsContract.lean` : hauteurs admissibles de Perron : T est interdit sous U ssi |Im ρ| = T pour un zéro ρ de hauteur <U ; pour tout H il
  existe T ∈ (max H 0, max H 0 +1) évitant toute hauteur de zéro ; pôles de l'intégrande de Perron ⊂ {1,0,−1, zéros triviaux, non triviaux} ; rectangle admissible si T libre de zéros ;
  existence d'un T admissible arbitrairement haut. COMPILÉ (exemples). Outil : choix de hauteurs libres (continuum de bornes, non discret).
- `R/RhGapCriterion/ScientificRebuild20260828/Audit.lean` : audit adversarial du « Scientific rebuild » : (i) compatibilité P0 historique conservée (p0_definition_exact : P0 = pour tout
  T et tout contexte même événement, la norme du porteur zéro vrai à la fin = à la début) ; (ii) QUARANTAINE de force terminale : P0, returnEq, field33, zeroMemberState,
  CapturePreservesIntruderDefect, FINAL_SEMANTIC_LOCK, criticité ou RH ne peuvent pas être glissés comme prémisses intermédiaires. RÉFUTATION D'INTERPRÉTATION :
  FinalSemanticLockStrengthAudit prouve que FINAL_SEMANTIC_LOCK est ÉQUIVALENT à RH lui-même ; la colonne active est relationnelle (RealObjectsSpine). Statut : ÉQUIVALENT-À-RH (le lock)
  ; ne doit pas être entrée.
- `R/RiemannHypothesisProof/RHV2CanonicalPrimeCell.lean` : cellule canonique (S27–S42) : intervalle ouvert (left,right) entre deux points de contact du zéro (≥2), endpoints reconnus
  (left<right) ; lectures de compte premier aux bords par von Mangoldt (leftPrimeCountFromZeros = π(left), idem right, local = arithmétique) ; compte local = 3 ⟺ π(right)=π(left)+3 ;
  rang de départ = ⌊π(left)⌋. Le milieu métrique est PRIVÉ (S32 interdit tout sélecteur de milieu comme axe public). TROU explicite : « S29 n'est volontairement pas énoncé : aucune
  dérivation du compte local exact 3 pour cette cellule issue du contact ». Pertinent (c)/(a) : lecture de la hauteur du zéro → cellule → comptage premier ; trou = compte exactement
  trois.
- `R/RiemannHypothesisProof/RHV2ForwardPrimeWindow.lean` : fenêtre avant de trois premiers (E45/E47) : pivot p n, successeur p(n+1), second successeur p(n+2), écarts gnat n, gnat(n+1) ;
  trois premiers ordonnés ; écarts positifs ; fenêtre = PrimeBlock canonique ; l'unique premier central est le premier successeur (blockCentralPrime_unique) ; verrous von Mangoldt sur
  positions et paire d'écarts ; chevauchement : la fenêtre suivante commence au successeur courant (successor_window_overlap) et premier écart de la suivante = second écart de la
  courante (successor_gap_overlap). EXPÉRIMENTAL : E47 observe sur les 15 premiers zéros que le pivot du zéro suivant est exactement le successeur courant ; cette relation empirique
  motive la loi de successeur à deux zéros, NON admise ici. Pertinent (b)/(e) : chaînage discret des fenêtres d'écarts, mais loi du successeur non démontrée.
- `R/RhGapCriterion/ZetaZeroHeightP4_2Contract.lean` : contrats P4.2 : zéro non trivial ⇒ Re ∈ (0,1) ; équivalence avec Kadiri.NontrivialZeros ; zéros de hauteur <T finis, monotones en
  T, stables par conjugaison ; sur un rectangle admissible, ensemble/somme des résidus de l'intégrande de Perron = somme sur les zéros de hauteur <T de −mult·f(x,ρ) ; sommabilité des
  |Im(s−ρ)|^{−2} pondérés par multiplicité. COMPILÉ (exemples).
- `R/RhGapCriterion/ScientificRebuild20260829/PreOffTransformedZeroGap.lean` : « écart transformé » pré-OFF : un écart brut d'ordonnée n'est qu'UNE coordonnée ; la relation sans perte
  sur l'arête première p n → p(n+1) est le couple des différences de caractères d'échelle aux deux bouts : TGAP_n(ρ,σ) = (χσ(log p_n) − χρ(log p_n), χσ(log p_{n+1}) − χρ(log p_{n+1})).
  RIGIDITÉ : nul ⟺ ρ = σ (transformedZeroGapOnPrimeEdge_eq_zero_iff), puisque deux échelles premières distinctes ; donc deux zéros distincts ont un écart transformé non nul sur toute
  arête première (…ne_zero_of_distinct_trueZeros) ; version reconstruite par von Mangoldt identique (…VonMangoldtEdge_eq_canonical). Aucun miroir fonctionnel, RH, ordre de zéros ni
  somme. COMPILÉ. Pertinent (c) : deux échelles premières consécutives (discrètes) identifient complètement un zéro complexe ; mais c'est une différence de DEUX zéros donnés, pas une
  identification d'un signal depuis des écarts premiers seuls.
- `R/RhGapCriterion/Round26AQTerminalRigidityClosure.lean` : Tour 10AQ/10AR, interface terminale « honnête ». Une ancienne version contenait un `sorry` dans
  full_coupled_rigidity_excludes_offline et prétendait une « unique arête terminale » : RETIRÉ. Le bundle relationnel (même vrai zéro, paire réfléchie, même hauteur, ordre distinct, gap
  interne nul, colonne première défaillante, lois grammaticales, séparation LEFT/RIGHT, transport jusqu'aux évaluations premières, premiers→source exacte des zéros, M^Z=M) est une
  CONSÉQUENCE de l'hypothèse hors-ligne (`relational_bundle_no_strength_gain`) : il ne peut pas servir de prémisse indépendante. Seul terminal légitime : une EXCLUSION INDÉPENDANTE
  (FullCoupledRigidityOfflineExclusion), équivalente à « aucun zéro positif hors ligne » (full_coupled_rigidity_exclusion_iff_offline_exclusion : ÉQUIVALENT-À-RH). Conditionnels
  COMPILÉS : exclusion ⇒ tous les représentants positifs sur la ligne critique, gaps de constellation de hauteur >0, hauteurs distinctes (cardinalité préservée), et RH globale
  (riemann_hypothesis_of_full_coupled_rigidity_exclusion). full_coupled_rigidity_offline_snapshot : sous hoff local, le bundle relationnel est inconditionnel. Aucun sorry/axiome
  revendiqué dans la doc. OUVERT : l'exclusion.
- `R/RhGapCriterion/SemanticTransportClosure20260821/TrueZeroClosure.lean` : couche « vrai zéro » : relie l'algèbre de retour transformé directement à `RiemannHypothesis` de Mathlib
  sans importer l'ancien terminal. Défaut radial = Re ρ − 1/2 ; transport radial à un rapport d'échelle R>1 ; RIGIDITÉ : la naturalité sous renversement du transport radial à UNE
  échelle R>1 force Re ρ = 1/2 (critical_of_zeroRadialTransport_natural, COMPILÉ). Interface producteur `TrueZeroPartneredNaturality` (pour tout vrai zéro non trivial, une échelle
  réelle où le transport est naturel sous renversement grammatical) ; ⇒ RH (riemannHypothesis_of_partneredNaturality) ; et réciproquement (partneredNaturality_of_riemannHypothesis) donc
  `partneredNaturality_iff_riemannHypothesis` : ÉQUIVALENT-À-RH (comptabilité de force : n'interdit pas une preuve indépendante mais interdit de l'admettre comme prémisse). OUVERT :
  producteur de naturalité.
- `R/RhGapCriterion/SemanticTransportClosure20260821/FullyAlignedQuartetVonMangoldtWeld.lean` : la formule explicite de von Mangoldt lissée, avec série des zéros absolument sommable :
  scission EXACTE du canal des zéros non triviaux en quartet vrai complet du même zéro hors-ligne + complément (nontrivialZeroChannel_eq_quartet_add_rest) ; smoothedVonMangoldtSum =
  termes fixes (x/2, −ζ'/ζ(0), ζ'/ζ(−1)/x) + fond des zéros triviaux + quartet + complément (…_eq_fixed_add_trivial_add_quartet_add_rest) ; version avec quartet de X.zero
  (sameZero_smoothedVonMangoldt_quartet_decomposition). Ne dit rien sur la non-compensation du reste, ne prouve pas RH. COMPILÉ. Trou : non-annulation du reste.
- `R/RiemannHypothesisProof/ContactPrimeBlockOverlap.lean` : contacts → événement premier → bloc de trois premiers → chevauchement. Les deux points de contact ne sont pas confondus avec
  des premiers ; ils identifient le membre transporté ; l'histoire première impose un bloc à deux transitions (trois premiers successifs, deux écarts >0 ;
  CanonicalTwoTransitionEventCarriesThreePrimesAndTwoGaps) ; le pivot = premier du milieu = unique premier strictement entre les bords (CanonicalEventPivotIsMiddlePrime /
  …IsUniquePrimeBetweenBlockEdges) ; von Mangoldt certifie les trois positions et deux écarts (VonMangoldtCertifiesThreePrimeTwoGapBlock) ; deux blocs consécutifs se recouvrent
  exactement sur deux premiers (ConsecutivePrimeBlocksOverlapOnTwoPrimes, ThreeConsecutive…TwoSuccessiveOverlaps) ; pivot suivant = premier qui suit
  (VonMangoldtCertifiesSuccessorPivot). Sans rang de zéro, nearest-prime, midpoint, RH. COMPILÉ. Pertinent (b)/(c)/(e) : fenêtre discrète de deux écarts premiers et décalage +1 ; mais
  l'IDENTIFICATION du bloc à partir de la hauteur du zéro est supposée acquise (événement canonique « déjà identifié »).
- `R/RhGapCriterion/Round26B4GlobalPrimeLawPointwiseStaircase.lean` (Tour 10R) : clôture « escalier ponctuel-éventuel » SANS uniformiser la coupure : ∀n, ∀ᶠ N, P n N (jamais ∀ᶠ N, ∀ n).
  Si la base F(4,N) ≥ 0 éventuellement et F(n,N) ≤ F(n+1,N) éventuellement pour chaque n ≥ 4, alors F(n,N) ≥ 0 éventuellement pour chaque n ≥ 4, et la limite a_n ≥ 0
  (eventually_nonneg_of_pointwise_eventual_staircase, limit_nonneg_from_pointwise_eventual_staircase) ; ordre strict des limites ⇒ ordre éventuel ; instanciation sur le score premier
  canonique (canonicalPrimeLaguerreLimit_nonneg_of_eventual_staircase) sous hypothèses PrimeLaguerreBaseFourEventually et PrimeLaguerreStepEventually, qui sont des PRÉMISSES OUVERTES
  (les versions universelles PrimeLaguerreBaseFour et PrimeLaguerreDomination les impliquent). COMPILÉ conditionnel.
- `R/RhGapCriterion/Round26B4GlobalPrimeLawLaguerreReduction.lean` : chaîne de réduction de Laguerre finie, conditionnelle seulement à des identités de noyau explicites + une inégalité
  de domination, sans hypothèse RH : incrément exact du score fini ; monotonie en n sous domination ; limite d'une suite positive ≥ 0 (éventuellement aussi) ; base à l'indice 4 +
  monotonie ⇒ positivité à tous les indices ≥ 4 ; ajout des 4 premières valeurs vérifiées pour tous les indices. COMPILÉ conditionnel.
- `R/RhGapCriterion/Round26B4GlobalPrimeLawVonMangoldt.lean` : score de Laguerre premier concret : poids Λ(m)/m, position log m, m ≤ N (support sur puissances premières exact) ; poids ≥
  0 ; incrément exact ; monotonie en n sous l'inégalité de domination unique ; fermeture abstraite pour n ≥ 4 depuis la base n=4 et la domination (valable à partir de la coupure N=2, «
  domaine survivant à l'audit fini exhaustif »). EXPÉRIMENTAL : audit fini exhaustif. OUVERT : domination et base 4 pour tout N.
- `R/RhGapCriterion/ScientificRebuild20260829/MirrorGapFourRouteAudit.lean` : audit de représentation « quatre routes » (modèle même objet corrigé). Route A : trois objets séparés
  (relation de zéro produite par le miroir brut ; écart premier reconstruit depuis les zéros ; écart premier canonique) : l'écart d'ordonnée interne ordonné vaut 0 (some 0) ET l'écart
  premier est gnat > 0 (routeA_independent_gap_boundary) ; la fidélité de NULLITÉ sur la même entrée donne la contradiction terminale (routeA_nullityFidelity_contradiction) :
  conditionnel ; routeA_universal_fiberedMZEqM_iff_RH : ÉQUIVALENT-À-RH. Route B : cocycles premiers identiques coexistent avec des contacts distincts membre/miroir. Route C : aucun
  placement déterminé par la hauteur seule n'admet d'inverse à gauche sur la constellation bornée (routeC_no_heightDetermined_leftInverse) : NO-GO (sur un événement OFF supposé). Route
  D : le retour local de membre est RÉFUTÉ sur l'événement OFF (routeD_localMemberReturn_refuted) ; routeD_universal_memberReturn_iff_RH (FINAL_SEMANTIC_LOCK ⟺ RH) et
  routeD_endpointAssemblyProducer_iff_RH (FirstReturnEndpointAssemblyProducer ⟺ RH) : ÉQUIVALENTS-À-RH. Donc aucun de ces producteurs ne peut servir d'entrée. Note : les énoncés sont
  tous sous hypothèse d'un événement OFF (preuve par l'absurde).
- `R/RhGapCriterion/Round26BBLocalPassageRigidityAudit.lean` : Tour 10BB, audit des candidats locaux de rigidité de passage ; ne crée PAS la loi P. NO-GO : toute propriété lisant
  uniquement les labels de colonne (écart premier, transition, pattern, poids) est « row-blind » (any_column_label_predicate_is_row_blind) ; hors ligne les labels sont identiques mais
  les entrées de ligne diffèrent (offline_same_column_labels_do_not_determine_entry) ; famille 0 ⇒ poids 0 ⇒ grammarVoiceStep aveugle aux lignes (…family_zero…row_blind) ; mais le
  défaut hors-ligne survit sur une vraie colonne de changement 2/4 (offline_defect_survives_on_genuine_change_family) ; exiger la compatibilité réfléchie sur toutes les colonnes de
  changement est déjà ⟺ RH (reflected_change_family_compatibility_is_target_strength : ÉQUIVALENT-À-RH, garde anti-circularité). Portée : R6 se scinde en R6a (la PLACE a la transition
  canonique : acquis) et R6b (le PASSAGE de deux lignes réalise la relation imposée : OUVERT). Le prochain candidat doit être une relation sensible aux lignes, dérivée de l'histoire
  première. Pertinent (c) : les labels discrets d'écarts (famille mod 6) ne suffisent pas pour identifier un zéro/ligne.
- `R/RhGapCriterion/ScientificRebuild20260828/HeightPrimeBetaDeterminacy.lean` : composition directe hauteur/contact/β (relations exactes déjà présentes ; pas de loi ad hoc, pas de
  primeIndexOfHeight). RIGIDITÉS COMPILÉES : la hauteur Im ρ fixe la largeur logarithmique de la cellule de contact vraie : Δ = m·π/Im ρ (trueZero_contactWidth_from_height) ; hauteur +
  contact gauche réel fixent β exactement : Re ρ = Im ρ / tan(Im ρ · log(contact gauche)) (trueZero_beta_from_height_and_leftContact) ; couplage conjoint ; deux membres de même hauteur
  et même contact gauche ont même β ; si le contact de l'événement arithmétique est littéralement le même pour un membre et son miroir fonctionnel de même hauteur, alors β' = β
  (récupération tangente) et β' = 1−β (symétrie fonctionnelle) donc β = 1/2 (beta_eq_half_of_reflection_sameEvent_leftContact). Pertinent (a)/(b)/(d) : la hauteur seule donne la LARGEUR
  de la cellule (lecture de l'écart donne la hauteur : m·π/Im ρ ↔ Im ρ), le contact gauche + hauteur donnent β ; la condition « même contact » est une hypothèse d'événement identifié
  (OFF sert via β, pas via T).
- `R/RhGapCriterion/Round26DGTowerPairingInvariance.lean` : Tour 10CV / 26-DG, NO-GO « point de rencontre » : la tour harmonique multiplie la variable-log par m et divise l'exposant du
  zéro par m ; les deux actions s'annulent exactement dans l'appariement : (ρ/m)(m·log p) = ρ·log p (towerPairing_invariant), donc le mode/porteur du m-ième étage évalué au m-ième point
  de rencontre = celui de base évalué en u (DilationCovariant.at_scaled_argument ; towerMode_at_scaled_argument ; primeCarrier_at_scaled_argument ; towerPoint_pairing_invariant).
  COMPILÉ mais identité algébrique valable pour tout ρ : la tour est informationnellement inerte à ses points de rencontre. RÉSULTAT EXPÉRIMENTAL RÉFUTÉ : l'hypothèse que la tour induit
  une contrainte multiplicative sur les hauteurs de zéros (γ_k/m proche de γ_j, m=2..8, 100 premiers zéros) : meilleure erreur relative 3,15e-5 contre médiane 5,28e-5 de 400 contrôles
  de Poisson, 136 font STRICTEMENT mieux ; p empirique 0,34 : les hauteurs sont indiscernables d'un aléa : RÉFUTÉ. Côté premiers : étages actifs = ⌊log x/log 2⌋ (vérifié de 10^2 à
  10^7). LOCK-H reste aussi ouvert qu'avant. Pertinent (a)/(b) : aucune contrainte multiplicative entre hauteurs : la tour ne transporte aucune information entre côté premiers et côté
  zéros ⇒ pas de lien hauteur↔écart par dilatation.
- `R/RhGapCriterion/SemanticTransportClosure20260821/FinalConditionalFirstReturnClosureTDD.lean` : TDD (exemples) du remplacement final « partenariat même objet » : l'ancien terminal
  FirstReturnMemberSensitiveFidelity est retiré de la TDD active ; l'objet final est le partenariat X.partnership déjà stocké dans tout `FullyAlignedSameEventContext` : même zéro, même
  bloc ; la même capture est simultanément M (côté premiers canonique) et M^Z (reconstruit par zéros/von Mangoldt) ; le vrai membre et son miroir sont dans la capture ; porteurs direct
  et réfléchi canoniques ; deux lectures d'une même fibre de hauteur (PrimeHeightCrossPairFiber à (Im, Re) et (Im, 1−Re)) ; le bloc réel choisi est un retour grammatical exact (produit
  des (1−2·cross n) = 1) ; la conséquence hors-ligne ‖porteur(fin)‖ ≠ ‖porteur(début)‖ reste sur le même membre ; tout zéro hors-ligne produit un tel objet complètement aligné (T9) ;
  extrémités littérales. COMPILÉ (exemples). Tout est sous hypothèse hors-ligne (contexte).
- `R/RhGapCriterion/ScientificRebuild20260828/VonMangoldtRigidGrammar.lean` : la grammaire première N'EST PAS libre : objet déterministe de l'histoire arithmétique ; le canal complet
  des zéros la reconstruit exactement. RIGIDITÉS COMPILÉES (verrous) : compte pondéré, compte réel π, compte entier, position p n, écart gnat n (vonMangoldt_*_lock) ; égalité de
  structure de la grammaire reconstruite = canonique (positions, écarts, transitions Transform6, pattern, famille, entrée/sortie, ordres) ; incrément exact de ψ sur une cellule réelle
  (vonMangoldt_cell_lock) ; prime_grammar_is_not_free. Aucune distinction ON/OFF. Pertinent (c) : écarts premiers = reconstruction exacte depuis les zéros (sens zéros → écarts).
- `R/RhGapCriterion/Round27RConsecutiveContactIntervalOverlap.lean` : Round 27-R : cellules de contact consécutives se chevauchent par le pivot von Mangoldt. Hypothèse
  VonMangoldtPivotContinuesInto (premier position reconstruite de la cellule suivante = pivot reconstruit de la courante) ⇒ rang de départ suivant = +1 (startRank_eq_succ_…), premier
  suivant = pivot courant, pivot suivant = troisième premier courant, arête entrante = arête sortante précédente, occurrence de transition partagée, trois cellules ⇒ deux chevauchements
  successifs, rang +2. COMPILÉ, conditionnel à la continuité du pivot. AVEU DE FORCE : les verrous de position von Mangoldt valent aussi à des positions non adjacentes
  (vonMangoldt_position_locks_alone_do_not_select_successor) : le verrouillage ponctuel NE choisit PAS quelles deux cellules de zéros sont consécutives. Aucune fonction hauteur→premier,
  midpoint, recherche de branche/étage. Pertinent (b)/(e) : TROU majeur : quelle cellule suit n'est pas dérivé des écarts premiers.
- `R/RhGapCriterion/SemanticTransportClosure20260821/FullyAlignedFirstReturnCurlPerronClosedForm.lean` : C9, forme close exacte de Perron : différence réfléchie des résidus =
  coeff(ρ)·x^ρ − coeff(refl ρ)·x^{refl ρ} (reflectedResidueDifference_eq_coeff_mul_cpow) ; pour échelles réelles 0<a<b, l'arête de Perron se factorise par le rapport b/a : terme(b) −
  terme(a) = terme(a)·((b/a)^ρ − 1) (nontrivialZeroResidueTerm_edge_factorization ; idem miroir ; différence réfléchie) ; substitution complexe à quatre sommets de la courbure du
  premier retour (C9-C) et factorisation par rapports d'extrémités premières (C9-D) ; sans norme, phase, orientation ni égalité de retour ; les deux rapports restent indépendants.
  COMPILÉ. Pertinent (b)/(d) : la dépendance en écarts premiers passe par le rapport d'échelles p(n+1)/p(n) (écart relatif discret), à la puissance ρ.
- `R/RhGapCriterion/SemanticTransportClosure20260821/FullyAlignedMetricInertiaReadout.lean` : lecture « inertie métrique » : pour un bloc premier sélectionné de rapport R>1 et défaut
  radial d, le transport T_d = [[0,R^{-d}],[R^d,0]] ; défaut métrique M_d = TᴴT − I = diag(R^{2d}−1, R^{−2d}−1) (blockRadialMetricDefect_eq) ; un défaut d≠0 force deux directions
  diagonales de signes opposés (blockRadialMetricDefect_oppositeSigns) ; sur un contexte même événement, d = Re ρ − 1/2 ≠ 0 (radialDefect_ne_zero) donc blockMetricDefect_oppositeSigns.
  COMPILÉ, inconditionnel, non terminal ; sans Weil, naturalité, criticité ni RH. Pertinent (d) : le OFF (β≠1/2) est lu par le rapport premier R du bloc et non par T.
- `R/RiemannHypothesisProof/RHV2ThreeZeroOverlap.lean` : route trois zéros / deux chevauchements (trois zéros consécutifs = plus petite unité locale) : PrimeSuccessorChain (indices
  pivots successifs) obtenue de deux ponts de successeur de paire + unicité du pivot sans pivot (`PivotFreePivotUnique`) ; consequences : deux chevauchements successifs de fenêtres
  premières, écarts partagés, égalités numériques E47, trois pivots verrouillés par von Mangoldt ; théorème global threeZeroPrimeChain_of_twoZeroLaw sous `TwoZeroSuccessorPrimeLaw` +
  `PivotFreePivotUnique`. PRÉMISSES OUVERTES : TwoZeroSuccessorPrimeLaw (EXPÉRIMENTAL E47 seulement) et PivotFreePivotUnique. Pertinent (b)/(e) : chaîne discrète de pivots successifs,
  conditionnelle à la loi du successeur NON démontrée.
- `R/RhGapCriterion/CoupledRigidGrammar.lean` : rigidité maîtresse zéro-premier : structure `CoupledRigidGrammar` : M^Z = M (bloc reconstruit depuis les zéros = bloc premier : toutes
  projections positions/gaps/transitions/patterns/familles/bords/ordres/densités/occurrences fixées par une égalité de structure), source complète des vrais zéros encode le même bloc
  (encodeZeroGrammar canonicalZetaZeroSource = M^Z), rigidité inverse premiers → zéros (toute continuation déterminée par le produit d'Euler a la source canonique de zéros, membres ET
  multiplicités), faisceau complet de rigidités. Toutes obligations déchargées par théorèmes déjà compilés (canonicalCoupledRigidGrammar) ; any_count_position_gap_object_eq (toute
  fonction déterministe de (compte, position, écart) coïncide sur M^Z et M) ; offline_snapshot : sous hypothèse hors-ligne le même organisme porte un gap de hauteur nul ET M^Z=M.
  COMPILÉ. Pas d'hypothèse RH. Pertinent (c) : identifiabilité totale des premiers (et écarts) depuis les zéros, et zéros depuis tous les premiers (Euler) ; mais pas depuis les seuls
  écarts discrets.
- `R/RhGapCriterion/Round26EUOperatorWeldDichotomy.lean` : Tour 26-EU : prédicat `CommonFactorWeldAt F15 F51 z` (les coefficients dominants méromorphes de la paire orientée sont un MÊME
  multiple scalaire A≠0 des deux entrées hors-diagonale de l'opérateur croisé réfléchi du vrai zéro) ; jamais affirmé habité. THÉORÈMES COMPILÉS : un weld à facteur commun force Re z =
  1/2 en une étape (commonFactorWeld_forces_critical) ; donc il ne peut exister à droite de la ligne (not_commonFactorWeld_of_re_gt_half) ; si le weld existe à chaque zéro non trivial
  alors RH (rh_of_commonFactorWeld_everywhere) : ÉQUIVALENT-À-RH (reformulation exacte) ; contraste : les entrées hors-diagonale de l'opérateur sont toujours ≠0 (puissances réelles
  strictes de 11/5) et avec DEUX facteurs indépendants le weld est toujours satisfaisable (twoFactorWeld_always_satisfiable) : toute la force vient de la COMMUNAUTÉ du facteur.
  RIEMANN_HYPOTHESIS_PROVED reste false. OUVERT : existence du weld.
- `R/RhGapCriterion/Round27LPairwiseHeightFiberRigidity.lean` : transcription de docs/RH_MAITRE_MATHEMATIQUE_FIBRES_DE_HAUTEUR.md (aucun axiome/sorry revendiqué). RIGIDITÉS COMPILÉES :
  deux zéros vrais distincts tous deux centraux ont des hauteurs distinctes (distinct_central_trueZeros_have_distinct_heights) ; dans la liste ordonnée des représentants positifs, deux
  entrées centrales à positions distinctes ont un écart de hauteur >0 (ordered_central_pair_heightGap_pos) ; un écart de hauteur adjacent nul force qu'au moins un des deux membres est
  hors ligne (ordered_adjacent_zeroHeightGap_zero_forces_off) ; route constructive OFF → écart de zéro réel nul sans l'équivalence terminale
  (off_trueZero_gives_actual_ordered_zeroGap_constructive : un zéro hors-ligne donne un écart de constellation de hauteur exactement 0) ; un miroir OFF fidèle a écart de hauteur brut 0
  mais écart premier-arête transformé sans perte non nul sur toute arête (off_mirror_zeroHeightGap_but_lossless_primeEdgeGap_nonzero). Pertinent (c)/(d) : l'écart de hauteur nul est la
  face OFF ; l'écart premier est strictement >0 : c'est la contradiction en miroir.
- `R/RhGapCriterion/Round26B4OfflineOrbitMechanismAudit.lean` : audit GÉNÉRIQUE (sur ℝ/ℂ, aucun zéro de zêta, aucune hypothèse IsNontrivialZetaZero) du mécanisme d'orbite hors-ligne :
  facteur d'échelle 4^{β−1/2} >1 ssi β>1/2, <1 ssi β<1/2, =1 sur la ligne (offline_above_scale_factor_gt_one, …below…lt_one, on_line_scale_factor_eq_one) ; réflexion fonctionnelle z ↦
  1−conj z préserve Im, réfléchit Re autour de 1/2, fixe le point ssi Re=1/2 (reflect_conj_*). COMPILÉ. Audit textuel de ponts existants : module exact de la valeur propre d'échelle
  (zero_scale_eigenvalue_abs) ; sous-exponentialité ⇒ module ≤ 1 (eigenvalue_modulus_le_one_of_operator_subexp, conditionnel à hsub) ; subexponential_mode_forces_re_le_half ;
  theoremF_RH_from_T_spectral_rigidity et theoremG_RH_from_mellin_rigidity (RH CONDITIONNELLEMENT à `Subexponential E` et à `hforce` : deux hypothèses NON prouvées pour le canal T réel
  = obligations ouvertes) ; round26_grammar_spectral_scale_rigidity : tentative de fermeture par la grammaire, n'aboutit pas (RÉFUTÉ/ÉCHEC documenté). Pertinent (d) : le facteur
  4^{β−1/2} (OFF sert via β) .
- `R/RhGapCriterion/SemanticTransportClosure20260821/CompleteDiscoverySemanticSpine.lean` : corrige une erreur de portée : MasterOffLineSemanticCase.R1ThroughR11 n'est PAS toute la
  rigidité découverte. Structure `CompleteOfflineDiscoveryBundle` : sur UN vrai zéro hors-ligne de hauteur positive, rassemble : grammaire de zéro intrinsèque/relationnelle + identité
  de ligne + M^Z=M ; AV : la différence résiduelle réfléchie exacte est ÉVENTUELLEMENT strictement croissante sur toute échelle première consécutive assez grande ; AV : une colonne de
  changement 2/4 réelle porte un défaut sensible aux lignes non nul ; AW : ce témoin survit à toute vue sans perte étiquette/famille/pattern ; BG : le défaut réfléchi de Perron en forme
  close a un PLANCHER strictement positif canonique qui contrôle la différence à toute colonne première ; FD/FJ : la réflexion préserve la donnée de Laurent singulière orientée ;
  FDPerron : rapport de Perron centré base gauche/droite = holonomie de porteur direct ; même soudure pour le miroir ; FJ : retour à deux arêtes tau51 puis tau15, réflexion =
  conjugaison réciproque. Aucun terminal/RH/criticité/naturalité dans les champs. completeOfflineDiscoveryBundle_exists (COMPILÉ) ; eventual_change_columns_are_defective : à partir d'un
  rang N, toute colonne de changement (gnat%6 ∈ {2,4}) a des voix de grammaire distinctes pour ρ et son miroir. Pertinent (e)/(d) : croissance éventuelle STRICTE (monotonie) de la
  différence réfléchie à l'échelle des premiers consécutifs, sous hypothèse OFF ; c'est le seul résultat « croissance stricte » repéré, mais sur la différence réfléchie, non sur la
  fréquence attendue.
- `R/RhGapCriterion/XiAGBudgetAndDensityBridge.lean` : algèbre sûre de budget : borne inférieure de proportion de zéros sur la ligne c ⇒ hors-ligne ≤ (1−c)·total ; budget de masse de
  paires et de degré A/G ; cas 2/3−ε (interface, le théorème externe n'est PAS importé) : 6·degré ≤ (1+3ε)·total ; avec majorant Riemann–von Mangoldt ; densité décroissante :
  C·densité(x)<1 éventuellement ; quantification entière : degré entier ≤ borne <1 ⇒ degré 0 ; interface TDD eventually_zero_of_degree_density_control ; assemblage préfixe fini + queue.
  COMPILÉ. PRÉMISSE OUVERTE : le pont non trivial (borner le degré de bord A/G par une densité première décroissante) « délibérément laissé comme prémisse explicite ». Ne suppose pas
  RH.
- `R/RhGapCriterion/XiAGUnifiedExactInvariants.lean` : algèbre inconditionnelle de la campagne Xi/E44 : premier moment du quartet centré = 0, moment radial second = 4x² (>0 ssi x≠0),
  polynôme quartique centré z⁴+2(γ²−x²)z²+(x²+γ²)², discriminant en variable carrée <0 ssi x≠0 (γ≠0), identités de courbe implicite (vitesse, courbure), jacobien A/G et vitesse de phase
  verticale nulle en un zéro commun. COMPILÉ. Aucune affirmation sur la criticité. Audit d'itinéraires courbure/Wronskian (H31/H32).
- `R/RhGapCriterion/Mellin.lean` : Round 12, voie de Mellin directe. COMPILÉ : sous-exponentialité stable sous correction polynomiale (subexponential_of_le_two_add_polynomial :
  transport de la rigidité locale de θ vers ψ via (Qψ)² ≤ 2Qθ²+2D²) ; pont critique ponctuel |Q(t)| ≤ M√t·L ⇒ ∫Q²/t² ≤ M²L² log(b/a) ; existence d'un ε admissible 0<ε<2σ−1 pour σ>1/2 ;
  exposant de blocs de Mellin (ε+1−2σ)/2<0 ; seuil énergie → demi-plan sans zéro : décroissance ⟺ σ > (a+1)/2 ; marge −δ. Assemblage théorème G : `MellinRightZeroExclusion Z E`
  (propriété abstraite fournie par le théorème analytique de Mellin : « la rigidité locale exclut tout zéro à droite ») + Subexponential E + symétrie fonctionnelle ⇒ tout ρ de Z a Re ρ
  = 1/2 (theoremG_RH_from_mellin_rigidity, sans le paramètre hforce). TROU : la partie analytique complexe (convergence uniforme sur compacts, identité avec ζ'/ζ) « reste au niveau
  papier » ; la prémisse hmellin et la sous-exponentialité de l'énergie réelle sont OUVERTES (cf. M.52 non atteint). DÉMONTRÉ-DOC pour l'analytique, COMPILÉ pour les maillons réels.
- `R/RhGapCriterion/Round26DJChi3WalshCompression.lean` : la grammaire première EST le système binaire χ₃ : σ n = χ₃(p n) = ±1 ; potentiel φ n = (1−σ n)/2 ; cobord φ(n+1)−φ(n) =
  (σn−σ(n+1))/2 ; indicateur de changement cross n = (1−σn·σ(n+1))/2 (n≥2) ; le cobord se télescope : Σ = (σM−σN)/2, borné par 1 uniformément (abs_sum_coboundary_le_one) ; les quatre
  secteurs τ11, τ15, τ51, τ55 = base de Walsh (1±σn)(1±σn₁)/4 ; coordonnées spectrales (global=1, χ₃=σn, cobord, cross) (grammarSectorIndicator_spectral_coords). COMPILÉ. EXPÉRIMENTAL :
  l'autocorrélation adjacente est NON contrôlée (Σ = −23084 sur 148930 paires, −0,155·N) et reste la direction résiduelle du verrou. Aucune borne sur les sommes de σ ni de σnσn₁.
  Pertinent (c) : la grammaire des écarts (via χ₃) est un code binaire discret ; sa donnée contrôlée est seulement le cobord télescopique.
- `R/RhGapCriterion/TrueZeroPerronGrammarCarrierWeld.lean` : soudure exacte Perron / voix grammaticale / porteur sur UN vrai zéro, ponctuelle avant toute somme : terme résiduel de
  Perron en P = échelle centrale × signature brute du zéro (nontrivialZeroResidueTerm_eq_centerScale_mul_rawSignature) = centerScale · source(ρ) · towerCharacter(P,ρ)^{-1} ; chaque
  cellule de la table zéro/premier = différence avant de deux évaluations du MÊME porteur (zeroPrimeStepContribution_eq_carrier_endpoint_difference) ; la voix grammaticale = poids
  entier premier-seul × cette différence (grammarVoiceStep_eq_weight_mul_carrier_difference) ; défaut de rangée réfléchi = rectangle de quatre extrémités de porteur ; défaut de rangée ⟺
  inégalité des incréments de porteur (rowContributionDefect_iff_carrier_increment_ne) ; défauts d'incrément aux arêtes de début et de fin du même premier retour (X contexte hors-
  ligne). COMPILÉ. Pertinent (c)/(b) : une cellule de table = différence de porteur entre deux premiers consécutifs pondérée par l'écart-grammaire.
- `R/RhGapCriterion/Round26DXSingleLockThreeFormulations.lean` : Tour 10DC / 26-DX : UN SEUL verrou : ζ(ρ)=0 ⟹ transport harmonique contrôlé par l'isométrie partielle grammaticale
  première ; trois formes ÉQUIVALENTES pour chaque ρ : OPÉRATEUR (A A* A = A), ÉNERGIE (canal premier d'énergie borné ; primeChannelEnergyBounded_iff_critical), DS (couronne de tour
  uniforme ; towerTransportBounded_iff_critical) : single_lock_three_formulations. Chacune ⟺ Re ρ = 1/2 : donc la flèche EST RH en ce point (ÉQUIVALENT-À-RH ; pas un lemme intermédiaire
  ; la seule question légitime est la PROVENANCE, cf. docs/RH_Hypotheses.md §17 contre-modèle compilé). `chebyshev_delivers_the_single_lock` / `chebyshev_delivers_partial_isometry` :
  COMPILÉS mais CONDITIONNELS à `ChebyshevExponentGivesLogDerivBound (1/2)` (pont) et `ChebyshevErrorExponent (1/2)` (source) : ces deux prémisses sont OUVERTES (erreur de Tchebychev
  d'exposant 1/2 = équivalent classique de RH).
- `R/RhGapCriterion/Round26FJSingleLockComposition.lean` : Tour 10EH / 26-FJ : composition inconditionnelle (étiquettes NONTERMINAL_COMPOSITION / IDENTITY) : la réflexion préserve la
  donnée singulière orientée du porteur (carrierOrientedResidue_reflect) ; le rapport de Laurent de base réfléchi/direct = rapport des constantes d'accumulation = (source réfléchie /
  source) × (towerCharacter · conj towerCharacter)(p M) : reste exactement le rapport de sources et le facteur de module carré radial ; holonomie de bloc compose à tout indice
  intermédiaire ; réflexion envoie l'holonomie sur l'inverse du conjugué ; la cellule canonique : τ51 entrant puis τ15 sortant à travers le pivot p 3, réflexion = conjugaison réciproque
  par incidence (valable hors ligne) ; commutateur d'orientation-réflexion exact orientedTau15Cont(1−conj s) − conj(orientedTau51Cont s) = ½[(cross(1−conj s) − conj cross(s)) +
  (cobord(1−conj s)+conj cobord(s))] : s'annule ssi la correction cross/cobord s'annule (non prouvé). Aucune fidélité orientée ni criticité supposées. Pertinent (d) : reste réfléchi =
  facteur module-carré |tower|² à l'échelle p M : OFF lu par β via |p^ρ|².
- `R/RhGapCriterion/Round26B4InnovationTerminalPremise.lean` : substitue la prémisse « aT » par la prémisse d'innovation dans la route terminale compilée
  `R_and_aT_window_subexponential_implies_theta_mellin` (deux prémisses OUVERTES : énergie de fenêtre normalisée de R sous-exponentielle = de force RH (R = écart de Tchebychev aux
  premiers = carré moyen dyadique classique) ; énergie de aT sous-exponentielle = non terminale, aveugle au signe). COMPILÉ : le cobord grammatical est sous-exponentiel après
  translation de fenêtre (inconditionnel) ; transfert innovation ⇒ aT et réciproque aT ⇒ innovation (les deux prémisses sont ÉQUIVALENTES) ;
  `riemann_hypothesis_from_R_and_innovation_window_subexponential` et la version reconstruite depuis les zéros (…_zero_reconstructed_innovation_window_subexponential : premier énoncé du
  dépôt atteignant RH en utilisant l'égalité M^Z=M). Portée : hR reste de force RH (ÉQUIVALENT-À-RH) ; ni hR ni hJ ne sont prouvées : PRÉMISSES OUVERTES.
- `R/RhGapCriterion/Round26DZChebyshevFamilyClosure.lean` : Tour 10DE/DZ, correction expérimentale. Résultats : S1 bande 0<Re ρ<1 sur 50 zéros CONFIRMÉE ; S2 seuil de résidu : en un
  vrai zéro le résidu échelonné → 1,0000, à droite sans zéro → 0 linéairement CONFIRMÉE ; S3 exposant 1/2 : |E(x)|/x^{1/2} ≤ 0,64 jusqu'à 2·10⁶ NON CONCLUANTE (Littlewood : ψ(x)−x =
  Ω±(√x log log log x), l'échec est invisible à cette échelle) ; S4 positivité P4 : coefficients ≥0, après retrait du pôle min = −1 : LANDAU EXCLU. RÉFUTATION / RETRAIT :
  `chebyshevHalf_forces_critical_line` (Tour 10DB) a une prémisse FAUSSE (exposant 1/2 exact) : théorème vrai mais VIDE, ne pas l'utiliser. Forme correcte : ChebyshevExponentFamily
  (∀θ>1/2, |ψ−x| ≤ C_θ x^θ), classiquement ÉQUIVALENT-À-RH ; plus faible que la forme 1/2 (chebyshevExponentFamily_of_half) ; fermeture par amplification A4 (|d| ≤ ε ∀ε ⇒ d=0) :
  riemannHypothesis_of_budgetFamily ; budgetFamily_of_chebyshevFamily ; riemannHypothesis_of_chebyshevFamily (conditionnel au pont ∀θ>1/2 et au fait de bande). RIEMANN_HYPOTHESIS_PROVED
  = false. Contradiction signalée avec Round26DX (qui utilise l'exposant 1/2 : prémisse vide).
- `R/RhGapCriterion/Round26AYReflectedPairMirrorInvariance.lean` : Tour 10AY : l'effet miroir est une SYMÉTRIE de la paire réfléchie, pas un détecteur. COMPILÉ : le miroir échange les
  étiquettes gauche/droite ; le support de la paire et sa valeur psi sont EXACTEMENT invariants par miroir (reflectedPairPsi_mirror_invariant) ; le miroir réfléchit la distance signée à
  la ligne (Re−1/2 ↦ −(Re−1/2)) ; être hors ligne est invariant ; toute propriété/mesure de la paire est aveugle au côté (no_pair_law_separates_the_two_sides ;
  pair_measurement_is_mirror_blind) ; mirror_effect_is_a_symmetry_not_a_detector. CONSÉQUENCE : une loi capable d'exclure un zéro hors-ligne doit être une LOI DE TAILLE en |β−1/2|
  (borne supérieure première sur une grandeur invariante ReflectedPairPsiSizeLaw C : ‖psi‖ ≤ C t^{1/2}), jamais une loi grammaticale/ordre/famille/pattern. Cible survivante (diagnostic,
  jamais admise) : OUVERT. Pertinent (d) : le OFF/ON se lit en |β−1/2| (taille), cohérent avec « OFF sert par β ».
- `R/RhGapCriterion/PerronPort/Tactic/AdditiveCombination.lean` : tactique `additive_combination` (portée verbatim de PNT+) : outil de preuve, aucun énoncé mathématique. Note : exemple
  d'axiomes de démo retiré à la portée pour ne laisser aucune occurrence textuelle d'axiome. Sans lien.
- `R/RhGapCriterion/Round26AXCarrierValueFreedom.lean` : Tour 10AX, test de généricité : dans les trois porteurs de fenêtre (weightedRowWindow, canonicalFamilyMaskedWindow,
  canonicalPatternMaskedWindow) l'histoire première ne contrôle que QUELLES colonnes sont retenues ; les VALEURS retenues sont entièrement libres (genericRowWindow_attains ;
  …_free_on_retained). NO-GO : toute loi sans forme analytique du `grammarVoiceStep` ne peut rien interdire (row_blind_law_forbids_nothing ; row_blind_functional_law_forbids_nothing ;
  pattern/family_route_values_unconstrained ; carrier_routes_require_row_specific_input) : réfute d'un coup tous les candidats de forme grammaticale/famille/pattern ne consommant pas la
  forme close de la rangée (10AV). COMPILÉ. Pertinent (c) : écarts premiers (étiquettes de colonne) seuls ne portent aucune information sur les valeurs.
- `R/RhGapCriterion/ScientificRebuild20260829/GrammaticalGapKindNaturality.lean` : trois objets distincts : écart d'ordonnée réel successif (actualGZGapOfPassage), écart premier
  reconstruit depuis la source des zéros (encodedPrimeGapOfPassage), et NATURE grammaticale adimensionnelle (nullRel / forwardRel). Aucune identification des deux valeurs métriques
  (jamais ΔΓ = gnat). COMPILÉ : le côté premier est toujours forwardRel (écart premier >0, primeGapKindOfPassage_eq_forwardRel). Cible `GapKindNaturalityAt R i` (même passage, même
  nature des deux côtés) NON prouvée ; AUDIT ANTI-CIRCULARITÉ compilé : naturalité ⟺ écart GZ réel ≠ 0 (gapKindNaturalityAt_iff_actualGZGap_ne_zero et réciproque). PRÉMISSE OUVERTE /
  TROU : produire la naturalité depuis la composition même-passage sensible au membre (vrais membres → vrais contacts → position grammaticale → événement canonique → EncZ=M). Routes
  INTERDITES : supposer l'écart ≠ 0, la naturalité comme champ, FiberedGapNullityFidelity, FiberedMZEqM, SamePassageGrammaticalRelationIsPreserved,
  capture_defect_preservation_iff_critical_line, RH ; `canonicalSemanticStructuralRaccord` autorise un appariement fenêtre-zéro/bloc-premier arbitraire donc N'IDENTIFIE PAS l'événement
  sémantique. Pertinent (c)/(b)/(e) : ÉNONCÉ du trou central : relier l'écart d'ordonnée à l'écart premier du même passage ; équivalent à la non-nullité de l'écart d'ordonnée (face RH).
- `R/RhGapCriterion/SemanticTransportClosure20260821/FinalConditionalFirstReturnClosure.lean` : retire l'ancienne hypothèse terminale FirstReturnMemberSensitiveFidelity : l'objet «
  manquant » est le partenariat même objet déjà construit (FiberedCanonicalZeroPrimePartnership puis CanonicalLocalizedZeroPrimePartnership) stocké comme X.partnership dans tout
  FullyAlignedSameEventContext. COMPILÉ (certificats) : mêmes zéro/bloc, capture primeSide = M = M^Z, membre et miroir dans la capture, porteurs direct/réfléchi canoniques, fibre de
  hauteur commune (Im, Re) et (Im, 1−Re), retour grammatical exact (produit (1−2cross)=1), non-retour hors-ligne du même membre (‖porteur fin‖≠‖porteur début‖) ; tout zéro hors-ligne
  (hauteur positive ou négative par conjugaison) produit un tel contexte aligné. Certificat de remplacement, PAS un théorème RH conditionnel. Tout sous hypothèse hors-ligne.
- `R/RhGapCriterion/ScientificRebuild20260828/ZeroRegimeTransitionBeta.lean` : transition entre régimes de zéros triviaux et non triviaux, sensible à β. Deux cartes E44 : bord
  compactifié pour les triviaux (γ=0, q=0, extrémité gauche L = exp(m/β), droite à l'infini) et carte intérieure pour les non triviaux (γ≠0, contacts finis ; la loi inverse recouvre le
  vrai β et γ). COMPILÉ : β trivial exact = −2(n+1)<0 ; β non trivial dans (0,1) (bande ouverte, PAS RH) ; régimes disjoints ; γ trivial = 0, γ non trivial ≠ 0 ; le bord recouvre le β
  négatif réel ; l'intérieur recouvre le β ET le γ réels des non triviaux (nontrivialInterior_recovers_actual_beta/gamma) : RIGIDITÉ : un couple de contacts positif de stage m identifie
  (β, γ) d'un zéro. Aucune conjonction Re = 1/2. Pertinent (d) : le passage de régime (ON/OFF) se lit par β via la loi inverse tangente, γ fixé par la hauteur.
- `R/RhGapCriterion/P4Port/Analysis/Complex/DivisorFiber.lean` : port PNT+ : fibre finie du type d'indices de diviseur divisorZeroIndex₀ au-dessus de z₀ ; cardinal = multiplicité du
  diviseur = analyticOrderNatAt (fonctions entières) ; critères boule ε. COMPILÉ, outil (produit de Hadamard).
- `R/RhGapCriterion/Round26DOSplitInertTowerStep.lean` : Tour 10CV / 26-DO, E1 et E2 du programme causal. E1 : le contrôle externe de Beurling (Diamond–Montgomery–Vorhauer 2006 : zéros
  hors-ligne avec Euler et bon comptage) ne peut pas fabriquer un coloriage des premiers = restriction d'un caractère complètement multiplicatif PRIMITIF : chi3_isPrimitive (COMPILÉ,
  conducteur 3), équation fonctionnelle de la L-fonction complétée (chi3_completedLFunction_one_sub), L-fonction entière (chi3_differentiable_LFunction) ; classe R5 (symétrie) :
  NÉCESSAIRE et NON SUFFISANT. E2 : la grammaire choisit le PAS de la tour : l'étage m du canal combiné survit ssi χ₃(p)=1 ou m pair (combined_floor_weight_ne_zero_iff) ; caractère de
  tour multiplicatif en la base ; sur un premier INERTE les étages survivants sont les puissances du caractère de tour de base p² (pas doublé) ; grilles radiales p^{-2kd} (inerte) vs
  p^{-md} (scindé) différentes dès que d ≠ 0 (inert_radial_grid_ne_split_radial_grid). Synthèse grammar_selects_tower_support. Aucune conséquence terminale. Pertinent (d) : le couplage
  grammaire/β est dans le SUPPORT (parité des étages).
- `R/RhGapCriterion/Round26AXPsiConjugationRigidity.lean` : Tour 10AX niveau ψ complexe : RIGIDITÉ INCONDITIONNELLE : le psi zéro-côté canonique est réel (fixé par conjugaison) en tout
  argument ≥2 (psiRecoveredFromZeros_conj_eq_self ; …_im_eq_zero). Un zéro n'est jamais fixé par conjugaison ; hors ligne le mate réfléchi n'est pas le conjugué ; donc la paire
  réfléchie n'est jamais fermée par conjugaison (psi_conj_not_carried_by_reflected_pair, contre-théorème) ; la rigidité est EXACTEMENT ABSORBÉE par REST
  (reflected_pair_psi_im_absorbed_by_rest : Im(REST) = −(Im L + Im R)) ; absorption purement algébrique (psi_absorption_is_purely_algebraic) ; contre-modèle : réalité du total ≪ réalité
  de la paire (psi_reality_does_not_constrain_pair). Verrou résiduel nommé `RestPsiImaginaryRigidity` (REST réel pour tout zéro et échelle) : OUVERT, jamais admis ;
  restPsiImaginaryRigidity_forces_real_pair (conditionnel). NO-GO : la conjugaison seule ne contraint pas la paire. COMPILÉ.
- `R/RhGapCriterion/Round26DPPoleLocalizationControl.lean` : Tour 10CV / 26-DP, E4a : la localisation du pôle est AVEUGLE à la ligne critique : meromorphicOrderAt(−logDeriv G) = −1 pour
  toute G analytique d'ordre fini s'annulant en ρ (généralisation stricte de Round26DK : fait de méromorphie, pas d'arithmétique) ; témoin : s − ρ₀ avec ρ₀ hors ligne
  (exists_offLine_pole_localization) : « localisation exacte d'un pôle simple ⇒ ligne critique » RÉFUTÉ (classe entière) ; réalisation arithmétique : Diamond–Montgomery–Vorhauer. E4b
  (canal tordu de Beurling) NON effectué (serait circulaire). Correction de lecture de E2 : degré résiduel f(p) = 1 si σ=1 (scindé), 2 si inerte ; norme idéale N(p) = p^f ; étages
  survivants = puissances du caractère de tour de base N(p) (surviving_floor_eq_tower_over_idealNorm) ; module = N(p)^{−k(Re ρ−1/2)} ; la déformation radiale agit par un scalaire réel
  >0 : le no-go de classe de Round26DN s'applique verbatim : la grammaire fixe le degré résiduel (donc le pas) mais pas d = Re ρ − 1/2 : détecteur de d, jamais contrainte. COMPILÉ.
  Pertinent (d) : le module en N(p)^{-k·d} lit β via la norme idéale du premier.
- `R/RhGapCriterion/ZetaZeroHeightTruncation.lean` : P4.2 : tout zéro non trivial local est dans la bande ouverte (isNontrivialZetaZero_re_mem_Ioo : Re ∈ (0,1)) ; équivalence avec le
  type source de Kadiri ; troncature de hauteur stricte symétrique : finie, monotone en T, stable par conjugaison. COMPILÉ. Outil (comptage de zéros de hauteur <T).
- `R/RhGapCriterion/Round26EHUniformCarrierBoundTest.lean` : Tour 10DO/26-EH : test du chaînon « borne uniforme du carrier » (nommée, jamais supposée). ‖porteur(ρ,n)‖ = p_n^{−(Re
  ρ−1/2)} (norm_trueZeroCarrier). RIGIDITÉ/ÉQUIVALENCE COMPILÉE : borne uniforme à ρ fixé ⟺ 1/2 ≤ Re ρ (uniformCarrierBoundAt_iff_half_le_re) ; globale ⟺ TrueZeroRightHalfPlane ⟺ RH
  (uniformCarrierBound_iff_rh : ÉQUIVALENT-À-RH) ; une borne SUPÉRIEURE seule suffit (la réflexion donne l'autre moitié). REJECTED_PROVENANCE_FREE : pour tout z∈ℂ la borne ⟺ 1/2 ≤ Re z
  (même preuve, la zérohood n'intervient pas) donc une preuve ne peut pas passer par une propriété du porteur ; contre-témoin : points avec porteur divergent ; décomposition L+R+REST
  admet DEUX rayons (β et 1−β). Pertinent (d)/(e) : le module du porteur à l'échelle des premiers p_n^{-(β−1/2)} est monotone en n : croissant si β<1/2, décroissant si β>1/2 : lien
  direct « OFF lu par β, échelle par p_n » mais EXACTEMENT équivalent à RH.
- `R/RiemannHypothesisProof/ZeroSymmetries.lean` : miroir fonctionnel, conjugaison, quartet (docs/RH_STRATEGIE_SEMANTIQUE.md §8–10) : la hauteur d'un vrai zéro est non nulle (théorème,
  non champ ; ZeroNonTrivial.im_ne_zero via noRealZetaZeroInOpenUnitSegment) ; miroir 1−conj ρ : conserve la hauteur, radial complémentaire, involution ; point fixe ⟺ β = 1/2
  (FunctionalMirrorEqualsZeroIffCentral : description, pas hypothèse) ; hors centre membre ≠ miroir ; le miroir d'un zéro est un zéro et conserve la multiplicité (réflexion de Schwarz +
  équation fonctionnelle, adaptée de anthropics/formal-math zeta23) ; idem conjugué ; quartet de quatre vrais zéros deux à deux distincts sous OFF
  (NonCentralFunctionalQuartetHasFourDistinctZeros). COMPILÉ. Pertinent (d) : le miroir échange β ↔ 1−β à hauteur fixée.
- `R/RhGapCriterion/ScientificRebuild20260828/Core.lean` : couche de support diagnostique « même membre » (n'est plus la colonne active). Certifie : ρ vrai zéro non trivial (OFF =
  propriété du membre réel), bande ouverte, hauteur >0, partenariat même zéro/bloc/source canonique, verrou von Mangoldt de grammaire sur le bloc, quartet = même zéro, décomposition
  explicite lissée avec quartet, retour de grammaire première réel (PrimeGrammarReturn), réflexion membre = transport même zéro (memberReflectionAtPrimeReturn). FRACTURE DIAGNOSTIQUE :
  sous OFF la réflexion de membre ne revient pas (offMemberReflectionDoesNotReturn) alors que le retour premier est réel (exactReturnFracture) : ce N'EST PAS une contradiction avec la
  reconstruction collective ; imposer le verrou de retour universel de membre est de force RH (FinalSemanticLockStrengthAudit). Contacts vrais récupèrent β et γ du même zéro
  (contactPairRecoversSameZero) ; contacts membre ≠ miroir (contactFracture) ; cocycle contact → premier ; soudure Perron/porteur sur le même bloc ; 32 surfaces non terminales ;
  primesDetermineCanonicalZeroSource. COMPILÉ. Pertinent (c)/(d).
- `R/RhGapCriterion/ScientificRebuild20260828/ConstraintRegistry99.lean` : registre C01–C99 « contrat de référence sémantique » (99 identifiants, phases : zeroRegime C01–C20,
  contactGeometry C21–C28, primeHistory C29–C41, pivotTour C42–C55, sameEventLocalization C56–C66, betaUniqueness C67–C75…). ATTENTION AXIOME : `allConstraints_length`,
  `allConstraints_nodup` et la couverture de phase sont prouvés par `native_decide` (lignes 49, 50, 185) : AXIOME Lean.ofReduceBool introduit, hors du jeu standard {propext,
  Classical.choice, Quot.sound} contredisant C97 (« axiomes autorisés : propext, Classical.choice, Quot.sound ») : TROU/contradiction interne. Contenu clé des contraintes : C23 hauteur
  fixe la largeur de contact log(R/L)=mπ/γ ; C24 hauteur + contact gauche réel fixent β ; C25/C26 la paire de contacts vraie récupère γ puis β ; C28 même hauteur + même contact gauche ⇒
  même β ; C30–C31 canal zéro reconstruit positions/écarts premiers ; C32 écarts premiers consécutifs >0 ; C38–C40 compte local = différence de cumuls, ΔPsi local ; C41 Riemann–von
  Mangoldt = contrôle de comptage certifié ; C45 le cocycle générique seul n'est pas un théorème de localisation ; C48–C50 le pivot de tour à deux transitions est p(n+1), unique premier
  entre p(n) et p(n+2) ; C56–C58 aucun sélecteur hauteur→premier, branche ou placement gauche synthétique dans la preuve active ; C59 HeightPrimeContactDeterminacyLaw historique n'est
  pas l'architecture active ; C60 `SameEventPivotContactLocalization` = type d'événement sémantique exact ; C61–C66 l'événement retient un indice, un étage, des branches, une cellule
  réelle finie, contacts du membre et du miroir, pivot dans la cellule, verrous de position/écart et de comptage local ; C67–C73 largeur de cellule fixée par γ pour membre et miroir,
  même échelle gauche localisée ⇒ β membre = β miroir, réflexion ⇒ β miroir = 1−β, donc β=1/2 ; C74 `SameEventLocalizationLaw` = cible universelle d'implémentation ; C75 elle implique
  β=1/2 pour tout zéro non trivial ; C76 preuve active = déterminacité/unicité sans architecture de contradiction OFF ; C77–C87 contrôles OFF et tables brutes conservés ; C90 même
  bloc/pivot seul ≠ même incidence/cellule ; C91 provenance même-objet/même-événement à PROUVER ; C94 le constructeur de localisation ne peut pas lire ρ.re ou β en amont ; C96
  sorry/admit = 0 ; C98 « il reste la construction fidèle de SameEventLocalizationLaw + compilation » ; C99 RH déclarable seulement après localisation, β=1/2 universel, pont RH et audit
  complet. OUVERT : SameEventLocalizationLaw (le trou cité : de l'écart/hauteur vers la cellule de contact/pivot du même événement). Pertinent (a)(b)(c)(d).
- `R/RhGapCriterion/P4Port/NumberTheory/LSeries/RiemannZetaAbelContinuation.lean` : port PNT+ : continuation de ζ par sommation d'Abel : ζ(s) = 1 + 1/(s−1) − s∫_{(1,∞)}{u}u^{−s−1}du sur
  {s≠1, Re s>1/10} (riemannZeta_eq_zetaAbelContinuationFormula), borne ‖·‖ ≤ 1+‖1/(s−1)‖+‖s‖/Re s, analytique. COMPILÉ. Outil.
- `R/RhGapCriterion/Round26ESOrientedPrincipalPartGeneric.lean` : Tour 26-ES : le canal cobord (τ15−τ51) est analytique sur le demi-plan droit ouvert (coboundaryChannelLimit_analyticAt,
  ordre méromorphe ≥0). SI F15, F51 forment une paire de continuation orientée (IsOrientedContinuationPair : leur différence = canal cobord ; prédicat nommé, jamais admis inhabité) ET
  F51 a un pôle en z (Re z>0) ALORS F15 a le même ordre méromorphe et le même coefficient dominant que F51 en z (orientedPair_meromorphicOrderAt_eq ; …TrailingCoeffAt_eq ; corollaire
  aux zéros de ζ) : fait générique (GENERIC_Z_VALID), n'utilise que 0<Re z. Construction canonique d'une paire à partir de Ccross arbitraire (orientedContinuation_isPair, add, sub) ;
  accord avec les séries brutes sur Re s>1 sous paramètre hC. Aucune existence de continuation méromorphe des secteurs individuels τ15/τ51 (pas de continuation connue au-delà de Re
  s>1). RIEMANN_HYPOTHESIS_PROVED = false. COMPILÉ analytique.
- `R/RhGapCriterion/SemanticTransportClosure20260821/ExhaustiveSameObjectOfflineContext.lean` : implémente H14 (docs/RH_Hypotheses.md) : paquet même-objet pour UN zéro hors-ligne :
  témoin de miroir ordonné ; paquet AV/AW/BG/AR/Perron ; retour grammatical commençant sur un VRAI défaut de famille de changement sensible aux paires ; visibilité de préfixe de rangée
  H3 sur la même première arête ; soudure Perron→porteur direct/réfléchi sur les mêmes extrémités ; témoin de demi-droite ; N'(1/2,T) > 0 (nprime_half_pos) et défaut radial pondéré de
  demi-droite >0 ; identités d'argument de rectangle exactes (−N'(1/2,T)) ; partie réelle de l'intégrale de rectangle pondérée ≠ 0 (déduite de la positivité, pas supposée) ;
  BlockCrossOperator = opérateur radial de défaut Re ρ − 1/2 ; le retour grammatical n'efface pas la déformation radiale (‖porteur(fin)‖≠‖porteur(début)‖) ;
  ¬ActualGrammarReversalNaturality (lecture de l'hypothèse OFF, pas réfutation de la stratégie) ; existence du contexte depuis tout zéro positif hors-ligne. COMPILÉ. Aucun champ de
  naturalité/criticité/RH.
- `R/RhGapCriterion/ZeroReconstructedMetaPatternContract.lean` : contrats Round 24 / M.35 (exemples) : la grammaire mod 6 reconstruite depuis les zéros : position zerosPrimePosition n ≡
  1 ou 5 mod 6 ; écart ≡ 0 mod 6 ⟺ même classe de la position suivante ; écart ≡ 2 ⟺ (5 → 1) ; écart ≡ 4 ⟺ (1 → 5) ; relation = transformOf (p n %6)(p(n+1)%6) ; unicité de la classe
  d'écart dans {0,2,4} (n≥1) ; zerosPrimePosition = p, strictement monotone, écart = gnat ; compte, π réel, θ, ψ reconstruits ; g n − log p n identique ; modes Tmode/Bmode/Omode
  reconstruits ; énergie/VTkernel reconstruits ; correctif de force M.35 : toute fonction F(position, écart[, compte]), tout bloc de motif, toute partition en classes κ, toute relation
  cyclique Rcyc sont IDENTIQUES sur reconstruction et canonique. COMPILÉ. Pertinent (c) : écarts premiers ≡ 0/2/4 mod 6 déterminés par les classes (1,5) des positions.
- `R/RhGapCriterion/TiltDriftLaw.lean` : Tour 20 : loi de dérive par conservation. COMPILÉ inconditionnel : dérives de classes (D0,D2,D4) ↔ (DT,DB,DO) (drift_mode_inverse) ; sous
  conservation D_T=0, deux degrés de liberté (DB, DO) exactement (conservation_reduces_drift_to_two_dof ; injectivité) ; recentrage laisse le canal T EXACTEMENT inchangé
  (recentering_preserves_total_mode) ; une correction additive sous-exponentielle préserve la sous-exponentialité. COMPILÉ conditionnel (hnorm, htilt EXPLICITES : tilt de conservation
  E[g]=log t) : dérive moyenne nulle, dérive d'un poids constant nulle, forme close de covariance de la dérive φ_β=Σ(β−β̄)(d−L)P, dérives de classes somment à 0. NON PROUVÉ :
  l'asymptotique D_c(x)=A_c·x/log x+o(·) exige la loi de clusters Hardy–Littlewood (non formalisée, EXTERNAL_INPUT) ; reste de LEMMA-TILT-ASYMPTOTIC. rh_claimed=false. Pertinent (c) :
  conservation E[g]=log t sur les écarts discrets (tilt) : prémisse EXTERNE ouverte.
- `R/RhGapCriterion/TransformDecomposition.lean` : Tour 19. COMPILÉ : les quatre transformations primitives Transform6 {τ11, τ15, τ51, τ55} correspondent bijectivement aux transitions
  d'états {1,5}² (transformOf_edge_correspondence) ; pour n≥2, la transition de premiers réalise EXACTEMENT une des quatre (transform_exhaustive_unique, transform_partition) ; g n =
  gnat n ; le gap se relève : gnat n = 6k + résidu de transition (gap_transition_residue_exists) ; (a) l'incrément canonique ΔT_n = Tmode(n+1)−Tmode n = (6k + 3·cross(τ) − log p_n)
  [innovation arithmétique J_n] + (φ(s_{n+1})−φ(s_n)) [cobord borné] (transformation_conditioned_increment_decomposition) ; (b) partition finie exacte de l'énergie V_T par toute
  classification finie κ (energy_kernel_class_partition ; promotion du calcul fini Round 10 : 17 258 classes, reconstruction 6,17e-12 = EXPÉRIMENTAL) ; (c) le cobord borné par 1
  préserve la sous-exponentialité de la cible (coboundary_preserves_subexponential_target, grammar_coboundary_does_not_break_subexponentiality). rh_claimed=false. Pertinent (c) : les
  écarts premiers (mod 6) = relèvement entier + cobord ; innovation J_n porte tout le contenu.
- `R/RhGapCriterion/ZeroSourceFidelityAudit.lean` : Tour 10AI, audit de fidélité zéro → premiers. `ZeroSource` (member : ℂ → Prop, mult : ℂ → ℕ) n'impose pas member ⇒ mult>0 : adjoindre
  un membre de multiplicité nulle ne change ni le canal, ni ψ, ni comptage, positions, écarts, ni la grammaire encodée (sourceZeroChannel_adjoin_null_member ;
  encodeZeroGrammar_adjoin_null_member) : donc `Function.Injective sourceZeroChannel` et l'encodeur sont FAUX sur le type entier (…_not_injective) : perte de conception, pas analytique.
  Classe normalisée IsNormalizedZeroSource (membre ⟺ mult>0) : la source canonique l'est ; une source normalisée est déterminée par sa multiplicité. Perte complémentaire : la fenêtre de
  constellation (zeroConstellationWindow, hauteurs, écarts, comptage) est UNIVERSELLEMENT aveugle à la multiplicité (lit seulement `member`) y compris sur la classe normalisée
  (isNormalizedZeroSource_double_mult). Diagnostic : le canal lit mult, la constellation lit member ; aucun ne transporte Z_FULL entier. COMPILÉ. Trou de design : porteur fidèle zéro →
  premiers. rh_claimed = false.
- `R/RhGapCriterion/ScientificRebuild20260828/ZeroFamilyCompleteProfiles.lean` : couche PRÉ-PREUVE : profils complets certifiés des familles : TrivialZeroProfile n (toujours vrai : β
  exact, γ=0, mult 1, relation de bord), NontrivialZeroProfile ρ (deux contacts tangents finis, récupération exacte de hauteur et partie réelle, symétries conjugaison/réflexion,
  multiplicité, comportement de tour), OffLineQuartetProfile (quatre membres complets sous OFF) ; RIGIDITÉ : à branche et stage positif fixés, la paire de contacts complète identifie
  INJECTIVEMENT un zéro non trivial (nontrivial_family_contact_pair_injective : Function.Injective (nontrivialContactSignature k m)) ; registre trivial/non trivial simultané. Le fait «
  contact tangent à γ=0 vaut 1 » est une totalisation, non la géométrie triviale. COMPILÉ. Pertinent (c)/(d) : identifiabilité d'un zéro depuis deux contacts (continuum réel de bornes,
  pas écarts premiers discrets).
- `R/RhGapCriterion/Round26FBReflectedSourceAudit.lean` : Tour 10EB / 26-FB. §A : le porteur canonique a deux amplitudes de provenance (source = reflectedRowCoeff ρ ; reflectedSource =
  reflectedRowCoeff ρ⋆) ; multiplicité conservée (inconditionnel) ; source·ρ(ρ+1) = reflectedSource·ρ⋆(ρ⋆+1) (multiplicité éliminée) ; ρ − ρ⋆ = 2(Re ρ − 1/2) réel ; ρ+ρ⋆+1 ≠ 0 ;
  RIGIDITÉ ÉQUIVALENTE : `source = reflectedSource ⟺ Re ρ = 1/2` (source_eq_reflectedSource_iff_critical : ÉQUIVALENT-À-RH, de même force que carrier_holonomy_eq_iff_critical du Tour
  10EA : route « comparer les deux sources » CLOSE) ; rapport des modules = rapport inverse des modules des positions. §B : le candidat FIRST_EXACT_MISSING_THEOREM du Tour 10EA
  (continuation méromorphe des secteurs individuels en chaque vrai zéro) est VRAI et VIDE (sectorContinuation_pointwise_is_vacuous : la fonction série sur Re s>1 et 0 ailleurs convient,
  un zéro a un voisinage dans Re s<1) : RETIRÉ / PROUVÉ_VIDE ; sectorContinuation_pointwise_not_a_lock. §C : commonFactorWeld_everywhere_is_rh : produire le weld à facteur commun
  partout est aussi fort que RH (CONCLUSION, pas lemme intermédiaire). COMPILÉ.
- `R/RhGapCriterion/SemanticTransportClosure20260821/DefectAnchoredReturnContext.lean` : réparation d'implémentation : partir de la colonne de défaut de famille de changement 2/4 RÉELLE
  (AV/AW) et étendre l'histoire première à un rang ultérieur m ayant le MÊME résidu primitif mod 6 (Dirichlet : exists_prime_index_gt_with_residue_mod_six — COMPILÉ, il existe un
  premier de même classe mod 6 arbitrairement loin ; exists_later_same_prime_residue) ; σ égaux ; bloc [n,m) : retour grammatical exact (produit (1−2cross)=1) dont la PREMIÈRE ARÊTE est
  exactement le défaut de paire miroir ; préfixes ordonnés séparés ; soudures Perron→porteur direct/réfléchi sur les mêmes extrémités ; opérateur de bloc radial (Re ρ−1/2) ; hors ligne
  le retour grammatical N'EST PAS un retour du transport relevé (‖porteur(fin)‖ ≠ ‖porteur(début)‖ ; grammatical_return_is_not_transport_return) ;
  DefectAnchoredReturnData/SameObjectContext existent depuis ρ positif hors-ligne. frontière : « squelette grammatical fini fermé ET relevé non revenant » = situation où une loi de
  naturalité/équivariance indépendante devrait agir. COMPILÉ.
- `R/RhGapCriterion/Round26B4InnovationEnergy.lean` : Tour 26-B4 (M.55) : COMPILÉ : innovation non-cobord innovationJ n = aT n − (φ(n+1)−φ(n)) = 6k + 3cross − log p_n (n≥2) ; énergie de
  fenêtre du cobord inconditionnellement sous-exponentielle (≈ e^{−U}) ; E(aT) ≤ 2E(innov)+2E(cobord) et réciproque : toute croissance de aT est portée par l'innovation. NON PROUVÉ
  (analyse honnête, flags `GRAMMAR_INNOVATION_ENERGY_SUBEXPONENTIAL_PROVED` et flags Tour 26 restent false) : sous-exponentialité de l'énergie d'innovation ; car (innovationJ n)² = (g_n
  − log p_n)² + O(g_n) + O(log p_n) donc c'est le second moment pondéré de la fluctuation brute des écarts premiers g_n − log p_n sur une fenêtre dyadique = objet R/Λ suivi depuis Round
  6/8/9/9A (LEMMA-T-SPECTRAL-RIGIDITY), prouvé ÉQUIVALENT-À-RH via theta_mellin_subexponential_excludes_right_nontrivial_zeros (Tour 25, M.53) ; aucun majorant inconditionnel du second
  moment des écarts premiers n'est disponible (densité de zéros non formalisée) ; aucun mécanisme échappant à cette équivalence trouvé (cohérent avec M.54). Pertinent (c)/(e) : donne
  exactement le lien écarts premiers → niveau énergie, mais face RH.
- `R/RhGapCriterion/ZetaSmoothedExplicitFormulaP4_6.lean` : P4.6, formule explicite LISSÉE (noyau x^s/(s(s+1))) : pour x>1, ψ lissé = x/2 − ζ'/ζ(0) + ζ'/ζ(−1)·x^{-1} + Σ_{trivial}
  termes + Σ_{ρ non triv.} (−mult·Perron.f(x,ρ)) (smoothed_riemann_explicit_formula, forme tsum globale) ; version tronquée en hauteur T admissible avec queues verticales et
  horizontales (…height_truncated_residues_and_boundary_terms) ; existence de hauteurs T_n ∈ (n+1,n+2) admissibles avec limites de bord
  (exists_admissible_heights_all_boundary_limits_with_tendsto) ; limite de bord gauche fixe. COMPILÉ. Pertinent (c) : formule lissée, pas ψ brute ; hauteurs de coupure choisies dans un
  continuum.
- `R/RhGapCriterion/Round26ARRelationalRigidityRecovery.lean` : Tour 10AR : composition explicite des rigidités relationnelles déjà compilées ; aucune hypothèse RH. COMPILÉ : un défaut
  de paire réfléchie existe à une colonne j≥2 (offline_orbit_internal_defect_ge_two : zeroPrimeStepContribution ρ j 0 ≠ celui du miroir ; preuve par non-bornitude de la différence de
  résidus) ; dichotomie exacte sur la colonne défaillante (offline_defect_column_grammar_dichotomy) : famille 0 (maintenance, poids 0 ⇒ lecture annulée) OU famille 2/4 (poids ≠ 0,
  défaut transporté dans la voix grammaticale) ; ne dit pas qu'une colonne 2/4 existe toujours (ailleurs AV/AW). `RelationalRigidityBundle T ρ` (identité, réflexion, hauteur, ordre, gap
  interne nul, colonne défaillante, lois, dichotomie, séparation LEFT/RIGHT, transport, premiers→zéros, M^Z=M) ; relational_rigidity_recovery. NO-GO de force :
  relational_bundle_no_strength_gain (le bundle est déjà une conséquence de hoff : n'ajoute aucune force) ; relational_bundle_exclusion_iff_offline_exclusion (exclure le bundle ⟺
  exclure OFF) ; rh_of_relational_bundle_exclusion conditionnel. OUVERT : contrainte indépendante.
- `R/RhGapCriterion/ZetaLogDerivVonMangoldt.lean` : Tour 23-B, P1 : −ζ'/ζ = Σ Λ(n)/n^s sur Re s>1 (wrapper Mathlib) ; résidu logarithmique = ordre analytique pour toute multiplicité
  (tendsto_mul_logDeriv_analyticOrder) ; en un zéro de ζ : (w−ρ)ζ'/ζ → m(ρ) ; en pôle s=1 : (w−1)ζ'/ζ → −1 via prolongement explicite zetaPoleFactor (analytique en 1, ≠0). COMPILÉ. Rien
  ne prouve Perron ni RH ici. Outil.
- `R/RhGapCriterion/Round25G2CVTkernelGramRepresentation.lean` : Round 25-G2C (M.48) « identification de signal » et représentation de Gram exacte (aucun sorry/axiome revendiqué).
  COMPILÉ : le signal cumulatif complet fullATCumulative (somme de tous les aT n depuis n=0) égale R exactement aux hauteurs premières (fullATCumulative_at_prime_eq_R) ;
  correctedTAtPrime m = R m + RChebyshevCorrection m avec correction = p 0 − log p m bornée par |2|+log p m ; poids de Gram gramWeight X j = largeur tronquée à X de l'intervalle
  télescopique entre p(j+1) et p(j+2), ≥ 0 ; noyau d'énergie energyKernelG(X; p(m+1), p(n+1)) = somme finie de Gram exacte (valable si X ≤ p(N+1)) ; VTkernel a X N = Σ_j gramWeight X j
  · (Σ_{m≤j} a m)² (VTkernel_eq_sum_weighted_cumulative_sq), spécialisé : VTkernel aT X N = Σ_j gramWeight X j · R(j+1)² (VTkernel_aT_eq_sum_weighted_R_sq).
  VTKERNEL_AT_IS_EXACT_TMODE_ENERGY reste FAUX (non revendiqué). Pertinent (c)/(e) : le signal est identifié depuis les écarts premiers (R = somme cumulée des g_n − log p_n) sur les
  hauteurs premières DISCRÈTES, énergie = somme de carrés pondérés ≥0 : face discrète ; mais pas de coercivité.
- `R/RhGapCriterion/Round26DAContactDefectWelding.lean` : Tour 26-DA. Partie A : constante optimale 1 (au lieu de 2) pour la somme pondérée du cobord grammatical : |Σ_{n∈[2,N)}
  (φ(n+1)−φ(n)) log p_n| ≤ log p_{N−1} (abs_weighted_grammar_coboundary_le_log_p ; version τ15−τ51 ; signe connu des termes d'Abel) : une direction en log x dans un porteur √x est
  éteinte à tout ordre utile. Partie B : weld du détecteur à deux contacts sur le défaut terminal CN : contactRatio β γ = exp((β−1/2)π/γ) ; inversion : β − 1/2 = (γ/π)·log contactRatio
  (γ≠0) ; le défaut pondéré de demi-droite droite D(T)=Σ_ρ (Re ρ − 1/2)·ord ρ = Σ_ρ ((Im ρ/π) log contactRatio(ρ))·ord ρ terme à terme (rightHalf_weighted_defect_eq_contactRatio_sum) ;
  D(T)=0 ⟺ tous les rapports de contact de la demi-droite droite valent 1. COMPILÉ. Pertinent (d) : le rapport de contact = exp((β−1/2)π/γ) relie β (OFF) et γ (hauteur) : l'OFF se lit
  par β via la largeur logarithmique mπ/γ.
- `R/RhGapCriterion/Audit/TrustedNativeBridge.lean` : pont entre primitives du projet et couche de confiance Mathlib-seule (RhGapTrusted, `Audit/TrustedNativeZeta.lean`) : prédicat de
  zéro non trivial équivalent (projectNontrivialZero_iff_trusted : bande dérivée, non stockée), multiplicité identique (analytic order), miroir identique ; supports stricts
  positif/ligne/droite identiques (alignedPositive/Line/Right_support_eq_trusted) et finis ; comptes (Ncount, Nline, Wright) et défaut pondéré Dright identiques
  (alignedRightWeightedDefect_eq_trustedDright ; projectDright_eq_trustedDright) ; trustedR12Partition et trustedC8Barycentric. COMPILÉ. Utile : sanity de définitions (anti-fausse-
  sémantique).
- `R/RhGapCriterion/Round26B4GrammarVoiceRow.lean` : Tour 26-B4 : première fonctionnelle grammaire-voix sur lignes complexes individuelles : poids grammatical de colonne k = changement
  signé d'état de bord (1 si gnat≡4, −1 si ≡2 mod 6, 0 sinon ; ∈{−1,0,1}) ; grammarVoiceStep ρ n k = poids × contribution individuelle du zéro ; grammarVoiceRow = somme sur K colonnes ;
  ÉQUIVARIANTE par conjugaison (grammarVoiceRow (conjugateMate ρ) = conj (…)) : pas de réalité de la ligne individuelle ; contre-test par permutation de colonnes à marginales conservées
  (somme des incréments et poids inchangées ; différence non nulle si poids ET incréments diffèrent) ; non-constance effective du poids sur colonnes réelles ; sommation par parties :
  poids constant ⇒ simple différence de bord. Aucune borne B4, aucune sensibilité à l'ordre sans hypothèse. COMPILÉ.
- `R/RhGapCriterion/Round26ANGrammarRigidityRestoration.lean` : correctif F4b (rh_claimed = false). Amputation 1 : `CompleteGrammarBlock` n'a que des champs de données,
  `completeGrammarBlockOf` accepte un triplet (compte, pos, écart) arbitraire ; §1 restaure la loi DANS l'objet : prédicat `GrammarRigid` (états dans le graphe fini {1,5} ; chaque écart
  dans exactement une famille de {0,2,4} ; clause de rigidité : écart et transition d'états se DÉTERMINENT MUTUELLEMENT = class_projection_complete ; transitions = arête du graphe ;
  déséquilibre familles 4/2 = quantité de bord). COMPILÉ : le bloc premier canonique et le bloc reconstruit depuis les zéros sont GrammarRigid (prime_/zero_completeGrammarBlock_rigid) ;
  la rigidité n'est PAS automatique (un triplet arbitraire la viole : grammarRigid_not_automatic). Amputation 2 : la grammaire interne des zéros G^Z n'a pas la loi de projection :
  famille = liste de transitions (dégénéré) ; la transition est AVEUGLE à la hauteur (ne dépend que du statut sur/hors ligne des deux membres) ; la transition ne détermine pas l'écart
  de hauteur interne ET l'écart interne ne détermine pas la transition (GZ_transition_does_not_determine_internal_gap ; GZ_internal_gap_does_not_determine_transition) : loi de
  projection mutuelle RÉFUTÉE dans les deux sens sur G^Z. Reclassification du Tour 10Z : aveuglement hors-ligne = PREUVE d'aveuglement des objets testés (corollaire de M^Z=M, qui efface
  l'identité des membres), pas réfutation de la grammaire sémantique (offline_blindness_coexists_with_restored_rigidity). Pertinent (c)/(b) : l'écart de hauteur des zéros n'est pas
  déterminé par les transitions premières et réciproquement : TROU/contradiction directe pour « lecture de l'écart donne la hauteur ».
- `R/RhGapCriterion/MasterLeanE58TotalTripleRoute.lean` : master E58 : unité de preuve = trois zéros ordonnés et leurs deux écarts de hauteur successifs ; contacts dérivés du membre,
  branche, étage (pas d'échelles libres). COMPILÉ : récupération de γ et β depuis la cellule de contact (recoversGamma/Beta), largeur = mπ/γ (contactWidth) ; sous OFF le miroir (même
  hauteur, β différent) DÉFORME le placement : contact gauche ET droit différents mais largeur logarithmique identique (offMirror_contactPair_deformation) ; écart de hauteur brut 0 mais
  écart premier transformé non nul (offMirror_zeroHeightGap_but_lossless) ; OFF crée un passage de zéro ordonné réel d'écart 0 (off_creates_actual_ordered_zeroPassage) ; côté premiers
  immuable : durée de tour towerSpan(T,n) − towerSpan(T',n) = (T−T')/π × largeur logarithmique de l'arête première canonique n (towerSpan_sub : RIGIDITÉ : la différence de portée de
  tour est nulle ⟺ T=T') ; environnement prédécesseur/pivot/successeur, écarts entrant/sortant >0, occurrences distinctes, verrous von Mangoldt ; trois zéros ⇒ deux relations rigides
  tour/arête première (threeZero_twoGap_tower_prime_rigidity, threeZero_twoGap_span_laws : écart de hauteur de zéro/π × largeur d'arête première). Registre des 99 contraintes + lignes
  d'évidence (master_has_exactly_99_*). Frontière d'intégrité : RETIRÉS comme erronés : ContactDeterminesCanonicalEvent (inclusion d'intervalle ≠ adresse générée par le contact),
  ThreeZeroContactRaccordLaw, MiddleMemberOff / ThreeZeroMiddleOffTwoGapIncompatibility (OFF n'est pas une mutation préservant contacts ni arêtes premières), prédicats de préparation
  terminale. Toute naturalité même passage future doit être DÉRIVÉE. Pertinent (b)/(c)/(e) : la RELATION CLÉ compilée la plus proche : écart de hauteur de zéros ↔ largeur logarithmique
  d'arête première via la durée de tour, mais l'écart de zéros et l'arête sont liés par l'identification de l'événement non démontrée.
- `R/RhGapCriterion/Round26B4PrimeGapExactMellinFullSandwich.lean` : Tour 10AC : la réduction 10AB est SANS PERTE. COMPILÉ : minoration à numérateur complet ; encadrement du terme de
  Mellin d'écart premier par le même numérateur N = (p_{m+1}−p_m)·(déviation au milieu)² + (p_{m+1}−p_m)³/12 sur p_{m+1}² (min) et p_m² (maj) (primeGapExactMellinTerm_full_sandwich) ;
  Bertrand p_{m+1} ≤ 2 p_m transporté aux réels ⇒ majorant ≤ 4 × terme exact (midpoint_majorant_term_le_four_mul_…) ; encadrement collectif énergie ≤ majorant ≤ 4 énergie ; ÉQUIVALENCE
  : `PrimeGapExactMellinSubexponential` ⟺ sous-exponentialité de la somme finie arithmétique Σ_k (…)/p_k² (primeGapExactMellinSubexponential_iff_midpoint_majorant) ;
  riemann_hypothesis_from_midpoint_majorant_subexponential CONDITIONNEL (hypothèse non prouvée : ÉQUIVALENT-À-RH, énoncé n'utilisant que les écarts premiers et la déviation au milieu :
  plus d'intégrale ni zéro). Route A2 : primeGapMidpointError m = R m + p0 − log p_m + (p_{m+1}−p_m)/2 (exact, via enumeration_bookkeeping), réécrit en somme sur familles d'écarts F_d ;
  R_eq_Tmode_add_aT_zero ; primeGapMidpointError_eq_Tmode_affine. Raccordement de porteur, aucune borne. Pertinent (c)/(e) : seule forme RH « écarts premiers seuls » (sous-
  exponentialité exp(εU) de somme sur k < 2e^U).
- `R/RhGapCriterion/Round26FQSingleLockProducerAudit.lean` : Tour 10EL / 26-FQ : audit exhaustif des producteurs du verrou unique. H1 : donnée régulière canonique du canal premier au
  zéro de demi-plan droit (primeGrammarChannelRegularDatum, extension amovible analytique ; existence ET unicité de la limite finie du canal accumulé à base M,
  existsUnique_carrierPrimeRegularDatum) ; dépendance de base = simple facteur d'échelle accumulationConstant (carrierPrimeRegularDatum_base_change) ; si la valeur régulière est non
  nulle, le rapport de bases = holonomie de bloc déjà connue (prémisse de non-nullité INCONNUE) ; réflexion de la valeur régulière = correction affine d'équation fonctionnelle, pas
  égalité des normalisations. H2 : premier jet = jet zêta − jet de correction de puissances premières (même dépendance de base, aveugle à l'orientation). H3 : soustraire les deux
  continuations orientées élimine Corr et laisse seulement le cobord connecté ; sommer garde le canal croisé libre (`IsConnectedAdjacentCorrelationContinuation` : type exact, aucun
  habitant). H4 : sur toute cellule première générique l'égalité des deux orientations ⟺ criticité (genericPrimeCell_oriented_equality_iff_critical : ÉQUIVALENT-À-RH ; détecteurs, pas
  producteurs). H5 : la borne disponible sur la corrélation adjacente χ₃ a exposant 1 (adjacentChi3Coefficient_coeffPartialSumBound_one) alors que la continuation dans la bande exige un
  exposant strictement <1 : `AdjacentCorrelationPowerSaving` : PRÉMISSE OUVERTE (aucun habitant) ; cohérent avec la corrélation adjacente mesurée NON contrôlée (DJ : −0,155·N). COMPILÉ.
- `R/RhGapCriterion/Round27DLocalizedPartnership.lean` : Round 27-D, partenariat fibré individuel localisé = porteur unique `CanonicalLocalizedZeroPrimePartnership T` (champs :
  partenariat global zéro-premier, contexte zéro local = FIBRE DE HAUTEUR contenant le couple, support commun à indices découplés, bloc premier partenaire avec ancrages pStart/pEnd
  SOUDÉS à la fenêtre première de la capture, défaut miroir canonique, branches directe/miroir, deux lectures de la même fibre). Ferme les défauts A (localisation), D (sélection de bloc
  : plus de « 2,4 » silencieux), E (identité de grammaire : états, transitions, orientations, entrée, sortie, retour = projections du primeSide de CE partenariat), G (persistance du
  défaut). COMPILÉ : block_identity ; zero/mirror ∈ contexte ; même hauteur, déviations opposées ; holonomie directe = entrée (0,1) du transport, miroir = (1,0) ; transport reconstruit
  des deux branches ; operator 0 1 = R^{−radial}, 1 0 = R^{radial} (radial = Re ρ−1/2) ; la différence propre est RECOUVRABLE depuis l'opérateur (radial_defect_recovered_from_operator :
  RIGIDITÉ) ; deux manifestations du même défaut (≥2 membres à même hauteur ; opérateur 01 ≠ 10 ; écart vertical NUL ; radial ≠ vertical) jamais identifiées ; l'instance canonique
  existe pour tout vrai zéro, tout bloc et toute fenêtre zéro (indices découplés : aucune force terminale). Pertinent (a)(d) : la hauteur seule localise le couple ; le défaut radial
  β−1/2 est lu par le RAPPORT premier R du bloc, pas par T.
- `R/RhGapCriterion/Round26B4OrderedGapPositionInterface.lean` : met les deux côtés de la confrontation grammaticale sous la même forme positionnelle et NE FAIT RIEN DE PLUS. COMPILÉ :
  côté premiers : gnat n ≥ 1, ≠0, >0 pour tout n (one_le_gnat, gnat_ne_zero, gnat_pos) ; côté constellation : l'écart interne à la position i de la vue ordonnée = l'entrée i de
  constellationGaps T (constellationGaps_getElem_eq_orderedInternalGapWithNext) ; sous hoff (un représentant positif de Re≠1/2) il existe un écart de constellation nul
  (exists_zero_gap_of_off_critical_line) à une position i (…position_with_zero_internal_gap…). TROU explicitement déclaré : AUCUNE correspondance entre la position i de la constellation
  et la position n des premiers n'est établie ; aucune décision sur la ligne critique. (Le théorème constellation_gaps_pos_iff_critical_line, cité ici, est une ÉQUIVALENCE À RH : tous
  les écarts de hauteur >0 ⟺ ligne critique.) Pertinent (b)/(c)/(e) : c'est exactement le chaînon manquant (écart de constellation ↔ écart premier).
- `R/RhGapCriterion/Round27ITrueMirrorOrderedFiberBridge.lean` : Round 27-I : instancie les théorèmes de contiguïté de 27-H sur le vrai membre ρ, son vrai réfléchi, le vrai
  LocalZeroContext et la vraie liste orderedPositiveRepresentatives T : un vrai zéro positif borné et son réfléchi sont dans la vue ordonnée (positive_true_zero/mirror_mem_…) ; témoins
  de positions OrderedPositiveMirrorPairWitness ; même hauteur ; toute position entre les deux porte la hauteur de ρ (height_eq_zero_between : fibre CONTIGUË) ; toutes les arêtes
  internes de constellationGaps entre les deux positions sont nulles (internal_constellation_gaps_zero_between) ; le contexte local et la vue ordonnée contiennent le même couple.
  COMPILÉ. Aucune égalité de rang zéro↔premier ; non terminal. Pertinent (a)/(d) : le couple miroir occupe une fibre de hauteur contiguë (gaps nuls) : face OFF de l'écart.
- `R/RhGapCriterion/TrueZeroTangentContactGeometry.lean` : géométrie de contact tangent sur le vrai zéro : β = Re ρ, γ = Im ρ ; équation de contact β·tan(γ log L) = γ, d'où β = γ/tan(γ
  log L) ; contact L_k : γ log L_k = phase + kπ ; l'extrémité droite de stage m est le contact m périodes plus loin (L_{k+m}) : log(R/L) = mπ/γ (e44Delta_tangentStage) et élimination de
  γ : Δ tan(mπ log L/Δ) = mπ/β (E44TangentEliminatedLaw ; l'ancienne loi sans facteur m ne vaut qu'à m=1, E44TangentEliminatedLaw_stage_one_iff) ; RIGIDITÉS COMPILÉES : paire (L,R) de
  stage m récupère γ exactement et β exactement (e44RecoveredGamma_tangentStage ; e44TangentRecoveredBeta_eq) ; défaut critique = défaut radial ; contact(β) = contact(1−β) ⟺ β = 1/2
  (tangentContact_eq_mirror_iff_half) ; vrai zéro positif : contact du zéro = contact du miroir ⟺ critique (trueZeroTangentContact_eq_mirror_iff_critical) ; hors-ligne contacts
  distincts (trueOffline_tangentContact_ne_mirror) ; towerCharacter au contact = L^{−(β−1/2)}·phase ; cocycle contact → échelle première = rapport de caractères de tour (même zéro ; pas
  un rang). Aucun point OFF synthétique. COMPILÉ. Pertinent (a)(b)(d) : formules de lecture hauteur↔largeur et β↔placement ; OFF visible par le placement des contacts, pas par la
  hauteur.
- `R/RhGapCriterion/ScientificRebuild20260828/RealObjectsSpine.lean` : colonne active relationnelle « objets réels » (remplace la posture invalide : un membre OFF isolé censé reproduire
  un retour collectif premier). Ordre mathématique : ζ et zéros triviaux prouvés (trivialZeroFoundation : ζ(−2(n+1))=0, mult 1) ; zéro non trivial réel (jamais synthétique) ; sous OFF
  le quartet complet de 4 membres (offLineSuppliesFullQuartet) dont la paire de même hauteur distincte {ρ, miroir} (offLineSuppliesDistinctSameHeightPair) ; relation zéro-côté ordonnée
  : OFF force un écart de hauteur interne NUL quelque part (offLineForcesOrderedZeroGap) ; histoire première réelle : écarts >0 (canonicalPrimeGapPositive/Nonzero) ; soudure paire-
  miroir / colonne première (MirrorPairPrimeJunction, LocalizedMirrorPairPrimeWeldCase) sans identifier les deux indices : le même cas soudé contient un écart de zéro nul ET un défaut
  sensible aux paires sur le bloc premier ET un écart premier >0 (weldedCaseHasZeroGapAndPairPrimeDefect, weldedCasePrimeGapPositive) ; mêmes labels premiers, entrées de paire
  différentes (weldedCaseSamePrimeLabelsDifferentPairEntries) ; cellules de contact E44 corrigées (E44TangentEliminatedLaw, recouvre γ ; OFF scinde le contact miroir) ; cocycle contact
  → premier = identité même zéro ; état `RealObjectBoundaryState`. FRONTIÈRE délibérée : AUCUN théorème « indice de zéro-gap = indice de prime-gap », « M^Z=M ⇒ retour de membre », «
  l'écart premier est déformé par un zéro OFF », « contact = premier par rang », ni FINAL_SEMANTIC_LOCK (ÉQUIVALENT-À-RH). COMPILÉ. Pertinent (b)/(c)/(d)/(e) : synthèse des deux faces
  avec TROU : zero-gap index ≠ prime-gap index non relié.
- `R/RhGapCriterion/ScientificRebuild20260829/SingletonPassageEncZFactorization.lean` : factorise le passage singleton sélectionné dans la cellule EncZ sélectionnée (pont typé que
  SameEventSingletonPassage.lean déclarait manquant : EXACT_FIRST_MISSING_TYPED_BRIDGE = contribution locale de passage → cellule EncZ ; perte d'information à la somme totale du canal ;
  LOCAL_ENCODER_AGREES_WITH_ENCZ_SELECTED_CELL = false). Trois travaux séparés : (1) réalisation d'étiquette première : cellule EncZ sélectionnée = écart premier reconstruit depuis la
  source = gnat (colonne stockée) (selectedEncZCell_eq_gnat) ; accord lecture première du codeur local = cellule EncZ (localPrimeReadout_agrees_with_encZ_selected_cell : COMPILÉ) ; mais
  `LOCAL_GZ_PASSAGE_ENCODED_INTO_ENCZ_CELL` reste FALSE ; (2) la paire miroir {ρ, 1−conj ρ} comme sélection du canal : card 2 sous OFF, même hauteur, décompositions exactes
  inconditionnelles de ψ, compte pondéré, compte premier réel en part paire + reste (seam_*_rest_decomposition) ; (3) la cellule EncZ = valeur de l'opérateur d'extraction fixe (plancher
  puis infimum d'un ensemble de niveau puis différence : non linéaire) appliqué à pair+reste : selectedEncZCell_factors_through_seam_split ; la paire n'entre qu'additivement donc la
  cellule ne peut séparer paire et reste ; seam_two_realizations : zeroPassageReadout = some 0 ET primeCellReadout = gnat(pStart). NON FAIT : la colonne stockée est la colonne de défaut
  sensible aux paires de l'ancienne soudure, PAS prouvée être le premier pointé par le centre de contact vrai du membre ; ni nullité transportée, ni index zéro = index premier, ni écart
  d'ordonnée = écart premier. SeamRestDoesNotAbsorbPair : diagnostic optionnel AGRÉGAT, retiré comme « dernier verrou » (classification retirée), prémisse nulle part. Travail d'identité
  d'événement renvoyé à TrueContactCenterPrimeEvent.lean (hors liste). Pertinent (b)(c)(e) : confirme que la lecture de l'écart premier au passage nul est un simple readout ;
  l'identification du premier pointé par le contact est ouverte.
- `R/RhGapCriterion/Round26BGRealProgressionFloorAudit.lean` : Tour 10BG, audit de progression réelle : H-A, H-B, H-C, H-D OUVERTES ; LOCAL/MULTI_COLUMN/GLOBAL_ASYMPTOTIC_ROUTE = OPEN ;
  UNIQUE_SURVIVING_ROUTE = NOT PROVED. COMPILÉ : forme close 10AV ‖D_ρ(x)‖² = A x^{2β} + B x^{2(1−β)} + 2C x (A,B>0, C signe libre) ⇒ ‖D‖²/x = A t + B/t + 2C avec t = x^{2β−1} ; AM-GM :
  A t + B/t ≥ 2√(AB), atteint en t=√(B/A) ; plancher réfléchi F ρ = 2√(AB)+2C = 2(‖a‖‖b‖ − Re(a conj b)) ≥ 0 (nul sur la ligne critique) valable à toute échelle
  (reflectedNormSqProfile_ge_floor) ; hors ligne le plancher est ATTEINT à une échelle réelle finie (…floor_attained, normalizedReflectedDefect_isLeast), mais cette échelle x* < 2
  (contrôle E034 bloc B, EXPÉRIMENTAL) donc jamais une colonne première ; hors ligne la quantité normalisée est NON BORNÉE supérieurement (normalizedReflectedDefect_unbounded) ;
  positivité brute de la forme close aveugle à l'exposant (closedForm_nonneg_is_exponent_blind : vaut pour tout e) ; majorant d'Abel actuel ≥ taille d'une entrée ‖a_ρ‖ x^{Re ρ}
  (trueAbel_majorant_ge_row_size) et une puissance d'exposant >1/2 dépasse tout ordre critique x^{1/2} (rpow_gt_half_beats_critical_order) : insuffisance de CE majorant ; expérience
  E033 bloc 2 invalidée, remplacée par E034 bloc A (aucune cancellation anormale vs signes aléatoires : EXPÉRIMENTAL). H-C : le transport le long d'une égalité est redondant
  (transport_adds_no_exclusion). Pertinent (d)/(e) : ‖D‖²/x est non borné et minorée par un plancher : traduction exponentielle t = x^{2β−1} de l'OFF en échelle x (T? non, x) ;
  croissance non bornée mais pas stricte monotone.
- `R/RhGapCriterion/Round26AVReflectedDifferenceClosedForm.lean` : Tour 10AV : forme close exacte de la différence réfléchie et sa stricte croissance éventuelle (RÉSULTAT CLÉ «
  croissance stricte »). COMPILÉ : le terme de Perron d'une ligne = reflectedRowCoeff ρ · x^ρ (amplitude jamais nulle) ; annulation exacte de la phase commune (x^ρ · conj(x^{1−conj ρ})
  = x : l'égalité de hauteur n'est utilisée que sous la forme algébrique ρ + conj σ = 1) ; ‖D_ρ(x)‖² = A x^{2Re ρ} + B x^{2(1−Re ρ)} + 2C x (A>0, B>0, signe de C libre)
  (norm_reflectedResidueDifference_sq) ; hors ligne l'exposant dominant >1 donc le profil est STRICTEMENT CROISSANT à partir d'un certain X (exists_strictMonoOn_reflectedNormSqProfile)
  ; donc la norme de la différence réfléchie exacte est strictement croissante à toute échelle première consécutive assez grande (reflectedDifferenceEventuallyStrictOnPrimes_proved) ;
  défaut de rangée sur une queue cofinie (reflectedDefectTail_proved) ; DefectColumnMeetsChangeFamily prouvé inconditionnellement ; colonne 2/4 de défaut réel
  (strong_change_family_defect_proved). ÉQUIVALENCE : `ReflectedChangeFamilyCompatibility ⟺ RH` (certificat anti-circularité inconditionnel : ÉQUIVALENT-À-RH, jamais prémisse). Les lois
  de fenêtre premières ne voient que les coefficients (grammarWeight, grammarVariation) : elles bornent mais ne forcent jamais l'annulation (grammarVoiceRow_reflected_difference : la
  différence réfléchie = même fonctionnelle linéaire appliquée à D_ρ). Pertinent (d)/(e) : seul énoncé compilé de croissance STRICTE aux échelles premières p_n consécutives, pilotée par
  β (exposants 2β, 2(1−β)) et non par T ; sous hypothèse OFF.
- `R/RhGapCriterion/Round26ALSpineRestGrowthReduction.lean` : Tour 10AL : la spine sans perte transfère l'obstruction sur le RESTE ÉTIQUETÉ. Compose Round 25 (terme individuel = mode
  d'échelle zeroMode) et Tour 10AJ (Σ zéros = LEFT+RIGHT+REST, reste = somme sur le complément de la paire réfléchie, jamais par soustraction). COMPILÉ : canal total rééchelonné
  e^{−U/2}Σ = mode(ρ) + mode(miroir) + reste étiqueté (rescaledZeroSideChannel_eq_left_add_right_add_rest) ; norme exacte du mode ‖A‖e^{(Re ρ−1/2)U} ; le mode du miroir est borné
  (exposant opposé) ; MINORATION EXPONENTIELLE INCONDITIONNELLE : ‖A_ρ‖e^{(Re ρ−1/2)U} − ‖A_miroir‖ ≤ ‖canal total‖ + ‖reste étiqueté‖
  (offline_forces_total_plus_rest_exponential_lower_bound) ; TRANSFERT DE CHARGE : Re ρ>1/2 et canal total sous-exponentiel ⇒ reste étiqueté à croissance exponentielle de taux exact Re
  ρ−1/2 (offline_reflected_pair_forces_rest_exponential_growth : hnoncancel devient CONCLUSION) ; critère suffisant : canal total ET reste étiqueté sous-exponentiels ⇒ pas de zéro hors
  ligne ⇒ Re ρ ≤ 1/2 ⇒ ligne critique (symétrie fonctionnelle) ⇒ RH (riemannHypothesis_of_channel_and_rest_subexponential). PRÉMISSES OUVERTES : ZeroSideChannelSubexponential (de force
  RH = LEMMA-T-SPECTRAL-RIGIDITY) et ReflectedPairRestSubexponential. Audit : REST_SUBEXPONENTIALITY_IMPLIED_BY_RH = true vacuement ; …IMPLIES_RH_ALONE = NOT_PROVED ;
  CONJUNCTION_IS_RH_EQUIVALENT = true ; CONJUNCTION_IS_A_REDUCTION = false (critère suffisant équivalent, pas une réduction). Pertinent (d)/(e) : croissance exponentielle de taux β−1/2
  le long de U=log x.
- `R/RhGapCriterion/Round26EBTrueZeroLoopPowerBounded.lean` : Round 26-EB : cible de clôture MINIMALE vs mécanisme de provenance. Bloc de boucle canonique certifié [2,4) (indices du
  premier 5 et du premier 11, même état mod 6 : boucle fermée ; holonomie d'intervalle = 1 par télescopage σ_M σ_N = 1 ; rapport p_N/p_M > 1 donc le module lit le défaut d). Objet
  `TrueZeroLoopPowerBounded M N` (borne unilatérale des puissances d'un module, aucune phase/tour/holonomie/Chebyshev/Perron/Mellin) ; forme cofinale plus faible ; lemme : x^k ≤ C à
  exposants cofinaux ⇒ x ≤ 1 ; clôture : `trueZeroLoopPowerBounded_forces_rh` (borne unilatérale + réflexion = amplification A1). RÉSULTAT TDD : le candidat se réduit à son noyau :
  LoopPowerBoundedAt ⟺ ‖ratio‖ ≤ 1 ⟺ 1/2 ≤ Re ρ ; donc TrueZeroLoopPowerBounded ⟺ TrueZeroRightHalfPlane ⟺ RH (trueZeroLoopPowerBounded_iff_rh : ÉQUIVALENT-À-RH, force exactement RH) ;
  plus faible que TowerTransportBounded (qui ⟺ Re=1/2), que TrueZeroPrimePowerIntervalRealization, que les budgets de régularité ; contre-modèle ponctuel ρ=1 (strictement plus faible au
  niveau du prédicat ponctuel). La tour et la grammaire sont « décoratives » pour la clôture : l'effort doit porter sur la FLÈCHE DE PROVENANCE. TDD_TARGET_STATUS =
  REEVALUATION_IN_PROGRESS, aucune cible verrouillée. COMPILÉ. Pertinent (d) : module de boucle (p_N/p_M)^{−(β−1/2)} : le ratio premier lit β.
- `R/RhGapCriterion/Round26FORegularPartReflection.lean` : Tour 10EK / 26-FO : conjugaison de Schwarz et réflexion fonctionnelle de la donnée régulière de −ζ'/ζ, correction
  archimédienne explicite (log-dérivée de Γℝ⁻¹, aucune constante libre). COMPILÉ : logDeriv ζ(conj s) = conj logDeriv ζ(s) ; zetaLogDerivRegularDatum(conj ρ) = conj(donnée) ; logDeriv
  completedζ(1−s) = −logDeriv completedζ(s) ; logDeriv ζ = logDeriv completedζ + correction archimédienne ; −ζ'/ζ(1−s) = ζ'/ζ(s) − A(s) − A(1−s) (negLogDeriv_riemannZeta_one_sub) ;
  donnée régulière réfléchie = −donnée − A(ρ) − A(1−ρ) ; loi finale du partenaire du porteur ρ → conj ρ → 1−conj ρ (zetaLogDerivRegularDatum_reflectConj) ; correction archimédienne
  analytique sur Re>0. Outil du transport de réflexion.
- `R/RhGapCriterion/Round26EZCanonicalCarrierCore.lean` : Tour 10EB / 26-EZ : packaging, aucune nouvelle mathématique. §A : `CanonicalTrueZeroCarrierCore := {zero}` (UNE donnée libre :
  le vrai zéro) ; les huit champs du carrier 10EA deviennent des projections calculées (point de base, réfléchi, source, source réfléchie, état = σ, transition signée, caractère de
  tour, cocycle d'arête) ; snapshot du core = canonicalCarrier (rfl) ; source jamais nulle. §B : registre 32/32 des surfaces non terminales, classées honnêtement : 10 CORE_DEPENDENT
  (consomment réellement un vrai zéro : fibre, transport commun, phase de hauteur, méromorphie au point du core) et 22 CORE_INDEPENDENT (grammaire première pure : réécriture, pas
  dérivation). Résultats réexposés : grammarRigid, projection écart/état (écart≡0 ⟺ même classe d'état suivante, 2 ⟺ 5→1, 4 ⟺ 1→5), holonomie de bloc = produit des extrêmes de l'état,
  retour ⇒ holonomie 1, transitions Transform6 ↔ arêtes, cross non cobord, fibre de hauteur : deux vrais zéros de même hauteur, tau15/tau51 sur la fibre = séries sur échelles premières
  avec multiplicateur de tour commun, support des étages (parité) ; `core_primeChannelSurface` valide seulement sur Re s>1 (aucun vrai zéro : « verrou analytique 1 ») ;
  core_meromorphicSurface : ou Re ρ = 1/2 ou pôle simple du canal premier en l'un des deux points de fibre. COMPILÉ. NO-GO : `core_alone_cannot_close` : (Core → RH) ⟺ RH : le 33ᵉ champ
  reste STRICTEMENT nécessaire ; 32/32 n'est pas un progrès vers RH.
- `R/RhGapCriterion/Round26ELPrimeHeightCrossOperatorFiber.lean` : Tour 10DS / 26-EL : garde τ15 et τ51 séparés (fibre cross orientée PrimeHeightCrossPairFiber(γ,σ) ∈ ℂ², somme = fibre
  cross 10DR) et les promeut en opérateurs 2×2. COMPILÉ : swap premier S = [[0,1],[1,0]] (grammarCrossV2 1 5 et 5 1 = 1 ; auto-adjoint, unitaire, normal) ; rapport du bloc [2,4) = 11/5
  ; opérateur radial T_d = [[0,P^{-d}],[P^d,0]] avec P=11/5 : T_0 = S ; T_d² = 1 pour TOUT d ; T_d normal ⟺ d=0 ; auto-adjoint ⟺ d=0 ; unitaire ⟺ d=0 ; d ↦ T_d injective ; produit des
  entrées hors diagonale = 1 (P^{-d}P^{d}) alors que la *-structure exige leur ÉGALITÉ. VERDICT CAS B : la normalité n'est PAS dérivable des soudures actuelles ;
  `trueZeroReflectedCrossOperator_normal_iff_critical` (IsStarNormal T_ρ ⟺ Re ρ=1/2) et `…_eq_swap_iff_critical` : toute hypothèse « T_ρ normal » ou « T_ρ = S » est RH au point ρ
  (ÉQUIVALENT-À-RH, circulaire). Anti-triche : involution_alone_does_not_force_zero_defect (INVOLUTION_ALONE_FORCES_RH = false). Pertinent (d) : le défaut d = β−1/2 se lit comme
  déformation hyperbolique du swap par le rapport premier P.
  (complément EL) Raccord positif : les deux entrées de T_ρ sont les rapports de caractères de tour tower(p4)/tower(p2) lus à la position radiale β et 1−β de la MÊME fibre de hauteur
  γ=Im ρ ; forme radiale COMPILÉE T_ρ = [[0,(11/5)^{−(β−1/2)}],[(11/5)^{β−1/2},0]] (phase de hauteur commune retirée) ; T_ρ² = 1 pour tout ρ ; la réflexion donne INCONDITIONNELLEMENT le
  PRODUIT T01·T10 = 1 ; la *-structure exige l'ÉGALITÉ T01 = T10 ⟺ Re ρ=1/2 (reflection_gives_product_star_needs_ratio ; all_trueZero_cross_operators_normal_iff_rh et …eq_swap_iff_rh :
  ÉQUIVALENT-À-RH) ; côté premier : supports de τ15 et τ51 DISJOINTS (produit des indicateurs = 0), la symétrie grammarCrossV2 1 5 = 5 1 est une symétrie du graphe à deux états, libre
  de ρ, jamais une égalité des deux séries orientées (star_compatibility_exact_gap). Conclusion : ZEROHOOD_IMPLIES_OPERATOR_NORMAL = false ;
  STAR_COMPATIBILITY_DERIVED_WITHOUT_NEW_HYPOTHESIS = false ; FIRST_UNPROVED_ARROW = tau15_zero_transport = tau51_zero_transport ; RIEMANN_HYPOTHESIS_PROVED = false.
- `R/RhGapCriterion/Round26M58MarkedStateGeometry.lean` : Tour 10E (M.58), géométrie de l'état marqué : état d'une voix à une rupture d'échelle = défaut scale-four canonique D₄ évalué
  au bord gauche d'une cellule (cellAffineState = thetaScaleFourDefectReal(scaleSubBreak U i j) ; pas un second objet défaut). COMPILÉ : différence exacte du noyau de cellule
  C_{m,k+1}−C_{m,k} = log p_{k+1} (seul le premier entrant survit) ; absorption d'extrémité (scaleSubBreak constant au-delà de la diagonale) ; poids de bloc blockWeight = masse de
  Mellin ∫dt/t² de la cellule = 1/a−1/b, cellInverseMass = blockWeight inconditionnel (dégénérescences incluses) ; télescopage de ligne des trois moments ; carré complété
  homogène/déshomogénéisé (scaleCellQuadraticForm_completed_square_le) ; géométrie : geometricCellVariance ≥ 0 EXACTEMENT (inégalité moyenne géométrique ≤ moyenne logarithmique, (log
  b−log a)² ≤ (1/a−1/b)(b−a), prouvée de zéro) ; DÉCOMPOSITION GLOBALE EXACTE B4 = Σ d²/w (centrée) + Σ G/w (géométrique) (thetaScaleFourMellinEnergy_eq_global_mean_variance_sum, log 12
  ≤ U) ; contribution géométrique ≤ (9/16)e^U (geometricContribution_sum_le_exp) donc normalisée ≤ 9/16 : taux 1 (= borne triviale) : AUCUN gain d'exposant. VERROU B4 restant : la
  contribution centrée Σ d²/w (OUVERT). Formule affine ponctuelle D₄(t) = 3t/4 + constante de cellule. Zéro sorry/axiome déclaré.
- `R/RhGapCriterion/Round26M58MarkedStateB4Comparison.lean` : comparaison bidirectionnelle B4 ↔ énergie de l'état marqué, CONDITIONNELLE à hmax (longueur maximale de cellule L) : B4 ≤
  2·(énergie d'état marqué) + (27/64)L²e^{−U} et (énergie d'état marqué) ≤ 2·B4 + (9/32)L²e^{−U} (équivalence à constantes près + reste de dérive explicite) ; cellLength ≤
  4(p_{j+2}−p_{j+1}) ; cellule gauche ≥ e^U ; bornes cubiques de dérive et de variance géométrique (9/64)ℓ³/e^{2U}. VERROU EXACT : le reste L²e^{−U} n'est PAS sous-exponentiel :
  inconditionnellement le seul majorant d'écart premier est de type Bertrand L ≲ e^U ⇒ taux 1 ; il faudrait L ≲ e^{U/2+ε} = borne sur les écarts premiers de FORCE RH.
  ALGEBRAIC_TWO_SIDED_COMPARISON_PROVED = true ; REMAINDER_SUBEXPONENTIAL_FROM_AVAILABLE_THEOREMS = false. Pertinent (c)/(e) : lien quantitatif direct écart premier max ↔ énergie : L ≲
  e^{U/2+ε} est l'hypothèse écart premier de force RH.
- `R/RhGapCriterion/Round26M58MarkedStateCumulativeOperator.lean` : énergie centrée en forme d'état marqué et opérateur cumulatif : centeredMeanEnergy = énergie pondérée de l'état
  marqué + double produit avec la dérive + énergie de dérive (identité exacte) ; identité de Fubini/Abel générique ; énergie de ligne active = terme constant + OPÉRATEUR CUMULATIF
  linéaire (noyau de queue positif explicite) appliqué aux incréments + reste quadratique : NI uniformément borné NI coercif (identité seulement, aucune majoration) ; support diagonal :
  poids de cellule nul au-delà de la diagonale (inconditionnel) ; restriction diagonale globale ; Chasles décalé ; critère EXACT de positivité du poids avec porte de non-dégénérescence
  de ligne W(i)<W(i+1) (l'ancienne cible sans cette porte est FAUSSE : cible corrigée) : poids>0 ⟺ quatre conditions (tautologie, sortie, entrée, porte).
  ROW_POSITIVE_SUPPORT_INTERVAL_PROVED reste false (bord gauche du support actif non clos). Zéro sorry/axiome déclaré.
- `R/RhGapCriterion/Round26FHCentralPrimePivotCarrier.lean` : Tour 10EF / 26-FH : lit le bloc canonique [p₂,p₃,p₄]=[5,7,11] par son CENTRE 7 (au lieu de ses bords 5 et 11). Aucun
  théorème n'a RH pour conclusion. COMPILÉ : le centre est l'UNIQUE premier strictement entre p_n et p_{n+2} (central_prime_unique) donc déterminé par le RANG, pas par une moyenne
  (canonical_center_not_arithmetic : (5+11)/2=8≠7 ; canonical_center_not_logarithmic : 7²=49≠55=5·11) ; signes σ=[−1,+1,−1] ; projecteurs source/cible du même sommet :
  target(n)=source(n+1) par rfl ; arêtes incidentes au pivot = τ51 (entrante) et τ15 (sortante) ; mot de support d'étage impair = [0,1,0] (seul le pivot porte les étages impairs) ⟺
  σ=[−1,+1,−1] ⟺ paire [τ51,τ15] ; factorisation spectrale d'incidence centrale : q_n·κ_n = q_{n+1} = q_{n+2}/κ_{n+1} (centralPivotIncidenceFactorization), version membre-sensible
  portant la source vrai-zéro ; produit des cocycles d'arête κ_nκ_{n+1} ne lit que les deux BORDS (q(p_{n+2}/p_n)), le rapport κ_n/κ_{n+1} lit la COURBURE LOGARITHMIQUE du centre
  q(p_{n+1}²/(p_np_{n+2})) de base canonique 49/55 ≠ 1 ; edgeCurvature=1 ⇒ Re ρ=1/2 (edgeCurvature_eq_one_forces_critical : ÉQUIVALENT-À-RH, INTERDIT comme lemme intermédiaire) ;
  coordonnées paire/impaire des deux écarts : gapSym invariant, gapSkew change de signe par renversement ; sur un retour ALTERNANT gapSkew ≡ −σ_n (mod 3) ≠ 0 et les deux écarts ne sont
  JAMAIS égaux (alternating_return_gaps_ne : NO-GO MÉTRIQUE ; canonical_block_gaps : g 2=2, g 3=4 : bloc grammaticalement symétrique mais métriquement NON MIROIR) ; sur un retour
  constant gapSkew ≡ 0 (mod 3) ; marque de Chebyshev centrée = 0 (retour constant) ou 3 (alternant), et (marque, σ pivot) séparent les 4 motifs de retour ; RÉPONSE : les deux incidences
  τ51 et τ15 du sommet p_{n+1} portent EXACTEMENT le même facteur membre-sensible central source·q(p_{n+1}) AVANT tout tsum (twoIncidences_share_central_member_sensitive_factor) ; ce
  qui est perdu = l'INDICE de Dirichlet ; le seul transport qui le répare (centralPivotWeightTransport_forces_edgeCurvature_one) est de FORCE RH. Pertinent (c)/(e) : paire d'écarts
  (g_n, g_{n+1}) discrète = (gapSym, gapSkew) ; centre unique = pivot ; structure alternante imposée par mod 6.
- `R/RhGapCriterion/ZeroReconstructedMetaPattern.lean` : Round 24 (rh_claimed = false) : transport exact du méta-pattern complet depuis les positions et écarts reconstruits des zéros
  (Tour 23 : 𝒵 → Π_𝒵 → π_𝒵 → p_n^𝒵 → g_n^𝒵) vers : relations Transform6 (zero_reconstructed_relations_eq), patterns (objet PatternBlock, zero_reconstructed_pattern_object_eq : égalité
  de structure), familles (classificateur {0,2,4} mod 6), ordre réel (strictement monotone), champs arithmétiques π réel, θ, ψ (zero_reconstructed_density_fields_eq), innovation de gap
  exacte g_n − log p_n (zero_reconstructed_gap_innovation_eq), modes T/B/O, partition d'énergie. THÉORÈME UNIVERSEL (correctif) : toute construction déterministe F des suites
  reconstruites (positions, écarts, éventuellement comptage) coïncide avec la même sur les suites canoniques (zero_reconstructed_any_derived_object_eq ;
  …_any_count_position_gap_object_eq) : transport sans perte de toute définition canonique actuelle ou future. COMPILÉ. Pertinent (c) : sens zéros → écarts premiers (identité exacte),
  pas écarts → zéros.
- `R/RhGapCriterion/Round25G2CNormalizedWindowEnergy.lean` : Round 25-G2C (M.49) (aucun sorry/axiome revendiqué) : énergie de fenêtre R brute rawRWindowEnergy r U = VTkernel aT (e^U) N
  − VTkernel aT (e^U/r) N à l'horizon auto-cohérent N = canonicalTHorizon U (domination vérifiée) ; poids de fenêtre de Gram ≥ 0 (gramWeight = longueur d'intervalle tronquée, monotone
  en X, gramWindowWeight_nonneg), somme ≤ e^U ; énergie = Σ_j poids·R(j+1)² ≥ 0 ; normalisée e^{−2U}·raw ; DICTIONNAIRE D'EXPOSANTS : |R(j+1)| ≤ M e^{βU} sur les indices actifs ⇒
  énergie normalisée ≤ M² e^{(2β−1)U} (normalizedRWindowEnergy_bound_of_power_bound) ; comparaisons AM-GM bilatérales corrigé/fenêtre sans annulation de termes croisés ; énergie de la
  correction de bord de Tchebychev ≤ e^{−U}(2+U)² donc SOUS-EXPONENTIELLE inconditionnelle ; partition de l'énergie par classes de paires de grammaire (instances de
  energy_kernel_class_partition), et la version reconstruite depuis les zéros est EXACTEMENT la canonique. COMPILÉ. Pertinent (c)/(e) : R (somme cumulée des g_n−log p_n) à hauteurs
  premières discrètes, exposant 2β−1 (pilote β) ; sous-exponentialité de l'énergie R = ÉQUIVALENT-À-RH, OUVERT.

## C. Chaîne de Perron / formule explicite (P1–P4.8) et ports analytiques
- `R/RhGapCriterion/ZetaPerronResidueInterface.lean` : Tour 23-B, P3a : interface résidus/pôles simples pour la formule explicite : décomposition partie principale + reste borné de
  −ζ'/ζ aux zéros (−m(ρ)/(s−ρ)+O(1)) et au pôle (1/(s−1)+O(1)) ; méromorphie globale de ζ et −ζ'/ζ ; pôles EXACTEMENT simples en chaque zéro quelle que soit la multiplicité (m passe
  dans le résidu, pas dans l'ordre) ; HasSimplePolesOn sur tout ℂ ; ζ(0)=−1/2 ≠ 0, ζ(−1)=−1/12 ≠ 0, aucun zéro en 0 ni −1 ; intégrande de Perron −(ζ'/ζ)(s)x^s/(s(s+1)) méromorphe, noyau
  analytique et non nul hors {0,−1}. COMPILÉ. Sans hypothèse RH ni zéros simples.
- `R/RhGapCriterion/ZetaPerronLineIdentity.lean` : P3c1 : identité EXACTE sur σ>1, x>1 : (1/2πi)∫_{(σ)} −(ζ'/ζ)(s)x^s/(s(s+1))ds = Σ_{n<x} Λ(n)(1−n/x)
  (verticalIntegral'_eq_smoothedVonMangoldtSum) par échange série-intégrale rigoureux ; valeur du noyau rescalé : 1−1/y (y>1), 0 (y=1 ou y<1) ; noyau K₁=1/(s(s+1)) a intégrale verticale
  nulle. Aucun déplacement de contour, rectangle ni somme sur les zéros. COMPILÉ. La somme von Mangoldt est LISSÉE (poids 1−n/x), jamais ψ brute.
- `R/RhGapCriterion/ZetaSmoothedBoundaryExplicitDecayP4_8.lean` : P4.8 : décroissance explicite des queues verticales droites (borne uniforme de −ζ'/ζ sur la droite droite, noyau de
  Perron ≤ inverse carré, explicitRightVerticalTailDecay → 0, borne scalaire du côté gauche tronqué, existence d'une hauteur admissible avec formule lissée à reste explicite :
  exists_height_smoothed_formula_with_explicit_remainder). COMPILÉ. Ne commence pas le « unsmoothing » de hauteur finie.
- `R/RhGapCriterion/ZetaTrivialZeroSimplicityP4_5.lean` : P4.5 : zéros triviaux −2(n+1) : ζ=0 ; Γℝ⁻¹ a un zéro d'ordre 1 ; completedRiemannZeta analytique non nul en ce point ;
  analyticOrderAt ζ = 1 ; zetaZeroMultiplicity = 1 (simplicité des zéros triviaux). COMPILÉ.
- `R/RhGapCriterion/ZetaHorizontalLogDerivBoundP4_4c.lean` (2078 lignes) : P4.4c : bornes de dérivée logarithmique sur des segments horizontaux admissibles : réarrangement harmonique
  discret, normalisation de grille, existence d'une hauteur avec séparation et somme d'inverses bornée (exists_height_with_separation_and_inverse_sum_bound : pigeonhole sur une grille,
  la hauteur est choisie dans un CONTINUUM/une grille de points et non discrètement liée aux écarts premiers), algèbre de queue de Hadamard, boules finies du diviseur de ξ, borne
  quantitative de ξ'/ξ sur droites horizontales (xi_horizontal_logDeriv_bound_from_quantitative_hadamard), digamma sur la bande de Perron (exists_horizontal_digamma_rpow_bound), passage
  à −ζ'/ζ : exists_perron_height_with_horizontal_negLogDeriv_bound. COMPILÉ. Outil.
- `R/RhGapCriterion/PerronPort/ZetaBounds.lean` (2936 lignes, port PNT+ verbatim, anti-duplication Round 23-B/P3b) : ζ analytique hors de 1 ; résidu de ζ en 1 (riemannZetaResidue) ;
  résidus de ζ'/ζ (riemannZetaLogDerivResidue, …BigO) ; ζ₀ N s (somme partielle + intégrale d'Euler–Maclaurin) holomorphe sur Re s>0, égale ζ ; ZetaBnd_aux1 (bornes de ζ sur bande Re ∈
  (0,2], |t|≥2). COMPILÉ. Outil : bornes de ζ et dérivée log.
- `R/RhGapCriterion/PerronPort/ResidueCalcOnRectangles.lean` (1150 lignes, port PNT+) : intégrales horizontales/verticales/rectangle, séparation de rectangle,
  `RectanglePullToNhdOfPole`, théorème des résidus sur rectangle avec pôle simple (ResidueTheoremOnRectangleWithSimplePole'), HasSimplePolesOn, residue, sumResiduesIn,
  RectangleIntegral' = somme des résidus. COMPILÉ. Outil.
- `R/RhGapCriterion/P4Port/Analysis/SpecialFunctions/Gamma/DigammaSeries.lean` : série du digamma : digamma_eq_tsum (z ∉ −ℕ), continuité/différentiabilité sur Re z>0, borne de
  croissance ‖digamma‖ ≤ log sur bandes verticales (exists_norm_digamma_le_log). COMPILÉ. Outil.
- `R/RhGapCriterion/P4Port/Analysis/Complex/CartanMajorantBound.lean` : comptabilité de Cartan : bornes sur sommes finies du majorant (cartan_majorant_*, cartan_sum_majorant_le,
  cartanProductConstant) pour les estimations de croissance des produits de Hadamard. COMPILÉ. Outil.
- Ports PNT+ (commit 6739793…) de la factorisation de Hadamard, COMPILÉS, outils sans lien direct avec la demande : `P4Port/Analysis/Complex/DivisorQuotientConvergence.lean`
  (convergence des quotients de produits canoniques indexés par le diviseur par (z−z₀)^k ; factorisation locale sur boule épointée, non-annulation du produit complémentaire, bornitude),
  `P4Port/NumberTheory/LSeries/RiemannZetaHadamard.lean` (Λ₀ et ξ de Riemann entières d'ordre ≤1 ; ξ n'a pas de monôme à l'origine ; factorisation canonique de Hadamard de Λ₀ et ξ ;
  sommabilité de Σ 1/|ρ|² sur les zéros de ξ ; formule de log-dérivée de ξ = dérivée de polynôme + série sur les zéros), `P4Port/Analysis/Complex/WeierstrassFactor.lean` (facteurs
  élémentaires E_m(z) = (1−z)exp(Σ z^k/k), ‖E_m−1‖ ≤ 4‖z‖^{m+1} si ‖z‖ ≤ 1/2, minorations log), `P4Port/Analysis/Complex/ExpPoly.lean` (fonction entière sans zéro à croissance
  polynomiale = exp(polynôme) de degré ≤ n), `P4Port/Topology/MetricSpace/Annulus.lean` (annuli en espaces métriques, disjonction sur ordres successeurs),
  `P4Port/NumberTheory/LSeries/RiemannZeta.lean` (API zêta : droites verticales, bornes de puissances premières, produit d'Euler : ‖ζ(σ+it)‖ ≥ produit d'Euler réel, ζ'/ζ en produit).
- `R/RhGapCriterion/P4Port/Analysis/SpecialFunctions/Gamma/IntegralBounds.lean` : port PNT+ : Γ(x) ≤ 1 sur [1,2] (convexité, Γ(1)=Γ(2)=1) ; ‖Γ(z)‖ ≤ Γ(Re z) pour Re z>0 ; ‖Γ(z)‖ ≤ 1
  pour 1 ≤ Re z ≤ 2 ; versions au carré. COMPILÉ. Outil (estimations d'ordre fini de ζ complété).
- `R/RhGapCriterion/ScientificRebuild20260829/MirrorGapEventConstruction.lean` : construit l'événement miroir/premier complet établi indépendamment, SANS l'ancienne identification
  numérique de force RH entre l'écart d'ordonnée réel et un écart premier canonique (l'ancien « terminal record » est abandonné) : tout membre positif genuinement OFF fournit
  canoniquement la donnée d'événement complète `FiberedMirrorGapEntry T ρ` (fiberedMirrorGapEntry_exists : COMPILÉ, hypothèses : ρ ∈ positiveRepresentatives T, Re ρ ≠ 1/2) ; forme
  universelle `fiberedMirrorGapEventRepresentation_proved` (construction sans RH) à partir d'objets déjà prouvés : vrai zéro, miroir, écart ordonné, même événement, contact/tour, von
  Mangoldt. Sert de base aux routes A–D de MirrorGapFourRouteAudit.

## D. PERTINENT POUR LA DEMANDE

Rappel de la demande : la fréquence attendue (hauteur) du signal suivant croît STRICTEMENT à chaque passage ; chaînon manquant : des écarts exacts entre premiers vers les points de
  passage obligés du signal suivant. Verdict global de ce lot (génération antérieure rh_gap_criterion, lecture sémantique, sans build) : AUCUN énoncé de cette génération ne va des
  écarts premiers vers la hauteur du zéro suivant ; la direction compilée est systématiquement zéros → premiers (von Mangoldt) ou « zéro OFF supposé → contradiction ». Les items utiles,
  par axe :

### (a) domination du premier zéro ON / fréquences plus hautes vis-à-vis du reste
- Round26ALSpineRestGrowthReduction (offline_forces_total_plus_rest_exponential_lower_bound, offline_reflected_pair_forces_rest_exponential_growth) : décomposition canal total = mode(ρ)
  + mode(miroir) + REST étiqueté ; un zéro OFF (Re ρ>1/2) domine le reste au taux exact Re ρ − 1/2 seulement SI le canal total est sous-exponentiel (hyp. ouverte de force RH). Pas de
  domination ON : sur la ligne le taux est 0.
- Round26EBTrueZeroLoopPowerBounded / Round26EHUniformCarrierBoundTest : ‖porteur‖ = p_n^{-(β−1/2)} ; borne uniforme ⟺ 1/2 ≤ Re ρ ⟺ RH (face de la clé, ÉQUIVALENT-À-RH, ne doit pas être
  entrée).
- Round26AYReflectedPairMirrorInvariance : toute loi sur la paire est aveugle au côté ; seule une loi de TAILLE en |β−1/2| peut exclure le OFF. Aucune hiérarchie « premier zéro ON >
  fréquences plus hautes » n'est formalisée ; ZetaZeroHeightP4_2Contract / ZetaZeroHeightTruncation donnent seulement finitude et symétrie des zéros de hauteur <T.
- Round26DGTowerPairingInvariance : RÉFUTÉ expérimentalement (p=0,34) qu'il existe une contrainte multiplicative entre hauteurs (γ_k/m ≈ γ_j) : pas de lien dilatation entre fréquences
  hautes et premier zéro.
- Round27LPairwiseHeightFiberRigidity : deux zéros centraux distincts ont des hauteurs distinctes et, dans la liste ordonnée, un écart de hauteur >0 (ordered_central_pair_heightGap_pos)
  : seule monotonie stricte compilée des hauteurs, sous hypothèse « entrées centrales ».

### (b) la lecture de l'écart donne la hauteur seule
- HeightPrimeBetaDeterminacy (trueZero_contactWidth_from_height : largeur logarithmique du contact Δ = mπ/Im ρ ; trueZero_beta_from_height_and_leftContact : β = γ/tan(γ log L)) ;
  TrueZeroTangentContactGeometry (e44Delta_tangentStage, e44RecoveredGamma_tangentStage : une paire de contacts (L,R) de stage m redonne γ = mπ/log(R/L)). C'est LA lecture « un écart
  (en log) donne la hauteur seule », mais l'écart est un écart de CONTACTS tangents (réels, continus), pas un écart premier.
- MasterLeanE58TotalTripleRoute (towerSpan_sub : durée de tour(T1)−durée(T0) = (T1−T0)/π × largeur logarithmique de l'arête première n ; towerSpanDifference_eq_zero_iff ;
  threeZero_twoGap_span_laws) : relie l'écart de hauteur de deux zéros consécutifs à la largeur log d'une arête première : la plus proche des relations « écart de hauteur ↔ écart
  premier », COMPILÉE, mais valable pour tout n (indice premier indépendant de l'indice du zéro).
- Round26ANGrammarRigidityRestoration : sur G^Z la transition ne détermine pas l'écart de hauteur interne et réciproquement (RÉFUTÉ dans les deux sens) ⇒ pas de lecture directe écart
  premier → hauteur par la grammaire des zéros.
- Round26B4OrderedGapPositionInterface, GrammaticalGapKindNaturality, SingletonPassageEncZFactorization, Round27RConsecutiveContactIntervalOverlap
  (vonMangoldt_position_locks_alone_do_not_select_successor), RealObjectsSpine : TROU explicite et répété : aucune correspondance entre l'indice du zéro (écart d'ordonnée) et l'indice
  premier (écart gnat) ; le « successeur » n'est pas sélectionné par les verrous ponctuels.

### (c) identifiabilité d'un signal depuis les seuls écarts premiers (discrets)
- ChebyshevVonMangoldt (VonMangoldtRelationRigidifiesPrimeHistory : une suite de premiers portant les mêmes poids Λ est l'histoire première), VonMangoldtRigidGrammar,
  CoupledRigidGrammar (M^Z=M, primes_determine_zero_source), PrimeDeterminesZetaAndZeros (premiers via produit d'Euler ⇒ ζ ⇒ multiensemble des zéros) : identifiabilité ZÉROS ↔ PREMIERS
  COMPLETS (tous les premiers/tous les zéros), pas depuis des écarts locaux.
- ZeroReconstructedMetaPattern (transport universel de toute construction sur (compte, position, écart)), TransformDecomposition (écart = 6k + résidu mod 6 + cobord),
  Round26DJChi3WalshCompression (grammaire = caractère χ₃ binaire ; cobord télescopique borné par 1 ; autocorrélation adjacente NON contrôlée −0,155·N), Round26CIGrammarQAdapter,
  Round26FHCentralPrimePivotCarrier (centre unique, gapSkew≡−σ mod 3 ; deux écarts alternants jamais égaux), ContactPrimeBlockOverlap / RHV2ForwardPrimeWindow (fenêtre de 3 premiers, 2
  écarts, chevauchement +1 : loi E47 du successeur EXPÉRIMENTALE sur 15 zéros).
- Round26AXCarrierValueFreedom, Round26BBLocalPassageRigidityAudit : toute loi construite sur les étiquettes de colonne (écart, transition, pattern, poids) est « row-blind » : les
  écarts premiers discrets seuls ne portent AUCUNE information sur les valeurs ni sur ρ.
- PreOffTransformedZeroGap : deux échelles premières consécutives (p_n, p_{n+1}) identifient complètement un zéro complexe par les différences de caractères (TGAP_n nul ⟺ ρ=σ) : seule
  rigidité d'identification par couple de premiers consécutifs, mais entre DEUX zéros donnés (il faut connaître χ_ρ).
- Round26B4InnovationEnergy, Round26B4PrimeGapExactMellinFullSandwich, Round25G2CVTkernelGramRepresentation, Round25G2CNormalizedWindowEnergy, Round26M58MarkedStateB4Comparison : le
  signal est identifié aux sommes cumulatives R des g_n − log p_n et à l'énergie Σ poids·R² : seule voie « écarts premiers seuls → niveau énergie » ; sa sous-exponentialité est
  ÉQUIVALENTE-À-RH (reste L²e^{−U} nécessite des écarts premiers de force RH).
- Round26FQSingleLockProducerAudit : l'exposant disponible pour la corrélation adjacente est 1 (il faudrait <1) : AdjacentCorrelationPowerSaving OUVERT.
- TiltDriftLaw : tilt E[g]=log t sur les écarts (hyp. explicite), asymptotique de dérive exige la loi de clusters de Hardy–Littlewood non formalisée (EXTERNAL_INPUT).

### (d) passage ON/OFF : le OFF sert l'écart par β, pas par T
- Mellin-like et tour : ‖porteur(p_n)‖ = p_n^{−(β−1/2)} ; facteur d'échelle 4^{β−1/2} (Round26B4OfflineOrbitMechanismAudit) ; (11/5)^{±(β−1/2)} dans T_ρ
  (Round26ELPrimeHeightCrossOperatorFiber, Round27DLocalizedPartnership operator 01/10) ; module idéal N(p)^{−k(β−1/2)} (Round26DPPoleLocalizationControl, Round26DOSplitInertTowerStep)
  ; blockRadialMetricDefect diag(R^{2d}−1,R^{−2d}−1) (FullyAlignedMetricInertiaReadout) ; contactRatio = exp((β−1/2)π/γ) (Round26DAContactDefectWelding) ; ‖D_ρ(x)‖² = A x^{2β}+B
  x^{2(1−β)}+2Cx et plancher AM-GM atteint (Round26AVReflectedDifferenceClosedForm, Round26BGRealProgressionFloorAudit). Tous lisent le OFF par β via le RAPPORT/ÉCHELLE PREMIER(S),
  jamais par T (la hauteur n'intervient que par une phase commune retirée ou la largeur mπ/γ).
- ZeroRegimeTransitionBeta / ZeroFamilyCompleteProfiles : changement de régime trivial (β<0, γ=0, carte de bord) / non trivial (0<β<1, γ≠0, carte intérieure) ; contact(β) ≠ contact(1−β)
  ssi β≠1/2 (TrueZeroTangentContactGeometry, MasterLeanE58 : OFF déforme les deux contacts mais pas la largeur).
- ZeroSymmetries : miroir 1−conj ρ ; point fixe ⟺ β=1/2 ; quartet de 4 zéros distincts sous OFF.
- Equivalents-RH dans ce registre (à ne PAS prendre comme entrée) : source = reflectedSource ⟺ Re ρ=1/2 (Round26FB) ; T_ρ normal / T_ρ = swap ⟺ Re ρ=1/2 (Round26EL) ; edgeCurvature=1
  (Round26FH) ; CommonFactorWeldAt partout (Round26EU/FB) ; FINAL_SEMANTIC_LOCK, Route A/D (MirrorGapFourRouteAudit), TrueZeroPartneredNaturality (TrueZeroClosure),
  ReflectedChangeFamilyCompatibility (AV/BB), exclusion du bundle relationnel (AQ/AR), ChebyshevExponentFamily (DZ), UniformCarrierBound (EH), SamePassageGrammaticalRelationIsPreserved
  ⟺ RH (audit/RiemannHypothesisProofAxioms).

### (e) croissance stricte de la fréquence attendue
- Seule croissance STRICTE compilée à des échelles premières : Round26AVReflectedDifferenceClosedForm (reflectedDifferenceEventuallyStrictOnPrimes_proved : ‖D_ρ(p_n)‖ strictement
  croissante pour p_n assez grand, SOUS hypothèse OFF) et Round26AVReflectedDifferenceClosedForm/CompleteDiscoverySemanticSpine (eventual_change_columns_are_defective). Elle concerne la
  norme d'une différence de résidus, pas la fréquence attendue du signal suivant, et dépend de β.
- Strictement positif/croissant aussi : écarts premiers gnat n ≥ 1 (PrimeGrammarStrictPositivity, Round26B4OrderedGapPositionInterface), positions p n strictement croissantes
  (VonMangoldtRigid…), hauteurs de zéros centraux distinctes (Round27L), p_{n+1} ≤ 2 p_n (Bertrand, Round26B4PrimeGapExactMellinFullSandwich).
- Monotonie conditionnelle du score de Laguerre premier en n (Round26B4GlobalPrimeLaw* : recursiveLaguerreScore_mono_of_domination ;
  canonicalPrimeLaguerreLimit_nonneg_of_eventual_staircase) : conditionnelle à une inégalité de domination NON prouvée, vérifiée seulement par audit fini.
- Chaînage de pivots successifs (RHV2ForwardPrimeWindow, RHV2ThreeZeroOverlap, ContactPrimeBlockOverlap, Round27R) : rang +1 des cellules de zéros consécutifs, sous
  TwoZeroSuccessorPrimeLaw (EXPÉRIMENTAL E47) + PivotFreePivotUnique : c'est le candidat existant de « le zéro suivant a le premier suivant », non démontré.
- Hauteurs des zéros dans la fibre : Round27ITrueMirrorOrderedFiberBridge (fibre OFF contiguë, écarts nuls) et Round26B4OrderedGapPositionInterface (OFF ⇒ écart de hauteur 0 quelque
  part) : la croissance STRICTE des hauteurs (écarts >0) est exactement l'équivalence constellation_gaps_pos_iff_critical_line ⟺ RH (cité ; face de la clé).

## E. CONTRADICTIONS / TROUS

1. Axiome interne : `ScientificRebuild20260828/ConstraintRegistry99.lean` prouve `allConstraints_length`, `allConstraints_nodup` et la couverture de phase par `native_decide` (lignes
  49, 50, 185) ⇒ axiome Lean.ofReduceBool, en contradiction avec sa propre contrainte C97 (axiomes autorisés : propext, Classical.choice, Quot.sound) ; MasterLeanE58 ré-expose ces 99
  contraintes (master_has_exactly_99_*). Seul le compilateur (`#print axioms`) tranche.
2. Prémisse fausse : `chebyshevHalf_forces_critical_line` (Tour 10DB) a une prémisse FAUSSE (Littlewood : ψ−x = Ω±(√x log log log x)) ; Round26DZ la déclare vide ; or Round26DX
  (`chebyshev_delivers_the_single_lock`, `chebyshev_delivers_partial_isometry`) utilise encore `ChebyshevErrorExponent (1/2)` : théorèmes compilés mais VIDES. Forme correcte :
  ChebyshevExponentFamily (∀θ>1/2).
3. Énoncés retirés : Round26AQ (ancien `sorry` dans full_coupled_rigidity_excludes_offline, présentation « unique arête terminale ») ; Round26FB (FIRST_EXACT_MISSING_THEOREM du Tour
  10EA = prouvé VIDE ; classification « dernier verrou » de SeamRestDoesNotAbsorbPair retirée dans SingletonPassageEncZFactorization) ; MasterLeanE58 (ContactDeterminesCanonicalEvent,
  ThreeZeroContactRaccordLaw, MiddleMemberOff, prédicats de préparation terminale retirés comme erronés) ; Round26EA (cible trop riche, gardé historique) ; Round25M52 (cible ψ-erreur ↔
  ζ'/ζ NON atteinte, aveu explicite) ; Round26B4OfflineOrbitMechanismAudit (round26_grammar_spectral_scale_rigidity n'aboutit pas) ; Round26DG (hypothèse de contrainte multiplicative
  sur les hauteurs RÉFUTÉE, p=0,34).
4. Équivalences-RH déguisées en jalons : `FINAL_SEMANTIC_LOCK` (Audit, RealObjectsSpine, MirrorGapFourRouteAudit), `SamePassageGrammaticalRelationIsPreserved ⟺ RH`
  (audit/RiemannHypothesisProofAxioms), `ReflectedChangeFamilyCompatibility ⟺ RH` (AV, BB), `TrueZeroLoopPowerBounded ⟺ RH` (EB), `UniformCarrierBound ⟺ RH` (EH), trois formes du verrou
  unique ⟺ Re ρ=1/2 (DX), `CommonFactorWeld` partout ⟺ RH (EU, FB), `Round26AQ` exclusion du bundle ⟺ exclusion OFF, `relational_bundle_no_strength_gain` (AR). Conséquence : « 32/32 »,
  « bundle relationnel », « Core » n'ajoutent aucune force (core_alone_cannot_close, EZ).
5. Terminal conditionnel sans producteur : audit/RiemannHypothesisProofAxioms : `…_proved_of_samePassageComposition` (« Codex doit construire le producteur puis exposer le terminal sans
  argument ») ; RHV2OffContradiction : « V2 s'arrête à S29 ; aucune prémisse RH-équivalente admise pour fabriquer S81 » ; RHV2CanonicalPrimeCell : S29 (compte local exact 3 de la
  cellule issue du contact) non énoncé car non dérivé.
6. Trou central répété (indice zéro ≠ indice premier) : Round26B4OrderedGapPositionInterface, GrammaticalGapKindNaturality (GapKindNaturalityAt ⟺ écart d'ordonnée ≠ 0, face RH),
  RealObjectsSpine, SingletonPassageEncZFactorization (LOCAL_GZ_PASSAGE_ENCODED_INTO_ENCZ_CELL = false ; la colonne stockée n'est pas prouvée être le premier pointé par le contact),
  Round27RConsecutiveContactIntervalOverlap (verrous ponctuels ne choisissent pas le successeur), Round26ANGrammarRigidityRestoration (G^Z : transition et écart interne indépendants
  dans les deux sens), ZeroSourceFidelityAudit (canal non injectif ; constellation aveugle à la multiplicité). Contraste : contacts/hauteur ↔ β sont rigides (HeightPrimeBetaDeterminacy,
  TrueZeroTangentContactGeometry) mais jamais reliés à un indice premier : `SameEventLocalizationLaw` (C74/C75/C98, ConstraintRegistry99) = cible OUVERTE.
7. Contraintes de design contradictoires à surveiller : C56–C58 interdisent tout sélecteur hauteur→premier, branche ou placement gauche synthétique, alors que la demande actuelle
  cherche précisément un lien écart premier → hauteur/point de passage ; C94 interdit au constructeur de localisation de lire Re ρ ou β en amont (donc le OFF ne peut pas guider
  l'identification).
8. Prémisses ouvertes de force RH dans les critères suffisants : ZeroSideChannelSubexponential + ReflectedPairRestSubexponential (AL), Subexponential de l'énergie R et d'innovation
  (B4InnovationTerminalPremise, B4InnovationEnergy : flags GRAMMAR_INNOVATION_ENERGY_SUBEXPONENTIAL_PROVED = false), PrimeGapExactMellinSubexponential (FullSandwich),
  MellinRightZeroExclusion + hforce (Mellin, theoremF/G), AdjacentCorrelationPowerSaving (FQ), WindowRemainderNonCancellation hnoncancel + hWT (Offline*Contract),
  RestPsiImaginaryRigidity (AX), ReflectedPairPsiSizeLaw (AY), pont borne de degré A/G par densité première décroissante (XiAGBudgetAndDensityBridge),
  PrimeLaguerreBaseFourEventually/StepEventually/domination (B4GlobalPrimeLaw*), asymptotique Hardy–Littlewood du tilt (TiltDriftLaw), borne arithmétique asymptotique sur l'énergie de
  D₄ (ScaleDifference), L ≲ e^{U/2+ε} (écarts premiers de force RH, M58B4Comparison).
9. Statut experimental à ne pas confondre avec compilé : loi E47 du successeur (15 zéros) ; audit fini exhaustif de la domination de Laguerre (N≥2) ; 17 258 classes d'énergie
  (reconstruction 6,17e-12) ; autocorrélation adjacente χ₃ Σ=−23084/148930 ; x*<2 (E034 bloc B) ; E033 bloc 2 invalidée, remplacée par E034 bloc A ; vérification Littlewood invisible
  jusqu'à 2·10⁶ (S3 de DZ).
10. Rappel de méthode : aucun build n'a été lancé (lecture seule) ; les statuts COMPILÉ sont ceux déclarés dans les fichiers (absence visible de `sorry`/`admit`/`axiom` hors le
  `native_decide` de ConstraintRegistry99 ; les mentions « zéro sorry » dans les docstrings sont de la prose). Un grep des 149 fichiers n'a trouvé aucun `sorry`/`admit`/`axiom` hors
  commentaires, uniquement `native_decide` dans ConstraintRegistry99.
11. Extraction : pour les gros fichiers (ZetaBounds, ResidueCalcOnRectangles, ZetaHorizontalLogDerivBoundP4_4c, ports Hadamard) seuls les docstrings et noms/énoncés de théorèmes ont été
  lus (conformément à la consigne) ; les corps de preuve n'ont pas été parcourus.

FICHIERS_LUS: 149/149

