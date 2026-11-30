# Tour 10CX — Matrice des objets communs premiers ↔ zéros

Date : 2026-08-14. Base : `main@6d81f2bc`.
Méthode : inventaire factuel exécuté par Sonnet sur les 278 modules Lean ; classification par Opus.

Règle de lecture : `EXACT_COMMON_OBJECT = true` signifie **une seule définition Lean**, atteinte
par deux dérivations. `SAME_OBJECT_PROVED = true` exige un théorème compilé d'égalité.

---

## X1 — `smoothedVonMangoldtSum` / formule explicite lissée  ★ objet commun le plus fort

```text
OBJECT                      smoothedVonMangoldtSum x = ∑_{n<x} Λ(n)(1 - n/x)
                            ZetaPerronLineIdentity.lean:39
PRIME_SIDE_CONSTRUCTION     somme finie sur les entiers, coefficients Λ(n) — AUCUN zéro
ZERO_SIDE_CONSTRUCTION      x/2 + (-logDeriv ζ 0) + logDeriv ζ (-1)·x⁻¹
                            + ∑' trivialZeroResidueTerm + ∑'_ρ nontrivialZeroResidueTerm x ρ
PRIME_SIDE_THEOREM          définition (rfl)
ZERO_SIDE_THEOREM           smoothed_riemann_explicit_formula
                            ZetaSmoothedExplicitFormulaP4_6.lean:217
                            hypothèse UNIQUE : 1 < x.  INCONDITIONNEL.
EXACT_COMMON_OBJECT         true
SAME_OBJECT_PROVED          true
USES_MZ_TRANSPORT           false   (résidus de Perron, pas de reconstruction M^Z)
INFORMATION_FROM_PRIME      la suite Λ entière, donc toute la grammaire mod 6
INFORMATION_FROM_ZERO       multiset complet des zéros avec multiplicité
DEPENDS_ON_GAMMA            oui, via x^ρ (phase)
DEPENDS_ON_D                oui, via |x^ρ| = x^(1/2+d)
DEPENDS_ON_M                non (m=1 ; les puissances premières sont dans Λ)
INDEPENDENT_CONSTRAINTS     NON — une seule équation. Voir §Verdict.
CLASSIFICATION              IDENTITY_LEMMA (exact, inconditionnel, non terminal)
POTENTIAL_TO_CONSTRAIN_D    seulement via une INÉGALITÉ de taille sur le membre premier
```

## X2 — `primeGrammarChannelContinuation` / `-ζ'/ζ`

```text
OBJECT                      -logDeriv ζ s - s·primePowerCorrectionMellin s
                            Round26CPPrimeChannelPoleIsolation.lean:31
PRIME_SIDE_CONSTRUCTION     ∑_τ grammarSectorPrimeDirichlet τ s   (Re s > 1)
ZERO_SIDE_CONSTRUCTION      pôle simple d'ordre -1 en chaque zéro de ζ
PRIME_SIDE_THEOREM          primeGrammarChannelContinuation_eq_fourGrammarSectors
                            Round26CUPrimeChannelCompletion.lean:43   (hyp : 1 < s.re)
ZERO_SIDE_THEOREM           meromorphicOrderAt_primeGrammarChannelContinuation_zero
                            Round26CPPrimeChannelPoleIsolation.lean:66  (hyp : ζ ρ = 0, 1/2 < ρ.re)
EXACT_COMMON_OBJECT         true
SAME_OBJECT_PROVED          true
USES_MZ_TRANSPORT           false
DEPENDS_ON_D                côté zéro seulement, et E4a prouve que ce côté est AVEUGLE à d
INDEPENDENT_CONSTRAINTS     NON — les deux dérivations vivent sur des domaines DISJOINTS
                            (Re s > 1 pour la grammaire, 0 < Re s < 1 pour les zéros)
CLASSIFICATION              IDENTITY_LEMMA + TRANSPORT_LEMMA
POTENTIAL_TO_CONSTRAIN_D    nul en l'état : E4a (Round26DP) réfute la localisation de pôle
                            comme cause terminale sur toute la classe
```

## X3 — `thetaMellin` / canal θ

```text
OBJECT                      thetaMellin s = ∫_{Ioi 1} θ(x)·x^(-s-1)      Round26CSThetaMellinBridge.lean:22
PRIME_SIDE_THEOREM          thetaMellin_eq_primeDirichlet  (:26, hyp 1 < s.re)
                            thetaMellin s = (∑' n, primeDirichletWeight s n)/s
ZERO_SIDE_THEOREM           ABSENT — aucune représentation de thetaMellin par somme sur les zéros
EXACT_COMMON_OBJECT         false (prime-side seulement)
CLASSIFICATION              IDENTITY_LEMMA côté premier
NOTE DE FIDÉLITÉ DOC        CLAUDE.md déclare THETA_MELLIN_EQ_PRIME_DIRICHLET = false.
                            C'est PÉRIMÉ : le théorème compile (CR fournit la sommabilité L1
                            summable_integral_norm_primeThetaMellinValueTerm que CLAUDE.md
                            annonce encore comme manquante). À corriger.
```

## X4 — `towerCharacter` q = P^(-(ρ-1/2))

```text
OBJECT                      Round26DHTowerSpectralCharacter.lean:59
NATURE                      ce n'est PAS un objet calculé deux fois : c'est un APPARIEMENT
                            (base première P, zéro ρ) -> ℂ.  Un appariement fournit une
                            seule équation par couple, jamais deux lois indépendantes.
PRIME_SIDE_ENTRY            P = p n, idealNorm n, p n / p m
ZERO_SIDE_ENTRY             ρ
SOUDURE COMPILÉE            primeDirichletWeight_eq_vonMangoldt_mul_towerCharacter (DH:198)
DEPENDS_ON_GAMMA            phase = -γ log P
DEPENDS_ON_D                module = P^(-d)
DEPENDS_ON_M                ||q^m|| = P^(-md) — amplification, pas information nouvelle
CLASSIFICATION              DETECTOR_EQUIVALENCE (norm_towerCharacter_eq_one_iff, DH:103)
POTENTIAL_TO_CONSTRAIN_D    nul seul : l'équivalence encode d, elle ne le réduit pas
```

## X5 — `twistedTowerCharacter` Q n ρ = χ₃(p n)·q(p n, ρ)

```text
OBJECT                      Round26DNTwistedTowerCocycle.lean:98
PRIME_SIDE                  χ₃ / sigma / cross / cobord
ZERO_SIDE                   ρ (même appariement que X4)
LOIS COMPILÉES              cocycle adjacent (:132), télescopage de bloc (:157),
                            réflexion (:217), déformation radiale (:293)
INDEPENDENT_CONSTRAINTS     NON — le télescopage montre que le bloc ne retient QUE ses deux
                            bouts ; radialDeform agit par un scalaire réel > 0
CLASSIFICATION              TRANSPORT_LEMMA + EXACT_NO_GO (radiallyBlindObservable, DN:366)
```

## X6 — `idealNorm` / degré résiduel f

```text
OBJECT                      idealNorm n = (p n)^(residueDegree n)   Round26DPPoleLocalizationControl.lean:141
PRIME_SIDE                  residueDegree_determined_by_grammar (:182) — la grammaire fixe f
ZERO_SIDE                   aucun ; f ne dépend pas de ρ
EFFET                       surviving_floor_eq_tower_over_idealNorm (:158) : q^(f·k) = q_N^k
CLASSIFICATION              TRANSPORT_LEMMA — normalisation du SUPPORT, pas du rayon
RÉPONSE Q13                 idealNorm ne détruit pas une indépendance : il n'y en avait pas.
                            Il rend les grilles scindée/inerte identiques en coordonnée N(p).
```

## X7 — canal χ₃ / `sectorChi3Coord` / L(s,χ₃)

```text
OBJECT                      sectorChi3Coord v = v τ11 + v τ15 - v τ51 - v τ55   (DI:59)
PRIME_SIDE_THEOREM          sectorChi3Coord_grammarSectorPrimeDirichlet (DI:140, Re s>1)
                            grammarChi3Coeff_eq_sigma (DI:134)
ZERO_SIDE                   L(s,χ₃) entière (DO:92), équation fonctionnelle même involution
                            s -> 1-s (DO:84), χ₃ primitif conducteur 3 (DO:71)
EXACT_COMMON_OBJECT         partiel : le canal existe des deux côtés, mais aucun théorème ne
                            relie un zéro de ζ à une valeur forcée de L(·,χ₃)
INDEPENDENT_CONSTRAINTS     NON DÉMONTRÉ. ρ zéro de ζ n'impose rien sur L(ρ,χ₃).
CLASSIFICATION              HYPOTHESIS (canal différentiel réel, contrainte conjointe non établie)
RÉPONSE Q12                 pas de seconde contrainte compilée sur le même q au même étage.
```

## X8 — résidus sectoriels (le seul endroit où la grammaire entre DANS la bande)

```text
OBJECT                      vecteur r : Transform6 -> ℂ des résidus des quatre secteurs en ρ
THÉORÈMES                   sector_residue_pinned              (DI:205)
                            sector_residue_one_parameter        (DI:229)
                            sector_residue_cross_eq_two_mul_free(DI:253)
CONTENU EXACT               SI cobord et χ₃ sont réguliers en ρ ET la coordonnée globale vaut -1,
                            ALORS les quatre résidus sont déterminés par UN seul paramètre libre,
                            et ce paramètre est exactement la coordonnée `cross`.
STATUT DES HYPOTHÈSES       la régularité cobord/χ₃ est PORTÉE PAR L'ÉNONCÉ, jamais supposée.
CLASSIFICATION              TARGET_STRENGTH conditionnel / flèche manquante identifiée
POTENTIAL_TO_CONSTRAIN_D    le plus élevé du corpus : c'est le seul objet grammatical dont un
                            théorème parle À l'intérieur de la bande critique.
```

## X9 — `N'(1/2,T)`, `W`, rectangles CN, `zeroGapRigidity`, `reflectConjZero`

```text
CÔTÉ                        purement zéro
CLASSIFICATION              DETECTOR_EQUIVALENCE (nprime_half_eq_zero_iff_bounded_critical_line,
                            all_zeroGapRigidity_iff_global_critical_line, W=0 <-> RH)
POTENTIAL_TO_CONSTRAIN_D    nul comme prémisse ; valides uniquement comme classificateurs aval
```

## X10 — `discreteArgumentLift`, points de Gram

```text
STATUT                      discreteArgumentLift = algèbre ℤ pure (N - n - 1), Round26CH:222
                            Points de Gram analytiques : NOT_FOUND dans le corpus
CLASSIFICATION              non encore un objet zêta ; spécialisation ouverte (= LOCK-H)
```

---

## Verdict de la matrice

```text
COMMON_OBJECTS_FOUND                    10 audités
EXACT_PRIME_ZERO_COMMON_OBJECT_FOUND    true   (X1 formule explicite, X2 canal premier)
SAME_OBJECT_PROVED                      true pour X1 et X2
TWO_INDEPENDENT_LAWS_ON_SAME_OBJECT     false pour les 10
```

La raison structurelle est unique et vaut pour toute la matrice :

```text
la donnée côté premiers (Λ, sigma, cross, cobord, les quatre indicateurs, f, N(p))
est une suite FIXE, indépendante de ρ.
Toute transformation T_prime est donc une fonction de s appliquée à cette suite fixe.
Elle ne peut distinguer deux membres de la fibre radiale {1/2 + d + iγ}
qu'en évaluant le prolongement analytique de ζ lui-même.
Un appariement (premier, zéro) donne UNE équation ; deux représentations d'UNE
fonction donnent UNE équation. Jamais deux.
```
