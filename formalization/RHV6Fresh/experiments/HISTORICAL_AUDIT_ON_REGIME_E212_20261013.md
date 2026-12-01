# Audit historique ON — E212 (13 octobre 2026)

## Portée et provenance

Analyse critique fondée sur les modules lus dans main : `RHV6Fresh/Terminal/CountingDeficit.lean`, `SymmetricWinding.lean`, `RegimeWindow.lean` ; les commits historiques retrouvés : E116, PNoRegimeChange, FirstGainPremise, AnchorStructure ; et le compte rendu Fable E208–E211 (HEAD annoncé d4087612). Ce document **n'est pas** un audit exhaustif de toutes les branches, ni une compilation indépendante. Le build annoncé par Fable échoue sur `DemonstrationChain.lean:399`. RH n'est pas démontrée.

## Acquis mathématiques à préserver

1. **CountingDeficit** : `N(T)=N0(T)+2W(T)`, W comptant les zéros à gauche avec multiplicité. D(T)=2W(T) est non décroissant. `N(T)=1` force l'unique zéro ON. La prolongation globale `ΔD=0` est de même portée que RH, non un invariant indépendant.
2. **SymmetricWinding** : pour les termes individuels `uρ(x)=x^ρ/ρ`, l'inclusion `|u_l(x)|≤|u_e(x)|` **pour tout x>0** impose `β_l=β_e` et une relation sur les normes des sources. La loi manquante est l'inclusion elle-même ; elle ne découle pas de la succession de zéros. Vérifier séparément les comparaisons sur x≥1 et x→0+.
3. **RegimeWindow / E158** : cellule à quatre membres, trois passages, deux écarts, trois hauteurs ; les lectures individuelles de la séparation radiale d sont d'ordre d, la somme symétrique est paire en d et commence à l'ordre d². La parité du champ collectif explique l'aveuglement au premier ordre, **pas** une contradiction.
4. **FirstGainPremise / E116** : recherches historiques sur les gains normalisés, les chaînes de Tours, les raccords d'énergie. Auditer leurs hypothèses exactes et les contre-modèles avant réemploi.
5. **E207–E211** : contacts radiaux faiblement sensibles ; parité des fibres ; ancre et premiers zéros ON ; aucune induction indépendante établie. Les observations sur 299 passages ne prouvent pas une loi globale.

## Points critiques à auditer dans Fable E208–E211

**A. Équivalence litigieuse** : Fable écrit `β_l=1/2 ↔ ΔD(T_e,T_l)=0 ↔ lowFiberCount(T_l)=0`. Si plusieurs zéros distincts coexistent à la hauteur T_l, un membre l ON n'implique pas que la fibre entière soit ON. Examiner la définition de `TZeroPassage`, `PZeroMemberPrecedes`, le classement à hauteur égale, l'hypothèse `hHist` et le rôle du membre l. Construire un modèle fini avec une fibre mixte (un ON et une paire miroir OFF) ; vérifier si le système de passages l'admet, et si son exclusion repose sur une propriété prouvée de ζ ou sur une définition du modèle.

**B. Ancre** : distinguer `N=1 ⇒ N0=1` (preuve de parité) et `N=1` aux premières hauteurs (certification analytique externe). Ne jamais prétendre qu'un certificat externe est prouvé par Lean s'il n'est pas internalisé.

**C. Sauts et simplicité** : `ΔN<2` exclut une paire OFF mais requiert une borne sur le saut total ; si exigée partout elle peut être plus forte que RH. Tester les multiplicités sans hypothèse de simplicité.

**D. Comparaison des Tours** : tester sur tout x>0 versus x≥1, terme individuel versus champ collectif, et comparer l'exposant radial sans utiliser β=1/2 dans la prémisse.

**E. Contrôles de calcul** : séparer `N0` avec multiplicité du nombre de changements de signe de Hardy Z ; distinguer résultats certifiés et approximations Odlyzko ; ne pas extrapoler des bornes de S(T) observées.

## Programme E212–E215

**E212 : audit archéologique reproductible.** Parcourir toutes branches et historiques, `git log --all`, `git log -S`, `git grep` sur commits pertinents ; relever pour chaque lemme source, SHA, hypothèses, contre-modèles, dépendances et statut. Refaire les builds sur des worktrees isolés sans altérer main.

**E213 : fibre mixte et premier défaut.** Construire des modèles finis de fibres avec multiplicité, miroir et classement lexicographique. Tenter de réfuter les équivalences locales alléguées en l'absence d'unicité de fibre. Faire échouer volontairement des sondes Lean **hors build principal** sur l'implication `arrival_ON ⇒ whole_fiber_ON` ; fournir le contexte exact du but et les hypothèses additionnelles minimales.

**E214 : transport global des Tours.** Auditer et reproduire `whole_tower_inside_iff`. Tester si un théorème existant établit l'inclusion sur tout x>0 depuis la succession analytique authentique ; sinon exposer le but Lean. Contraster avec la formule explicite collective sans remplacer une somme par un terme individuel ni lisser les signaux.

**E215 : raccord comptage / géométrie / énergie.** Sur une fenêtre E158, calculer exactement les lectures de chaque membre, les écarts premiers, la charge linéaire et le terme collectif pair. Tester les identités symboliques et numériques ponctuelles (pas de moyennes masquant le signe), puis demander à Lean une loi de transport indépendante. Les tests de modèles doivent distinguer les identités universelles des hypothèses spécifiques à ζ.

## Critère de découverte

Une propriété P n'est candidate que si (i) elle est énoncée sans conclure ou supposer `β_l=1/2`, `ΔD=0` ou l'absence OFF ; (ii) une preuve indépendante à partir de ζ, de la formule fonctionnelle, du principe de l'argument ou de la formule explicite est disponible ; (iii) Lean prouve `P + historique ON ⇒ prochain ON` ; (iv) aucune hypothèse de fibre unique, de simplicité ou d'inclusion globale n'est cachée. Sinon documenter le premier but non résolu et le contre-modèle.

## Verdict provisoire

La parité explique l'ancrage lorsque N=1 ; l'inclusion globale imposerait la conservation de β si elle était démontrée ; la parité en d des paires miroir explique l'insensibilité collective au premier ordre. Aucune de ces trois propriétés, isolée, ne démontre la permanence ON. La première priorité est d'auditer l'équivalence locale de Fable sous coexistence à même hauteur, avant d'ajouter de nouvelles hypothèses au théorème terminal.

---

## Enrichissement E212–E217 (13 octobre 2026, après exécution)

Ce qui précède est conservé tel quel. Résultats retrouvés ou établis, avec leurs porteurs :

**Audit des branches et commits** : `e212_archaeology/E212_archeologie_historique.md` (42 entrées, 4688 commits, 22 branches, SHA
d'origine et de retrait, hypothèses et conclusions exactes, statut, contre-modèles, raison de l'abandon, présence dans HEAD) ;
`e212_archaeology/E212_matrice_fidelite.md` (13 points : objets = vrais zéros, RH de Mathlib, multiplicités, miroir ≠ conjugaison,
ordre lexicographique, Tours, κ et m, premiers, champ collectif, domaines des formules explicites, canaux π/ψ ; aucune infidélité,
réserves nommées). Aucun commit ne contient une loi de persistance ON sans hypothèse équivalente à RH. Statut : PARTIEL (pas de
recompilation en worktree).

**A. Équivalence litigieuse — tranchée.** La fibre mixte est ADMISE par les définitions ; elle n'est pas exclue, elle est CLASSÉE :
l'arrivée d'un passage qui monte est le membre de partie réelle minimale de sa fibre (`arrival_radial_le_fiber`), donc le membre bas
d'une fibre mixte (`mixed_fiber_arrival_low`). D'où, sans historique ON : arrivée ON ⟺ fibre entière ON ⟺ aucun hors ligne dans
`]T_e, T_l]` ⟺ `ΔD = 0` (`arrival_fiber_interval_equivalent`). « Un membre ON fixe sa fibre » est faux pour un membre qui n'est pas une
arrivée (E213, sonde C′). L'exclusion repose sur le classement (convention d'énumération fidèle), non sur une propriété de ζ.

**B. Ancre.** `N(15) = 1`, `N(22) = 2`, `N(28) = 3` sont vérifiés par le noyau dans `DemonstrationChain.lean`, module qui échoue plus
loin : pas d'`.olean`, non importables. `N = 1 ⟹ N₀ = 1` par parité ; coupures 14, 17, 23 : certificat externe E176 seulement.

**C. Sauts et simplicité.** Confirmé : le pas `ΔN < 2` exige la simplicité ; ON double et paire OFF ont le même `ΔN = 2` (E213 B, C).

**D. Comparaison des Tours — tranchée par domaine.** `x ≥ 1` ⟺ support (pour une arrivée `β ≤ 1/2`) ; `0 < x ≤ 1` ⟺ arrivée ON ∧
support ; premiers : la seule abscisse 2 (`passage_inclusion_split`, `inside_primes_iff_at_two`, E214). L'inclusion globale manquante est
entièrement dans la zone sans premier.

**Énergie (E116) — tranchée.** Les deux égalités de normes historiquement manquantes sont FAUSSES sur tout passage qui monte, ON
compris (`raccord_norm_equalities_false_of_vertical`) ; la forme correcte (égalité des rapports) ⟺ même partie réelle, même obligation
que l'inclusion entière (E216).

**E158.** Identités exactes vérifiées passage par passage, valeurs signées ; aucune contrainte nouvelle sur `d` (E215, sonde E).

**Verdict après exécution.** FABLE_EQUIVALENCE_AUDITED = PASS ; MIXED_FIBER_MODEL = ACCEPTED ; aucune propriété indépendante trouvée ;
toutes les pistes se rabattent sur « aucun zéro de partie réelle `< 1/2` à la hauteur d'arrivée » ; quantifiée, ⟺ RH. Rapport :
`e212_e217_rapport_mathematique.md`.

## Enrichissement E218–E223 (2026-10-13) : compatibilité globale avec tous les écarts premiers

Les conclusions antérieures, y compris négatives, sont conservées. Mission « loi de compatibilité globale des zéros avec tous les
écarts des nombres premiers » ; rapport : `e218_e223_rapport_mathematique.md`.

- **Signature sur les écarts (E219, Lean `Terminal/GlobalGapSignature.lean`, 16 théorèmes).**
  - Variation de la Tour d'un zéro sur un écart : `(p_{n+1}^ρ − p_n^ρ)/ρ = ∫ t^{ρ−1}`.
  - Elle n'est jamais nulle et elle est bornée par `(b^β − a^β)/β`.
  - Sa somme sur tous les écarts télescope.
  - Tout cela vaut pour toute partie réelle `> 0` (`gap_signature_constraint_vacuous`) : aucun écart, aucune famille, aucun
    pattern ni méta-pattern ne contraint `β`.
  - Le décalage radial repondère chaque écart par `t^d`.
- **Domination et croisement (E218).**
  - Hiérarchie ON : identité, sur 4999 passages.
  - Un membre hypothétique `1/2 + d` croise toute Tour ON au-delà de `(‖ρ_w‖/‖ρ_z‖)^{1/d}`. Son miroir croise en deçà d'un
    seuil `< 1`, dans la zone sans premier (`mirror_pair_crossing_profile`).
  - Contre la première Tour, l'horizon ne croît que comme `log(T/T₁)/d`. Contre la Tour ON précédente, il tend vers 1.
- **Canal de comptage par écart (E220).**
  - Identité `ΔR = Σ Δb + ΔC_m` vérifiée.
  - Aucun zéro isolé ne porte l'incrément d'un écart (corrélation `≤ 0,03`). Seule la somme collective le fait (0,74 à 5000
    zéros).
- **Compensation (E221).**
  - Défaut paire − double d'ordre `d²`.
  - Compensation libre sur fenêtre : non transportée pour une insertion, presque totale pour un remplacement à même hauteur.
  - H1 n'est démontré que relativement à la famille authentique (unicité de la limite). H2 n'est pas exclu sur une fenêtre finie.
- **Extraction (E222).** La transformée en `log x` identifie `(β, T)` ; elle ne borne rien.
- **Sondes Lean (E223).** Hors build ; buts résiduels `β ≤ 1/2` ∧ support, `β = 1/2`, `False`, `β = 1/2`.

**Verdict.**
- GLOBAL_COMPATIBILITY_PROPERTY : aucune propriété contraignante.
- La seule forme suffisante identifiée est une borne du complément collectif d'exposant `< 1/2 + d`, c'est-à-dire une bande sans
  zéro, ⟺ RH une fois quantifiée.
- PROPERTY_INDEPENDENT_OF_RH = FALSE ; RH_FOUND = FALSE.

## Enrichissement E224–E230 (2026-10-13) : stabilité harmonique, structure de ξ et fermeture du but `:399`

Les conclusions antérieures, y compris négatives, sont conservées. Mission « fermeture expérimentale du but Lean 399 par
stabilité harmonique, structure analytique de ξ et contre-modèles » ; rapport : `e224_e230_rapport_mathematique.md` ; diagnostic :
`e224_e230_compiler_diagnostic.md`.

- **But compris.** Le but `radialFactor = 1` est posé sous `hBelow` contre `hLambda : 1 < radialFactor` : il équivaut à `False`.
  Les variantes radiale, position et fibre sont reproduites et reliées par des théorèmes fermés ; le témoin `hMissing` ferme la
  conclusion. Blocage mathématique, pas d'erreur d'implémentation.
- **Modèle harmonique (Lean `Terminal/HarmonicRestoringLaw.lean`, 23 théorèmes).** En `t = log x`, chaque Tour est un mode
  `e^{dt}e^{iTt}` : oscillation pure (ON), amplifiée ou amortie ; équation et énergie `(T²/2)e^{2dt}` vraies pour toute `β` ;
  énergie stationnaire ⟺ mode borné ⟺ `radialFactor = 1` (caractérisations).
- **Énergie arithmétique (E224).** Stationnaire dans ζ aux cinq premières fréquences ; dans `W_δ` elle croît avec la pente de la
  PAIRE, `δ⟨tanh δu⟩` : le signal arithmétique ne voit jamais un mode amplifié isolé, toujours la paire `cosh`, paire en `d`.
- **Paire miroir (E225).** Croissance `cosh` des deux côtés de `x = 1`, terme croisé constant positif ; compensation locale d'un
  remplacement, aucune d'une insertion (séparation des fréquences).
- **Noyau de Ξ (E226).** Positif, pair, décroissant ; trois noyaux ayant ces propriétés ont des zéros non réels (dont `K_δ` du monde
  `W_δ`) ; l'hyperbolicité de Jensen ⟺ RH.
- **Restauration (E227).** `∂_d log|ξ| = Re ξ'/ξ = Σ (σ − β)/|s − ρ|²` ; sa positivité sur `Re s > 1/2` ⟺ RH (Lagarias) ;
  `Λ(s − δ)Λ(s + δ)` a la même équation fonctionnelle et une force négative sous ses zéros.
- **Modes (E228).** Seule l'autoadjonction exclut les modes instables ; aucun opérateur défini sans les zéros.
- **Écarts (E229).** La réponse d'un mode sur chaque écart lit `d` exactement (pentes 0, ±0,1) ; détecteur, pas contrainte.
- **Six sondes (E230).** Chacune laisse exactement le but `:399`.

**Verdict.**
- STRUCTURE_OF_XI_FORCES_D_ZERO : FAUX pour toute structure partagée par `Λ(s − δ)Λ(s + δ)` (équation fonctionnelle, réalité sur la
  ligne, noyau positif et pair, symétrie de l'opérateur compagnon).
- Les formes de restauration connues (Lagarias, Sondow–Dumitrescu, Jensen–Pólya, de Bruijn–Newman `Λ ≤ 0`) sont ⟺ RH.
- RADIAL_CONSERVATION_PROVED = FALSE ; RH_FOUND = FALSE.

## Enrichissement E231–E238 (2026-10-13) : fenêtres finies, battements, grammaire des écarts, non-compensation

Huit fermetures du but `:399` ont été tentées sur la fenêtre `a → e → l → b`, plus la route du produit eulérien.

Lean : `Terminal/TwoGapWindow.lean` (15 théorèmes, 3 objets, fermé). Il établit :
- la déformation additive de la paire `D_d = G_d − G_0`, paire en `d`, de signe opposé à `cos(T log x)` sur chaque segment ;
- `q² ≠ pr` et charge nulle ⟺ `d = 0` ;
- un déterminant de deux écarts impair en `d`, dont la lecture par la formule explicite est aveugle au signe ;
- un battement miroir d'exposant 1 pour toute `d` ;
- la positivité de Gram à poids positifs.

Résultats :
- **E231.** Signe fixé par la phase sur 53 712 segments ; compensation libre. REFUTED.
- **E232.** `L` fixé par les premiers et lu par les corrections ; aucune donnée ne contient `d`. REFUTED.
- **E233.** Dépendance en `d` paire. DIAGNOSTIC.
- **E234.** L'ensemble admissible démontré contient le complément. REFUTED.
- **E235.** Observation de rang 1. DIAGNOSTIC.
- **E236.** Renversement central = caractérisation. CIRCULAR.
- **E237.** Compensation sur fenêtre finie à poids libres, unicité globale ⟹ borne du reste. REFUTED / CIRCULAR.
- **E238.** Détection contre une troncature non certifiée. DIAGNOSTIC.
- **Route eulérienne.** Vraie pour `W_δ`, non transportée dans la bande. REFUTED.

Neuf sondes hors build laissent exactement le but. Contre-modèles CM1–CM9 : `experiments/e231_e238_countermodels.md`.

Obstruction : chaque quantité de fenêtre est soit fixée par les premiers seuls (aveugle à `d`), soit lue par une identité vraie
pour toute `d`, soit confrontée au complément, que l'exposant 1 démontré laisse libre. Aucun invariant indépendant n'a été trouvé.

## Enrichissement E239–E241 (2026-10-13) : courant harmonique, premier zéro, couplage des Tours

Lean : `Terminal/HarmonicCurrentTransport.lean` (18 théorèmes, 5 objets) et `Terminal/HarmonicCrossCurrent.lean` (15 théorèmes,
1 objet), fermés. Ils établissent :
- le courant `J = T e^{2dt}` et le rapport `Q = e^{2(d₂ − d₁)t}` ; B, C, D ⟺ même `d` ;
- un contre-modèle d'enroulement à courant libre (test A) ; le test E est le but réécrit ;
- le courant croisé, le développement collectif, l'aveuglement de la partie croisée miroir (`2T` pour toute `d`) ;
- `Q` = carré du rapport des normes de Tours : le transport du courant est l'égalité d'E216.

Résultats :
- **E239.** Premier zéro fixé par Ξ entière (comptage démontré, changement de signe) ; part dépendante de la fenêtre ; aucun
  invariant transmissible.
- **E240.** Identité du courant PROVED ; transport à deux contacts CIRCULAR.
- **E241.** Courant croisé PROVED ; verrou de phase REFUTED ; verrou d'amplitude CIRCULAR ; 23 théorèmes de couplage
  inventoriés, aucun ne fixe `β_l`.

Trois sondes hors build laissent exactement le but. Contre-modèles CM10–CM13 : `experiments/e239_e241_countermodels.md`.

Obstruction : les modes des zéros sont découplés ; leur seul couplage authentique est la somme de la formule explicite, linéaire,
qui ne fixe que la partie réelle. Toute quantité quadratique (courant, énergie, battement) lit la profondeur sans l'imposer.


## Enrichissement E242 — audit radial total (2026-10-13)

Le coefficient `1/ρ` a été restauré dans toutes les observables analytiques (`Terminal/ExactSignalArchitecture.lean`). Les
expériences historiques E076–E241 sont reclassées (`EXPERIMENTS_RADIAL_CORRECTION_INDEX.md`) : seules E240 (constante du
rapport) et E241 (aveuglement miroir, propre au mode unitaire) sont corrigées. Aucune conclusion de ce document n'est
invalidée. Aucune contrainte indépendante n'apparaît au signal exact.
