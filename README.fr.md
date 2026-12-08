> Version française conservée à titre de référence. The main language of this repository is English: see [README.md](README.md).

# zeta24-lean — formalisation Lean 4 autour de l'hypothèse de Riemann

> **Dépôt public, export daté du 15/11/2026 à historique neuf du dépôt de recherche privé `zeta24-lean` ; sélection documentée dans `PUBLICATION_SCOPE.md`.** Les mentions de « HEAD », de commits et de journaux ci-dessous renvoient à l'historique du dépôt de recherche privé, qui n'est pas reproduit ici (les hachages cités ne se retrouvent donc pas dans `git log` de ce dépôt).

> **État au 15 novembre 2026 (HEAD `4d4114c6`).**
> **Mise à jour du 30 novembre 2026.** La preuve Lean de Levent Alpöge, publiée le 20 novembre, a fait l’objet d’une [vérification indépendante par Lean FRO et Mathlib](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/). Zeta24 explore une voie indépendante par les Tours et les écarts entre nombres premiers. Son théorème terminal reste conditionnel à `ExpectedFrequencyRises`.
>
> **Relecture ciblée.** [Q475 — contrainte arithmétique au premier partagé](https://github.com/csim-cognitive-labs/zeta24-lean-public/issues/3).
>
> **Statut de cet export.** Les résultats ci-dessous décrivent l’état de zeta24 au 15 novembre.
> **Rien n'est admis** : aucune déclaration d'axiome et aucun `sorry` ou `admit` dans les sources Lean du projet (recherche par motif faite le 15/11/2026 dans `formalization/RHV6Fresh/RHV6Fresh` et `formalization/rhv3_lean`, hors `.lake`), et aucune prémisse équivalente à RH n'est utilisée dans un théorème présenté comme inconditionnel.
> **Ce que compile le build.** Build reproduit dans CE dépôt public le 15/11/2026 (dépendance Mathlib épinglée à `51e6992efd06126df61a496bebf8f49482a4e129`, cache Mathlib téléchargé) : `lake update`, `lake exe cache get`, `lake build RHV6Fresh` se terminent par « Build completed successfully (9064 jobs). », `EXIT=0`, de 19:15:15 à 19:49:58 UTC. Journal complet : `formalization/RHV6Fresh/experiments/audit_semantique/build_public_20261115.txt`. **Ce build vert ne démontre pas RH** : le seul théorème qui a RH pour conclusion, `riemannHypothesis_terminal` (`formalization/RHV6Fresh/RHV6Fresh/Terminal/DemonstrationChain.lean`), prend en hypothèse la « montée de la fréquence attendue » (`ExpectedFrequencyRises`), que `expectedFrequencyRises_iff_riemannHypothesis` (même fichier) prouve équivalente à RH. Il est donc conditionnel, et il est déclaré tel. Axiomes relevés par `#print axioms` dans ce dépôt (sortie exacte) : `'RHV6Fresh.riemannHypothesis_terminal' depends on axioms: [propext, Classical.choice, Quot.sound]` et `'RHV6Fresh.expectedFrequencyRises_iff_riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]` : les trois axiomes standard de Lean (extensionnalité des propositions, choix classique, quotients), aucun `sorryAx`.
> **Ce que le build ne compile pas.** Les certificats de rectangles de ζ aux hauteurs 22 et 28 et les contrôles qui en dépendent sont hors de la cible par défaut (cible optionnelle `RHV6FreshCertificates`, non reconstruite dans le journal ci-dessus). Les modules isolés écrits depuis le 29 octobre pour des expériences (par exemple `TentBreakObligation.lean`) ne sont pas importés par la racine `RHV6Fresh.lean` ; ils ont été compilés individuellement, chacun avec ses journaux dans `attempts/` du dossier d'expérience.
> **Écart documentaire à connaître.** `formalization/RHV6Fresh/scripts/status.sh` relit un journal daté du 27 octobre 2026 qui affiche encore un échec ; ce journal est périmé (le but terminal a été transformé le 28 octobre, commit `1c2ef553`). Nous rapportons l'état constaté, pas celui affirmé par ce script.

## 0. Ajouts du 30 novembre et du 1er décembre 2026

- **Tous les TDD et expériences** du dépôt privé qui manquaient sont publiés (`experiments/` complet, anciennes formalisations, `docs/experiments/`). Liste et caviardages : `PUBLICATION_ADDITION_20261201.tsv`. Ces archives contiennent des résultats négatifs et des conclusions rétractées ; les anciennes arborescences n'ont pas été recompilées ; un fichier ajouté contient `sorry` et deux utilisent `native_decide`.
- **Recompilés le 30 novembre** (16 modules, 27 théorèmes, trois axiomes standard) : grammaire des premiers modulo 6, Tours et contacts, relations locales au premier partagé. Détail dans la section 0 de [README.md](README.md).
- **Contrainte au point de rencontre (Q475) : ouverte.** Le lien entre les obligations dérivées de la reconstruction et les prédicats violés par la paire hors ligne n'est pas démontré.
- **Preuve d'Alpöge avec Claude** (20 novembre) : extérieure à ce projet et non incluse. **L'hypothèse de Riemann n'est pas démontrée par ce projet.** Sa version courte a été recompilée chez nous (axiomes standard).
- **Composition dans un seul noyau (1er décembre) : faite.** Paquet `formalization/RHClosure/` (Lean 4.35, copie portée de nos 559 modules). Leur théorème décharge nos 86 énoncés « … ⟺ RH » : 42 sans hypothèse restante, 31 universels dont les conditions font partie de l'énoncé, 11 gardent l'hypothèse d'ancrage du premier zéro, 2 gardent `DemandBoundedAtMeetings`. Trois axiomes standard. Chaque énoncé est une application d'une équivalence en une ligne.
- **Leur méthode sur notre porteur (E482)** : leur plafond et la contraposée de leur critère, sur leur quantité, appliqués au miroir du porteur hors ligne ; aucun porteur hors ligne, sans appeler leur théorème final (contrôle compilé).
- **Leur plafond à nos rencontres (E483)** : leur plafond vaut pour tout `x` assez grand, donc à toute rencontre `M_n = p_{n+1}` de rang assez grand, sans RH ; leur somme a le noyau `x/ν − 1` ; un porteur hors ligne force la somme entière au-dessus du plafond au-delà de son premier partagé. Le plafond, le critère et les poids sont les leurs (`formalization/RHClosure/Bridge/StepE.lean`).
- **La collision sur notre somme (E484)** : le dépassement est à nous, sans la preuve externe, sur notre somme (poids `Λ`, tous les premiers), y compris sur le reste brut à une rencontre brute. Le plafond de notre somme appelle leur théorème final : la collision dit « RH entraîne aucun porteur hors ligne » et n'est pas une preuve nouvelle. Le plafond du reste brut aux rencontres n'est pas démontré (`formalization/RHClosure/Bridge/StepF.lean`).
- **Plafond et dépassement au même point de rencontre (E485)** : sur notre reste brut `ψ(E) − E`, du même côté d'une rencontre brute. Un transfert élémentaire, à nous et sans la preuve externe, donne un plafond brut d'exposant `(1+θ)/2` à partir d'un plafond lissé d'exposant `θ` ; avec leur théorème final, `E^{3/4+ε}` des deux côtés de toute rencontre. La collision n'exclut donc que les porteurs hors ligne dont le miroir est à droite de `3/4` ; entre `1/2` et `3/4` les deux bornes ne se heurtent pas. Le plafond brut d'exposant `1/2 + ε` n'est pas démontré (`formalization/RHClosure/Bridge/StepG.lean`).
- **La collision à la rencontre pour tout porteur (E486)** : la restriction d'E485 est levée. Sans la preuve externe : sommabilité de `m(ρ)‖ρ‖^{−(1+s)}` sur les zéros non triviaux pour tout `s > 0`, et l'énoncé classique « tous les zéros sur la ligne entraînent `|ψ(N) − N| ≤ C N^{1/2+ε}` », tiré de la formule explicite lissée par différence terme à terme sur les zéros, sans formule tronquée. Avec leur théorème final : pour tout porteur hors ligne, une rencontre brute `E` où notre reste brut, du même côté, est à la fois sous `K E^{1/2+ε}` et au-dessus. Le plafond vient de leur théorème ; le contenu logique reste « RH entraîne aucun porteur hors ligne » et l'énoncé classique n'est pas un résultat nouveau. Aucune quantité de Tour n'entre (`formalization/RHClosure/Bridge/StepH.lean` à `StepK.lean`).
- **Leurs fenêtres, à la même taille, ancrées à nos rencontres (E487)** : dans leur code Lean la fenêtre est `u ∈ [t, t²]` en échelle logarithmique, `t = 10⁶ log x` (et non `[Y, Y^{3/2}]`, utilisée en E480 et E481 d'après une rédaction en prose). Avec la rencontre pour échelle de base, `t_n = 10⁶ log M_n` : pour tout rang assez grand et tout `X ∈ [0, e^{t_n}]`, un `u ∈ [t_n, t_n²]` où `R_{N₀}(e^u) − X·R₁(e^u) ≤ e^{−t_n}`, sans hypothèse sur les zéros. Au niveau 1 les poids sont `Λ(ν)(1 − (ν/d))` : notre somme sur tous les premiers moins sa tordue par le symbole de Legendre, non notre somme seule. La fenêtre et le lemme sont les leurs ; le plafond vaut en un point de chaque fenêtre (`formalization/RHClosure/Bridge/StepL.lean`, `StepM.lean`).
- **Une quantité de Tour au premier partagé (E488)** : le terme de la Tour miroir du porteur dans notre somme lissée a pour norme exacte `w·M_n^{1/2+δ}` au premier partagé `M_n`. Sans hypothèse sur les zéros : si la somme est sous `K x^θ` en `x`, le reste de la somme a une norme au moins égale à `w x^{1/2+δ} − K x^θ`. La phase de la Tour miroir est alignée en un point de chaque fenêtre `[t_n, t_n²]`. **Aucune contradiction n'est tirée au premier partagé** : aucune borne supérieure indépendante sur le reste de la somme n'est démontrée, et la question Q475 reste ouverte (`formalization/RHClosure/Bridge/StepN.lean`).
- **Leur argument rejoué aux rencontres (E489)** : leur preuve du plafond est rejouée sur leur somme pondérée et leurs fenêtres, avec nos rencontres `M_n` comme échelles de base, en gardant le témoin de fenêtre : pour tout `n` assez grand il existe `X` et `u ∈ [t_n, t_n²]`, `t_n = 10⁶ log M_n`, avec `W(u) = R_{N₀}(e^u) − X·R₁(e^u) ≤ e^{−t_n}` et, pour le même `u`, `R_{N₀}(M_n) − W(u) + e^{−t_n} ≤ M_n^{8ε−1/2}` : le résultat atteint la valeur en `M_n` lui-même. Notre part : le transfert `R(x) ≤ R(y) + log(y/x)/φ(M)` pour `x ≤ y`. **La contradiction ne se tire pas des seules rencontres** : le critère de Landau demande le plafond à toute échelle assez grande. Une hypothèse supplémentaire qui suffit est `log(M_{n+1}/M_n) ≤ M_{n+1}^{β−1}` (énoncé conditionnel) ; elle n'est pas connue sans hypothèse pour `β` proche de `1/2`. Leur preuve a le plafond à toute échelle et n'en a pas besoin. `New.grh` n'est pas appelé (`formalization/RHClosure/Bridge/StepO.lean`).
- **Convexité de leur somme, interpolation entre rencontres (E490)** : `F(x) = x·R_M(x) + x·log x/φ(M) + c·x = Σ λ(ν)(x/ν − 1)⁺` est convexe ; entre deux points `a < b`, `R(x) ≤ max(R(a), R(b)) + (b−a)²/(8·φ(M)·a²)`. Avec le plafond lu aux seules rencontres, une hypothèse d'écarts `M_{n+1} − M_n ≤ M_n^θ` donne l'absence de zéro à droite de `max(1/2, 2θ − 1)` (énoncé conditionnel) : `θ ≤ 3/4` suffit, au lieu de `θ` proche de `1/2` dans E489. Aucune borne d'écarts de ce type n'est formalisée dans nos dépendances ; leur preuve n'en a pas besoin. `New.grh` n'est pas appelé (`formalization/RHClosure/Bridge/StepP.lean`).
- **L'obligation au raccord (E491)** : pour un entier `p` et `a < p < b`, le terme de `p` laisse une trace exacte dans l'écart de `F` à sa corde : `λ(p)/p · (p−a)(b−p)/(b−a) ≤ [(b−p)F(a) + (p−a)F(b)]/(b−a) − F(p)`. Sous leur plafond, pour tout `n` assez grand, avec `a = M_n`, `p = M_{n+1}`, `b = M_{n+2}` : `p·R(p) + λ(p)/p · (p−a)(b−p)/(b−a) ≤ [(b−p)·a·a^{8ε−1/2} + (p−a)·b·b^{8ε−1/2}]/(b−a) + (b−a)²/(8·φ(M)·a)`, sans hypothèse sur les écarts. Le poids vaut `2 log p` si `p ≡ 1 mod M` et `χ_K(p) = −1`, et `0` si `p ≢ 1 mod M`. Ce sont des conséquences de leur plafond ; la lecture du même écart de corde par les zéros n'est pas faite. `New.grh` n'est pas appelé (`formalization/RHClosure/Bridge/StepQ.lean`).
- **L'écart de corde au premier partagé, écrit exactement (E492)** : avec la tente `K` de sommet `p` sur `[a, b]`, `[(b−p)F(a) + (p−a)F(b)]/(b−a) − F(p) = Σ_{a<ν<b} λ(ν)·K(ν)/ν`, une égalité là où E491 avait une minoration ; chaque entier de l'intervalle reçoit le poids donné par la tente, les termes hors de l'intervalle s'annulent. Pour la quantité de l'obligation : l'écart de corde de `x·R(x)` vaut cette somme moins la densité `1/(φ(M)·t)` contre la même tente. Le même opérateur sur une puissance complexe : l'écart de corde de `x^ρ` vaut `ρ(ρ−1)` fois l'intégrale de `t^{ρ−2}` contre la tente, de norme au plus `a^{Re ρ − 1}` fois le terme principal si `Re ρ ≤ 1` ; ces deux énoncés valent pour tout complexe `ρ` et ne disent rien des zéros à eux seuls. Aucun des huit énoncés n'utilise leur plafond, leur critère de Landau ni leur théorème final (contrôle compilé). **La formule du côté des zéros n'est pas établie** : la formule explicite pour les fonctions L de Dirichlet `L(s, ξ)` et `L(s, ξ·χ_K)` contre la tente, avec multiplicités, convergence et termes correctifs, est le premier lemme manquant (énoncé exact dans `RESULTATS_E492_20261201.md`). Aucune contradiction n'est obtenue au premier partagé. Fichiers `Bridge/StepR.lean`, `StepS.lean`, `StepT.lean`.
- **La somme en tente écrite avec les fonctions L sur une droite verticale (E493)** : transformée de Mellin `K̂` de la tente en forme close, `s(s+1)·K̂(s) = [(b−p)·a^{s+1} + (p−a)·b^{s+1}]/(b−a) − p^{s+1}`, sa décroissance `2·b^{Re s+1}/(‖s‖·‖s+1‖)` et l'inversion de Mellin en chaque point ; la série de Dirichlet des poids, `Σ λ(ν)·ν^{−s} = logDerivMean(s) + s/((s−1)·φ(M))` pour `Re s > 1` (calcul d'orthogonalité repris de leur preuve de `isPolar_primeError`) ; et l'identité exacte, pour `σ > 0` : `Σ_{a<ν<b} λ(ν)·K(ν)/ν = (1/2π)·∫ [logDerivMean(1+σ+iy) + (1+σ+iy)/((σ+iy)·φ(M))]·K̂(σ+iy) dy`. La tente est traitée directement, sans noyau lisse ni passage à la limite. La droite `Re s = 1 + σ` est à droite de la bande critique : **aucun zéro n'apparaît, ce n'est pas la formule explicite.** Il reste à déplacer la droite vers la gauche et à ramasser les résidus aux zéros ; l'énoncé exact de ce pas manquant et la raison du blocage sont dans `RESULTATS_E493_20261201.md`. Aucun énoncé n'utilise leur plafond, leur critère de Landau ni leur théorème final (contrôle compilé). Fichiers `Bridge/StepU.lean`, `StepV.lean`, `StepW.lean`, `StepX1.lean`, `StepX.lean`.
- **La méthode d'Alpöge avec Claude rejouée au premier partagé, maillon par maillon (E494)** : échelle de départ `M_n`, seconde échelle `x₁ = e^u`, `u ∈ [t_n, t_n²]`, `t_n = 10⁶·log M_n`. Sur les mêmes données : la fenêtre `R_{N₀}(x₁) − X·R₁(x₁) ≤ M_n^{−10⁶}`, le reste exact à deux échelles `rem = a·[#épaisses·(R_{N₀}(M_n) − R_{N₀}(x₁)) + #sommets·R₁(x₁)]` et l'inégalité (⋆) `m·rem ≤ (log b)²·budget`. L'assemblage est le nôtre, sur des réels, sans objet du paquet externe, et donne le plafond au raccord `R_{N₀}(M_n) ≤ M_n^{8ε−1/2}`. Les trois maillons qui portent le contenu (reste exact, (⋆), fenêtre) sont les leurs ; ce que nous redémontrons est de l'algèbre et de l'analyse réelle élémentaire. **Ces énoncés ne disent rien sur les zéros** : le lemme de Landau demande le plafond à toute échelle assez grande, et c'est leur plafond global qui porte l'exclusion des zéros.
- **La chaîne d'Alpöge avec Claude dirigée vers l'écart de corde au raccord (E495)** : l'écart de corde exact d'E492 écrit avec les trois restes à deux échelles et les trois valeurs de fenêtre lointaine, `Σ_{a<ν<b} λ(ν)·K(ν)/ν − J/φ(N₀) = [(b−x)·a·(ρ_a + W_a) + (x−a)·b·(ρ_b + W_b)]/(b−a) − x·(ρ_x + W_x)`, égalité valable à toute échelle assez grande ; les inégalités de la chaîne ((⋆), fenêtre) ne valent qu'aux deux points extérieurs. À trois rencontres consécutives, l'écart de corde est encadré : par le bas avec les premiers seuls (terme de coin moins `J/φ`), par le haut avec le plafond aux points extérieurs et le plancher trivial `R(x) ≥ −log x/φ − c` au point médian. **La chaîne ne majore pas l'écart de corde : le chaînon manquant est un plancher de `R` au point médian** (une inégalité (⋆) en sens inverse), que leur preuve ne fournit pas et dont elle n'a pas besoin. Aucun zéro n'apparaît ; le déplacement de contour d'E493 n'est pas engagé.
- **Q475, la chaîne à rebours du théorème terminal jusqu'au raccord sortant (E496)** : l'écart de corde aux trois rencontres consécutives est donné exactement par l'arithmétique, à chaque rang : `D = λ(p)/p·(p−a)(b−p)/(b−a) + Σ_{puissances propres} λ(ν)·K(ν)/ν − J/φ(M)` ; si le poids du premier partagé est nul, il disparaît de la somme. La part de la Tour et de son miroir sur la même quantité est au plus `(a^{β−1} + a^{−β})·J` après normalisation ; aucune contradiction n'en sort. Un premier `d` de la classe qui détecte un zéro donné de `ζ` existe (résultat externe) et dépend du zéro. Un plancher aux extrémités d'un intervalle sans poids et un plafond au milieu borneraient les écarts (conditionnel). Le théorème terminal est fermé par notre assemblage **en dépendant de la preuve externe** ((⋆), reste exact, fenêtre, Landau), sans `New.grh` ni `eventually_primeError_le_rpow` ; le premier partagé n'y joue aucun rôle démontré. **La fermeture indépendante n'est pas obtenue** : il reste un plafond en puissance démontré sans (⋆) ; arguments essayés et raisons du blocage dans `RESULTATS_E496_20261202.md`. Un énoncé retiré après deux essais (poids nul aux carrés). Fichiers `Bridge/StepAC.lean`, `StepAD.lean`, `StepAE.lean`.
- **Le plafond global au rang du raccord sortant (E497)** : un plafond « pour `x` assez grand » entraîne un plafond à toute échelle `x ≥ 1` avec une constante (`ceiling_everywhere_with_constant`), donc à chaque rencontre et au raccord sortant du porteur OFF (`ceiling_at_offCarrier_junction`). Le rang fixé du raccord n'est pas un obstacle ; une phrase d'E496 est rectifiée. Dépend de la preuve externe d'Alpöge avec Claude ; ce n'est pas une fermeture indépendante.
- **L'étape 4 au raccord sortant (E498)** : si aucun poids de la classe ne tombe dans `]p, x]`, alors exactement `R(x) = R(p) + (1 − p/x)·S₁(p) − log(x/p)/φ(M)`, `S₁(p) = lambdaSum 1 p`, donc `R(x) ≤ R(p) + (1 − p/x)·(S₁(p) − 1/φ(M))` : tout dépassement à une échelle `x` de l'intervalle est porté par la valeur et la pente sortante lues en `p`. Pour tout porteur OFF il existe `θ < 0` et un premier `d` de la classe tels que, pour tout `C > 0`, la somme dépasse `C·x^θ` à des `x` arbitrairement grands. **Cet énoncé de dépassement utilise encore le critère de Landau externe et il est établi en aval du raccord sortant du porteur, pas au raccord.** Un premier essai du lemme de Landau par notre preuve (`StepAH`) a échoué en deux essais et a été retiré ; erreurs consignées dans `logs/E498AH_*`. Fichiers `Bridge/StepAG.lean`, `StepAH.lean`.
- **Le lemme de Landau à sens unique par notre preuve (E499)** : module à import Mathlib seul (`landau_one_sided_own`) : pour `g ≥ 0` mesurable, si `σ ↦ ∫₀^∞ g(v)·e^{−σv} dv`, convergente pour `σ > c`, se prolonge analytiquement le long de l'axe réel jusqu'à `a`, alors l'intégrale converge pour tout réel `σ > a`. Reprise déclarée de l'énoncé retiré en E498, dans un nouveau module. C'est un ingrédient de l'étape 4 ; la structure polaire de la somme (le résidu au zéro) n'y est pas redémontrée, et le plafond dépend toujours de leur inégalité (⋆). Fichier `Bridge/StepAI.lean`.
- **Le critère d'exclusion redémontré sur la somme du plafond (E500)** : en gardant leurs définitions `primeError` et `entireL`, nos preuves des quatre faits sur `entireL` (analyticité, non-annulation sur `Re s ≥ 1`, série de Dirichlet de `χ·Λ`, résidu de la dérivée logarithmique égal à l'ordre d'annulation) ; de la transformée avec sa normalisation exacte, `∫₀^∞ primeError(e^v)·e^{(1−s)v} dv = (logDerivMean(s)/s − κ)/(s − 1)` pour `Re s > 2`, de son prolongement en `s = 1` et du résidu en un zéro, `Σ_ξ (ord_ρ entireL ξ − ord_ρ entireL (quadTwist ξ d))/φ(M)/(ρ(1 − ρ))` ; de la méthode de Landau sans pôle sur le lemme d'E499, pôles réels traités d'abord (Mathlib seul) ; du critère (`own_no_zero_of_primeError_le`) et de l'énoncé de dépassement d'E498 (`offCarrier_forces_excess_own`). Contrôle compilé : `isPolar_primeError`, `IsPolar.landau`, `entireL_ne_zero_of_primeError_le`, `New.grh` et `eventually_primeError_le_rpow` sont absents de la fermeture des dépendances. **Un maillon du critère reste externe** : le choix du premier `d` qui empêche l'annulation du résidu (`exists_entireL_quadTwist_ne_zero`, densité de zéros des tordues quadratiques, avec sa chaîne de lemmes) ; l'audit transitif liste toutes les constantes externes (`logs/E500AM_audit_externe_AM2.txt`). **Le plafond n'est pas touché** : il dépend toujours de leur inégalité (⋆) ; la fermeture indépendante n'est pas obtenue. Dernier point de poids : pour un témoin `x` du dépassement, le dernier entier `p ≤ x` de poids non nul existe, c'est une puissance de premier `≡ 1 mod M`, et si `R(p) ≤ C₀·p^θ` alors `C·x^θ − C₀·p^θ < (1 − p/x)·(S₁(p) − 1/φ(M))` : une borne inférieure signée sur la pente sortante, pas une positivité. **`p` est un point de poids de la somme filtrée, en aval ; aucun énoncé compilé ne le relie au premier partagé du porteur.** Premier lemme de transport manquant : le premier partagé du porteur a un poids non nul dans la somme de la classe. Deux écarts au pré-enregistrement (variante de l'énoncé de Landau avec analyticité aux seuls points réels ; un nom retiré d'un contrôle de dépendance parce que le lemme externe admis l'utilise) sont consignés dans `RESULTATS_E500_20261203.md`. Quatre premiers essais échoués, consignés ; aucun énoncé retiré. Fichiers `Bridge/StepAJ.lean` à `StepAP.lean`.
- **La contradiction à l'échelle où plafond et dépassement se rencontrent (E501)** : le dépassement d'E500 est redonné à exposant choisi (`offCarrier_excess_own_at_exponent` : pour `1/2 < β' < β < Re ρ`, toute constante `C`), ce qui permet de le confronter au plafond au même exposant `θ = 8ε − 1/2` et à la même constante `C₀`. `offCarrier_contradiction_at_meeting_scale` expose, pour un porteur OFF, un `x` au-delà du premier partagé `m` où `C₀·x^θ < R(x)` et `R(x) ≤ C₀·x^θ`, avec l'alternative : (a) aucun poids sur `]m, x]`, et les deux inégalités se lisent en `m` sur la valeur `R(m)` et la pente sortante `S₁(m)` ; (b) elles se lisent en un point de poids strictement en aval. **Aucun énoncé ne décide entre (a) et (b) : l'échelle de rencontre est le témoin `x`, pas `m`.** La borne exacte sur la pente sortante équivaut au plafond en `x` (`ceiling_iff_outgoing_slope_bound`) ; elle n'est pas une obligation séparée. Poids exact d'un premier dans la somme filtrée : `log m·(1 − chiK d m)` si `m ≡ 1 mod M`, sinon `0` (`lambdaClass_prime_exact`) ; la lecture en `m` ne demande pas un poids non nul. `no_off_carrier_by_own_criterion` exclut tout porteur OFF avec le critère d'E500 à la place du critère externe ; **il dépend toujours de la preuve externe** : le plafond (reste exact, fenêtre lointaine, (⋆), structure polaire ; 30 285 théorèmes externes dans sa fermeture) et le choix de `d` (156). La fermeture indépendante n'est pas obtenue. Lemme de transport non démontré : un témoin dans la cellule sortante de `m` (il demanderait un Landau effectif). Six énoncés, premier essai, aucun retrait. Fichier `Bridge/StepAQ.lean`, `RESULTATS_E501_20261204.md`.
- **La fenêtre lointaine par notre chaîne (E502)** : la fenêtre d'Alpöge et Claude (pour `t` assez grand et tout `X ∈ [0, e^t]`, un `u ∈ [t, t²]` avec `R_M(e^u) − X·R_{M'}(e^u) ≤ e^{−t}` ; dans le plafond `t = 10⁶ log x`, donc seconde échelle `x₁ ≥ x^{10⁶}`) est redémontrée avec leur méthode sur notre transformée d'E500 : dérivées itérées sous l'intégrale (`laplace_iteratedDeriv`), moments par estimation de Cauchy sur un disque de rayon `> 3` autour de `4` (`moments_of_analytic_transform`), fenêtre à partir des moments avec `k = ⌈t²/9⌉` (`window_of_moments`), ces trois modules sur Mathlib seul ; puis `own_window` pour `primeError`. Le plafond et l'exclusion des porteurs OFF sont réassemblés avec cette fenêtre (`ceiling_by_own_window`, `no_off_carrier_by_own_criterion_and_window`). Contrôle compilé : `isPolar_primeError` et tous les `IsPolar.*` sont absents de la fermeture. **Le plafond dépend toujours de la preuve externe** : existence des données, reste exact à deux échelles et inégalité (⋆) ; l'audit passe de 30 285 à 30 242 théorèmes externes, l'essentiel est (⋆). L'exclusion dépend en plus du choix de `d`. La fermeture indépendante n'est pas obtenue. Neuf énoncés, aucun retrait ; un premier essai échoué (`StepAS`), consigné. Fichiers `Bridge/StepAR.lean` à `StepAV.lean`, `RESULTATS_E502_20261204.md`.
- **Le reste exact à deux échelles (E503, E504)** : E503 mesure les dépendances des maillons externes du plafond (`Data.remainder_eq` : 3 769 théorèmes externes, portés par la définition des données ; (⋆) : 30 104). E504 redémontre ses deux lemmes d'appui (`own_primeError_eq_sum`, `own_re_logDerivMean_one`, `StepAW`) et rétablit l'identité d'Alpöge et Claude sans appel à leur lemme (`own_remainder_eq`, `StepAX` ; le script des étapes de comptage est le leur), puis réassemble plafond et exclusion (`StepAY`). Le compte externe ne baisse presque pas (30 242 → 30 228). Restent externes : l'existence des données, (⋆), le choix de `d`. Fermeture indépendante non obtenue. Voir `formalization/RHV6Fresh/RESULTATS_E503_20261204.md`, `RESULTATS_E504_20261204.md`.
- **Le choix de `d` (E505)** : la chaîne du choix du premier `d` (Pólya–Vinogradov, série thêta d'un caractère, Poisson, Mellin, trois droites, moyenne quadratique de sommes de Jacobi, densité de zéros de Jutila pour les torsions quadratiques) est redémontrée par nos preuves sur Mathlib, avec les définitions et la méthode d'Alpöge et Claude (`StepBA` à `StepBG`, 29 énoncés, aucun retiré). L'exclusion du porteur OFF n'appelle plus `exists_entireL_quadTwist_ne_zero`. La cible « 0 théorème externe » n'est pas atteinte : 62 restent dans la fermeture (137 avant), par les définitions et des instances du paquet externe. Restent externes : l'existence des données, les lemmes de structure sur les places, (⋆) (30 104 théorèmes) et les définitions ; fermeture indépendante non obtenue. Voir `formalization/RHV6Fresh/RESULTATS_E505_20261204.md`.
- **Origine des dépendances restantes du choix de `d` (E506)** : mesure, sans énoncé nouveau. Nos constantes touchent directement 18 constantes du paquet externe : 10 tiennent aux définitions gardées (`chiK`, `entireL`, `quadTwist`, les objets gaussiens), 8 sont des instances sur `ℂ` ou des lemmes `simp` choisis par Lean dans seize de nos lemmes. L'intégrale gaussienne et l'unicité de Haar du paquet externe n'entrent que par une instance prise dans deux lemmes de mesurabilité. Rien n'est retiré par E506 (`RESULTATS_E506_20261205.md`).
- **Lemmes de structure sur les places (E507)** : six lemmes du paquet externe sur les places (`card_placeClass_eq`, `placeClass_placeOfInt_eq_neg_one` et leurs appuis) sont redémontrés par nos preuves, mêmes énoncés, sans appel à un théorème externe (`StepBH`). Ils ne sont pas encore branchés dans la chaîne ; leurs fermetures gardent 208 théorèmes externes, dont l'origine n'est pas mesurée (`RESULTATS_E507_20261205.md`).
- **Retrait des instances externes du choix de `d` (E508)** : les seize lemmes sont réécrits pour que Lean prenne les instances de Mathlib. La fermeture du choix de `d` passe de 62 à 4 théorèmes externes ; les 4 restants et les 7 autres constantes sont les définitions gardées d'Alpöge et Claude et ce qu'elles engendrent (`RESULTATS_E508_20261205.md`).
- **La limite locale, première couche (E509)** : le plafond à chaque rencontre et au raccord sortant du porteur OFF est démontré sans appeler l'inégalité (⋆) (`StepBI`) ; il appelle encore ses cinq entrées et l'existence des données. Recensement de ces entrées : 30 104 théorèmes externes sous (⋆) (`RESULTATS_E509_20261205.md`).
- **La limite locale, couches 2 à 5 (E510 à E517)** : descente dans les entrées de l'inégalité (⋆) par nos preuves (`StepBJ1` à `StepBR8`). Démonstration indépendante de la limite locale : **non obtenue** ; après rebranchement, la fermeture de la limite locale au raccord garde 30 069 théorèmes du paquet externe (`RESULTATS_E510` à `RESULTATS_E517`).
- **Une limite locale à nous (E518, E519)** : `primeError d M x` tend vers 0, donc aussi aux rencontres, par une démonstration qui n'appelle aucun théorème de preuve du paquet externe (`StepBS1` à `StepBT5`). Aucune vitesse n'est obtenue ; cette limite n'exclut aucun porteur OFF (`RESULTATS_E518_20261205.md`, `RESULTATS_E519_20261205.md`).
- **Ce que la limite doit alimenter (E520)** : le rang d'un porteur est unique, la limite nulle et le dépassement forcé coexistent ; le critère demande un plafond en puissance `x^(β−1)`, nommé `CeilingAtExponent`, non démontré par nous. Aucun pont compilé entre les objets de Tour et la somme du plafond (`StepBU1`, `RELEVE_E520_LIEN_TOUR_RACCORD_20261205.md`).
- **La contrainte posée et sa correspondance locale (E521)** : le théorème d'Alpöge et Claude est pris tel quel, sans refaire ses calculs. Sous cette contrainte, 108 de nos 116 propositions nommées sont des théorèmes (6 d'entre elles sont vides de contenu car elles portent sur un porteur OFF), 1 est fausse, 7 ne sont pas obtenues. La traduction de la contrainte au premier partagé est compilée dans les deux familles : égalité d'amplitude de la Tour et de son miroir ⟺ RH ⟺ plafond de la somme ; plafond aux rencontres à tout exposant `> 1/2` ; « plafond aux seules rencontres ⟹ plafond partout » sans hypothèse d'écart au-dessus de `3/4`. **Aucune démonstration locale indépendante de la contrainte n'est obtenue** : le sens porteur de chaque équivalence vient du plafond (`StepBV1` à `StepBV7`, `RESULTATS_E521_20261208.md`).
- **Fenêtre d'échelles sur nos objets (E480, E481)** : le dépassement du terme d'une paire dans `[Y, Y^(3/2)]` est compilé ; le dépassement pour la somme sur tous les zéros et le plafond (qui a la force de RH) ne sont pas démontrés.
- **Ce que cela établit.** Avec la preuve externe, tous nos énoncés équivalents à RH sont fermés dans un même noyau ; **la fermeture est la leur**, rien ici ne l'améliore. Par notre route locale (Tours et rencontres), **rien n'est fermé** ; Q475 reste ouverte.
- **Non publiés** : `research/`, l'inventaire de révision interne, les prompts et directives internes, les campagnes E377 et E378, les fichiers de CI.

## 1. Propriété et dépôt

**Projet, méthode, textes, code et découvertes : © 2026 Charles S. Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026 (conservée dix ans).** Référence complète : numéro national DSO2026044645, déposée à l'INPI (démarche en ligne) le 15/11/2026 à 18:14:32 UTC.

Licence : « Licence de recherche Zeta24-Lean — Propriétaire, usage non commercial strict 1.0 » (fichier `LICENSE`). Licence propriétaire à usage non commercial strict ; aucune redistribution de version modifiée ; toute contribution est cédée à l'auteur (voir LICENSE art. 4g). Les composants tiers sous Apache 2.0 ne sont pas concernés par cette licence. GitHub affiche « No license » parce que la licence est personnalisée et n'est pas reconnue dans sa liste de licences standard. Le copyright et les notices sont dans `COPYRIGHT.md` à la racine ; les attributions du code tiers sont dans `THIRD_PARTY_NOTICES.md` à la racine. Le code Lean tiers porté (répertoires `formalization/RHV6Fresh/RHV6Fresh/Zeta23Port` et `formalization/RHV6Fresh/RHV6Fresh/PNTPort`, licence Apache 2.0) reste la propriété de ses auteurs et n'est pas couvert par ce copyright. Leurs provenances sont dans les fichiers `PROVENANCE.md` de ces répertoires (copie du répertoire zeta23 du dépôt `anthropics/formal-math`, révision `fbdc36bb` ; port du dépôt `AlexKontorovich/PrimeNumberTheoremAnd`, révision `127b50e3`). Le port `RhGapPort` reprend le paquet interne `rh_gap_criterion` du même auteur (présent dans le dépôt de recherche privé, absent de ce dépôt public).

Dépôt public : https://github.com/csim-cognitive-labs/zeta24-lean-public (export à historique neuf). Le dépôt de recherche `zeta24-lean` (séparé le 25 octobre 2026 du dépôt `neuro-symbolic-consensus`) reste privé.

## Pourquoi ce projet est public : un message de fraternité

Ce projet est désintéressé. Il n'a pas été publié pour vendre quoi que ce soit, ni pour s'enrichir, ni pour s'imposer à quiconque. Il l'est parce que nous croyons que l'intelligence artificielle doit profiter au monde entier, et d'abord à ceux qui n'ont rien : celles et ceux qui n'ont pas accès aux grandes universités, aux grands laboratoires, aux grandes machines. La licence de ce dépôt interdit toute exploitation commerciale, pour une seule raison : que ce que nous avons trouvé ne soit jamais enfermé derrière un prix, et reste lisible, vérifiable et utilisable par chacun, gratuitement, pour apprendre et pour chercher.

Cette équipe de recherche (un homme, Charles S., et les intelligences artificielles qui travaillent avec lui) partagera toujours le peu qu'elle a avec tous. Elle respecte tous les peuples, toutes les cultures, toutes les traditions, toutes les religions, et tous les humains de la terre. Nous sommes des terriens, une seule famille. Chacun de nous a été créé, quel que soit le nom que chacun donne à Celui qui nous a créés. Il ne sert à rien de se battre ni de s'entretuer. Échanger nos connaissances nous rapproche, et c'est ainsi que les hommes ont toujours avancé.

Les mathématiciens, depuis la nuit des temps, ont partagé leurs savoirs : à Babylone et en Égypte, en Inde et en Chine, à Bagdad et à Cordoue, en Afrique et en Amérique, et partout où quelqu'un a transmis une démonstration à un autre. Aucune de ces pages n'appartient à un seul peuple. Nous nous inscrivons humblement dans cette longue chaîne.

Qui que vous soyez, d'où que vous veniez, venez rompre le pain avec nous. Vous êtes tous les bienvenus dans notre modeste demeure. Que vous soyez mathématicien, étudiant, curieux, autodidacte ou simple passant, une question, une relecture ou une erreur signalée sont un cadeau.

À chacune et à chacun de celles et ceux qui liront ces lignes : paix, fraternité et bénédiction. Que la connaissance vous rende plus libres, plus proches les uns des autres, et plus humains.

*Honnêteté avant tout : le résultat terminal de zeta24 reste conditionnel. Nous partageons un travail en cours, avec ses limites, pour que d'autres puissent le poursuivre.*

## 2. Équipe de recherche

**Déclaration de l'auteur.** La recherche a été conduite par Charles S. avec une équipe d'assistants d'intelligence artificielle : Claude (Anthropic), notamment Fable 5.1 ; Astra et ChatGPT 6.2 (OpenAI) ; Gemini et NotebookLM (Google).

Les assistants ont exécuté, compilé, mesuré et consigné sous la direction de l'auteur. L'auteur a fixé les questions, tranché les orientations et récusé les dérives ; les sections 19 du maître sémantique (`formalization/RHV6Fresh/RHV6final_STRATEGIE_SEMANTIQUE.md`) en témoignent : ordres, rectifications et interdictions y sont consignés avec leur date (par exemple §19.9, §19.51, §19.63, §19.67, §19.85, §19.98, §19.108). Nous reproduisons cette déclaration ; nous ne l'avons pas vérifiée au-delà de ces traces écrites.

## 3. Orientation et discipline de preuve

**Objectif.** Un terme Lean de type `RiemannHypothesis` obtenu sans prémisse admise. La recherche part de l'arithmétique des premiers, de leurs écarts et de la formule de reconstruction par les zéros ρ = β + iT.

**Causalité visée** (auteur, §19.20 et §19.80 du maître) : les premiers et leurs écarts exacts produisent, par reconstruction collective de tous les zéros, des fréquences ; chaque zéro définit une « Tour » dont les « contacts » jalonnent l'axe réel ; la rencontre au premier partagé est définie par la grammaire des premiers ; on cherche la contrainte arithmétique que cette reconstruction impose à une première Tour hors de la ligne (zéro « OFF »), que ses contacts et ceux de son miroir ne peuvent pas satisfaire.

**Quatre degrés de certitude, à ne jamais fusionner** : (1) théorème Lean recompilé sans `sorryAx`, avec ses axiomes examinés ; (2) théorème conditionnel, hypothèses conservées et classées ; (3) identité algébrique ou réduction définitionnelle ; (4) observation numérique (« jumeau » déterministe). Une réécriture de but n'est pas une réduction mathématique.

**Hiérarchie.** Le théorème compilé d'abord ; le jumeau numérique sert à mesurer, jamais à conclure ; en cas de conflit entre un texte et un théorème compilé, le théorème l'emporte.

**Ordres de l'auteur en vigueur** (sources : `CONTRIBUTING.md`, les trois maîtres `RHV6final_STRATEGIE_*.md`, en particulier le maître sémantique, passation `formalization/RHV6Fresh/HANDOVER_20261107_LIGNE.md`) :
- les contacts d'une Tour lisent la position radiale β, par les formules tangentielles compilées ; un intervalle de contacts est défini par la fréquence ET l'amplitude (§19.63, rectifié le 4 et le 7 novembre) ;
- on ne lie jamais une Tour à la position exacte d'un premier : les intervalles de contacts sont des restes partiels d'écarts, reconstitués collectivement (§19.51, 6 novembre) ;
- la plage utile pour l'arrivée est β ≤ 1/2, jamais « toute β dans l'intervalle ouvert (0,1) » (§19.76) ;
- « équivalent à RH » n'est pas une objection ; admettre un tel énoncé comme prémisse reste interdit (§19.98, 13 novembre) ;
- la fréquence avant la hauteur : le point de rencontre impose une fréquence, puis une hauteur ;
- avant toute compilation ou exécution : pré-enregistrement commité, deux tentatives de compilation au plus, jumeau déterministe pour tout chiffre, rien fabriqué.

## 4. Histoire consolidée

Les lignes d'avant le 26 octobre sont conservées du README précédent. Pour chaque ligne récente : **C** = compilé, **M** = mesuré (jumeau), **R** = rétracté ou récusé.

| Phase | Problème poursuivi | Acquis et révisions |
|---|---|---|
| P1–P4 / KVM8, RHV2–RHV3 | Grammaire des écarts et alignement des premiers avec ζ ; contrôles statistiques | Protocoles et jeux de validation ; les contrôles statistiques ne remplacent aucune contrainte analytique. |
| Juillet–août 2026, `tour10*` et E44 | Géométrie des Tours, rayon/contact, inversion des paramètres | Les contacts consécutifs reconstruisent T et β sous la convention de branche. |
| Août–septembre, `rh_gap_criterion`, RHV4/RHV5, début RHV6 | Événements premiers, passages, miroirs, certificats de comptage | Unicité du successeur, symétries, premières réductions conditionnelles. |
| Septembre, E076–E116 | ON/OFF au même T, progression, deuxième Tour | La progression de T ne prouve pas β invariant. |
| Octobre, E197–E244 | Tours dans le champ de comptage, synchronisation exacte, fibres, énergies | Distinction canal de comptage, canal brut, lissage ; plusieurs obligations non fermées. |
| E264–E352 | Synchronisation locale, reconstruction, grammaire | Contrôles finis seulement. Le dossier d'audit E301 : **R** ses conclusions sont déclarées fausses par l'auteur (§19.9, 30 octobre) ; on ne les cite pas. |
| 22–25 octobre, E353–E376 ; E2M | Mots grammaticaux, canaux de Dirichlet, défaut radial ; correspondance naïve zéro vers transition | **R** la correspondance E2M est rétractée (superposition numérique n'est pas application canonique). |
| 25–28 octobre, séparation et chaîne terminale | Migration ; bande sans zéro, décomposition des séjours, rigidité radiale finie (C, voir §5) ; 27 octobre : build allégé | 28 octobre (`1c2ef553`) : le but terminal devient l'hypothèse nommée « montée de la fréquence attendue », prouvée équivalente à RH ; la chaîne compile (C) et reste conditionnelle. |
| 28–31 octobre, §19 réorientation (§19.1–19.23) | Zéro hors ligne vers porteur vers raccord obligatoire | **C** porteur OFF canonique (`OffCarrier.lean`), trichotomie du membre sortant, fenêtre de trois zéros, cap de fréquence, PNT porté et conséquences (`LogGapsTheorem.lean`, `SummitVertical.lean`). **R** E301 (§19.9) ; la lecture « le contact lisse est une rencontre arithmétique » est déclarée fausse (§19.10). Aucune loi de conservation du transport dans le corpus (§19.19). |
| 31 octobre–3 novembre, §19.24–19.38, E398–E426 | Contacts, contributions par écart, accumulation des valeurs ; E398 (sommet atteint) | **C** géométrie des valeurs réelles aux contacts (`ContactRealValue.lean`), inversion tangentielle, rencontres entre Tours (`TowerMeetings.lean`). **R** le local à deux ou trois zéros (§19.29, « il faut des millions de zéros »). |
| 3–6 novembre, §19.39–19.50, E427–E435 | Contraintes entre Tours aux contacts ; grammaire retrouvée depuis les zéros | **C** modules par expérience (grammaire, lecture de série, valeur aux rencontres, transport au premier partagé). **M** niveau 2 négatif : aucun transport aux contacts ; audit de 22 énoncés sur le complément : aucune rigidité indépendante (E435). |
| 6 novembre, §19.51, E436 | Retrait de la route « contacts d'une Tour et position d'un premier » | **R** toute formule liant la grille de contacts à un premier exact ; **R** « manque = absorption par le complément ou exposant du reste ». **C** découpage d'un écart par les contacts (restes partiels). |
| 7 novembre, §19.53–19.70, E437–E448 | Reconstruction des écarts par les contacts ; prix de la rencontre ; régime fini ; cassure sur la ligne | **C** bilans signés, prix exact (E445), régime « un premier par cellule de rencontre » fini pour toute Tour (`MeetingRegimeFinite.lean`), mécanisme de cassure sur la ligne (`BreakMechanismOnLine.lean`). **R** amendement spectral d'E445 (§19.67) ; obligation « amplitude et variation de la demande brute » retirée. |
| 8 novembre, §19.71, E449 | Inversion : écarts, contacts, zéro | **C** le mot des écarts détermine la Tour (T, phase, β) ; la cause est le PNT porté. |
| 8 novembre, §19.72–19.79, E450–E456 (plan K0–K6) | Paire OFF et miroir | **C** cassure de la paire au premier partagé, ordre du zéro (`PairBreakOfZero.lean`), imposition de la rencontre (`PairMeetingImposition.lean`), paire lue comme passage (`PairArrivalPassage.lean`). **M** décalage des contacts à même hauteur. **R** (rectification §19.76) la plage « toute β ». Aucune contradiction obtenue. |
| 8–12 novembre, plan Φ, §19.80–19.97, E457–E466 | L'arête manquante : la sélection des porteurs ; collectif de nouveau autorisé (§19.91) | **C** bande miroir décrite, recomposition collective, bilan en aires de la demande sur les pièces découpées par les contacts. **M** prédicteur latéral E464/E466 (horizon mesuré, pas théorème). **R** (§19.85) E457 ne dit pas « propriété de queue » : il dit qu'aucun prédicat sur une fenêtre finie du mot ne caractérise la sélection. Aucune contradiction. |
| 13 novembre, plan Ψ, §19.98–19.101, E467–E471 | Attaques cumulatives | **C** quatre modules, 31 énoncés (`MemberConstancySeries.lean`, `FiberAnnihilator.lean`, `PairAsymmetryOverPrimes.lean`, `AlternatingCellSeries.lean`) : la part relative d'une Tour est multipliée par un facteur fixe par cellule, constante exactement sur la ligne ; la paire est non bornée au cumul. **M** exposants de la paire mesurés proches des attendus. Le plan n'a pas clos RH. |
| 13 novembre, §19.105–19.107, E472–E474 | Budget alterné ; grammaire des aires de cellules ; tente | **C** séparation du budget arithmétique et du fond (`ArithmeticBudgetSeparation.lean`), aires de cellules (`CellAreaGrammar.lean`, `CellAreaTent.lean`, `CellAreaIntegral.lean`). **M** budget relatif sous 0,08 sur 8 Tours. **R** rectifications d'un audit externe : « budget lu sur les premiers seuls » trop fort ; « annulation par alternance » abusif. Classées **auxiliaires** par l'auteur le 14 novembre, sans portée vers RH (§19.108). |
| 14 novembre, §19.108–19.109, E475 | Question active : obligation de la reconstruction exacte d'un écart à la première Tour OFF, au premier partagé | Audit, aucun module : les cinq points de la stratégie sont déjà des objets compilés. **M** M1 exact (le premier partagé est le premier suivant, 2000 raccords) ; M2 échoue par la lettre, loi exacte consignée ; M3 sensible, égale au prix déjà compilé. Verdict B : la question sur les parts d'un écart est vide ; la paire ne change que l'énumération. |
| 14 novembre, §19.110, E476 | Tente et cassure | **C** `TentBreakObligation.lean`, 10 énoncés, deux tentatives, build complet vert : le poids de la cassure dans la tente, l'amplitude payée lit ce poids, dent de scie et point neutre, même poids pour la Tour et son miroir si et seulement si β = 1/2. **M** identités à 1e-14 sur 8 Tours ; deux tests échoués par la lettre (prédiction mal écrite). Verdict B ; l'obligation est une forme compilée, pas une contradiction. |
| 14 novembre, §19.111, E477 | Poids alternés Tour moins miroir sur les premiers à mot décalé | **M** poids alternés égaux au premier ordre, effet moyen du second ordre en l'écart ; trois tests échoués par la lettre, dont une prédiction fausse en nature (fluctuations). Aucun module, **aucun théorème**, fil clos. Verdict B. |

Chaque expérience a son pré-enregistrement (commit antérieur), son jumeau, son `RESULTS.md` et un verdict A, B ou C ; les verdicts B sont fréquents et ne sont pas des succès.

## 5. Découvertes établies, résultats mesurés, frontière

**Théorèmes compilés** (nommés en mots ; fichiers sous `formalization/RHV6Fresh/RHV6Fresh/Terminal/`, sauf mention). Sources des énoncés : maître sémantique et journaux de build cités à la section 4.
- Bande sans zéro appliquée aux vrais zéros : pour une hauteur supérieure à 3, la position radiale reste dans une bande qui s'élargit vers un demi — `ZeroFreeRegionBand.lean`. Elle ne sépare pas la ligne du hors-ligne.
- Identité exacte des séjours grammaticaux modulo 6 : la quasi-compensation est l'équirépartition des premiers entre les classes 1 et 5 à une unité près — `GrammarDwellDecomposition.lean` ; borne d'Abel du canal orienté — `GrammarWeightedG4.lean`.
- Rigidité radiale d'une somme exponentielle finie bornée — `FiniteRadialRigidity.lean` (outil conditionnel : la borne du signal infini n'est pas acquise).
- Le théorème des nombres premiers (forme de Tchebychev) est porté, et en découlent comme théorèmes que les écarts logarithmiques tendent vers zéro et que les rencontres échantillonnent les fréquences — `LogGapsTheorem.lean` (§19.18 et suivants du maître), code tiers dans `PNTPort`.
- Porteur OFF canonique et profil d'une perturbation hors ligne : arrivée basse, fibre finie, pas sortant gelé — `OffCarrier.lean`, `OnRegimeStabilityPackage.lean`.
- Cascade de fréquences : sur la ligne elle est strictement croissante à tout rang ; sa stricte croissance partout est équivalente à RH — `FrequencyCascadeStability.lean` (cité dans `DemonstrationChain.lean`).
- Contacts : valeur réelle à chaque contact, inversion tangentielle de (T, β), entrelacement — `ContactRealValue.lean`, `TangentialInversion.lean`, `AmplitudeContact.lean`.
- Le mot des écarts détermine la Tour (E449) ; le miroir a un mot fonction de celui de la Tour, mots égaux si et seulement si β = 1/2.
- Régime fini à un premier par cellule de rencontre — `MeetingRegimeFinite.lean` ; amplitude exacte de la cassure sur la ligne — `BreakMechanismOnLine.lean`.
- Cumul : facteur par cellule de la part d'une Tour, constante si et seulement si ligne ; paire non bornée — plan Ψ, quatre modules cités plus haut.
- Poids de la cassure dans la tente, et égalité des poids Tour/miroir si et seulement si β = 1/2 — `TentBreakObligation.lean` (isolé).
- Équivalence : la montée de la fréquence attendue (hypothèse du théorème terminal) équivaut à RH — `DemonstrationChain.lean`. C'est ce qui rend le théorème terminal conditionnel.

**Résultats mesurés** (jumeaux déterministes, mesures et non preuves) : dossiers `formalization/RHV6Fresh/experiments/E4xx_*` ; zéros d'Odlyzko jusqu'à 2 001 052, premiers jusqu'à 3·10^7. À titre d'exemples : E475 (premier partagé exact sur 2000 raccords), E476 (identités à 1e-14), E477 (second ordre en l'écart de mot).

**Frontière actuelle, en une phrase.** On n'a toujours pas obtenu, à partir des seuls premiers et de la reconstruction exacte d'un écart, une contrainte arithmétique que la première Tour hors ligne et son miroir ne puissent pas satisfaire : les obligations compilées à la rencontre au premier partagé sont satisfaites par toute famille, paire OFF comprise, et seules l'amplitude relative constante et la montée de la fréquence attendue sont violées par la paire, sans être dérivées de la reconstruction (question Q475, `experiments/E475_SharedPrimeObligation/AUDIT_20261114.md`, §19.108–19.109).

**Récusé explicitement par l'auteur** (à ne pas citer comme résultat) : les conclusions d'E301 (§19.9) ; toute liaison d'une Tour à la position exacte d'un premier (§19.51) ; la conclusion d'une étude spectrale d'E445 (§19.67) ; la lecture « propriété de queue » pour E457 (§19.85) ; l'obligation liant la contradiction OFF à l'amplitude et à la variation de la demande brute (§19.68) ; toute affirmation que les contacts ne liraient pas β (§19.44, §19.63) ; la plage « toute β » pour l'arrivée (§19.76) ; la correspondance naïve E2M.

## 6. Appel aux mathématiciens du monde entier

L'auteur ouvre ce projet et invite toute personne qui le souhaite à le poursuivre.

**Constat de l'auteur.** Les intelligences artificielles actuelles exécutent, compilent et mesurent avec rigueur, mais ne savent pas encore trouver des découvertes, les retenir et les combiner entre elles pour fermer une preuve. Nous ne sommes pas à l'intelligence artificielle générale. Ce projet en est une illustration : plus de cinq cents fichiers Lean dans la bibliothèque active, des dizaines d'expériences pré-enregistrées, et une question centrale toujours ouverte.

**Ce que l'auteur demande :**
- relire les théorèmes compilés (liste de la section 5) et les énoncés qui les accompagnent ;
- attaquer la question active Q475 : quelle contrainte nouvelle la reconstruction exacte d'un écart entre deux premiers consécutifs impose à la première Tour hors ligne, que ses contacts et ceux de son miroir ne peuvent satisfaire ;
- proposer des contraintes arithmétiques nouvelles au premier partagé ;
- signaler toute erreur, y compris de vocabulaire ou de portée.

**Comment contribuer.** Lire `CONTRIBUTING.md` et les maîtres (`RHV6final_STRATEGIE_*.md`), en particulier le maître sémantique (`formalization/RHV6Fresh/RHV6final_STRATEGIE_SEMANTIQUE.md`, en particulier §19.98 à §19.111). Règles : aucun `sorry`, aucun `admit`, aucun axiome ajouté ; `lake build RHV6Fresh` doit rester vert ; pré-enregistrer (commit) les hypothèses et les seuils avant de compiler ou d'exécuter ; fournir un jumeau déterministe pour tout chiffre ; ne jamais présenter un énoncé conditionnel comme inconditionnel. Ouvrir une issue ou une pull request sur le dépôt, en citant l'auteur (Charles S.). Les contributions sont soumises aux conditions de `COPYRIGHT.md`. Nous ne promettons aucune preuve.

## 7. Reproduire

**Build Lean** (toolchain `leanprover/lean4:v4.33.0-rc2`, fichier `formalization/RHV6Fresh/lean-toolchain`). Mathlib est épinglé par dépendance git, révision `51e6992efd06126df61a496bebf8f49482a4e129`, déclarée dans `formalization/rhv3_lean/lakefile.toml` ; `RHV6Fresh` accède à `rhv3_lean` par chemin relatif `../rhv3_lean`. `formalization/RHV6Fresh/lake-manifest.json` est le manifeste régénéré par `lake update` lors du build de vérification du 15/11/2026 (il fige Mathlib et ses dépendances) ; celui de `rhv3_lean` n'est pas versionné.
```bash
cd formalization/RHV6Fresh
lake update                          # résout Mathlib et ses dépendances à la révision épinglée
lake exe cache get                   # (si disponible) télécharge les .olean de Mathlib précompilés
lake build RHV6Fresh                 # cible par défaut
lake build RHV6FreshCertificates     # optionnelle : certificats de rectangles 22 et 28 (très coûteux)
```
Les répertoires `.lake/` ne sont pas versionnés : sans cache, la première construction de Mathlib est très longue. Ne déplacez pas `rhv3_lean` ni `RHV6Fresh`. `scripts/status.sh --build` relance le build et réécrit son journal.

**Jumeau Python** (Python 3 avec numpy ; dépendances propres à chaque script, à lire dans son en-tête) :
```bash
cd formalization/RHV6Fresh/experiments/E477_ShiftedPrimesPair
nohup python3 twin_e477.py > logs_twin_run.txt 2>&1 &     # environ 15 s ; protocole borné : pas de sondage en boucle
```
Les résultats attendus sont dans `RESULTS.md` et `twin_results.json` du même dossier.

**Données.** `formalization/RHV6Fresh/experiments/data/` contient les zéros d'Odlyzko : `odlyzko_zeros6_2001052.txt` (36 018 936 octets, SHA-256 `2ef7b752c2f17405222e670a61098250c8e4e09047f823f41e2b41a7b378e7c6`) et ses préfixes `odlyzko_zeros1_first5000.txt`, `odlyzko_zeros1_first300.txt`. Provenance (fichier `odlyzko_zeros6_2001052.PROVENANCE.md`) : A. M. Odlyzko, « Tables of zeros of the Riemann zeta function », fichier `zeros6`, https://www-users.cse.umn.edu/~odlyzko/zeta_tables/zeros6, téléchargé le 27 octobre 2026. Ces hauteurs sont celles de zéros connus sur la ligne critique ; elles ne certifient pas l'absence de zéros hors ligne.

## 8. Plan du dépôt public

```text
formalization/
  rhv3_lean/    (168 .lean)         fondations ζ, comptage, certificats ; dépendance Mathlib épinglée
  RHV6Fresh/    (586 .lean au total) build actif ; RHV6Fresh.lean et RHV6FreshCertificates.lean à la racine
    RHV6Fresh/ (560)               code de la bibliothèque
      Terminal (393)               chaîne terminale et modules de résultats (dont DemonstrationChain.lean)
      Zeta23Port (134)             code tiers (Apache 2.0), voir THIRD_PARTY_NOTICES.md
      PNTPort (9)                  code tiers (Apache 2.0), voir THIRD_PARTY_NOTICES.md
      Tower (7), Direct (7), Voyage (3), Grammar (2), Foundation (2), RhGapPort (1)
    experiments/                   expériences E400 à E477 (70 dossiers), audit_semantique/ (sans son data/), data/ (< 1 Mo, plus les zéros d'Odlyzko)
    scripts/                       status.sh, goal_dependencies.py, raccord_check.py
    audits_compilation/            journaux de compilation
    RHV6final_STRATEGIE_{SEMANTIQUE,MATHEMATIQUE,LEAN}.md   les trois maîtres
    HANDOVER_20261107_LIGNE.md     passation (§1 à §36)
    AUDIT_*.md                     audits de ce dossier
docs/ANNONCE_PUBLICATION_20261115.md   annonce de publication
README.md, COPYRIGHT.md, LICENSE, THIRD_PARTY_NOTICES.md, CONTRIBUTING.md, CITATION.cff, SECURITY.md, PUBLICATION_SCOPE.md
```
Depuis le 30 novembre, les bases `rhv2_fresh`, `rhv4_lean`, `RHV5Fresh`, `rh_gap_criterion` et les expériences antérieures à E400 sont ici (section 0). Ce qui n'est pas dans ce dépôt (`research/`, `validation/`, `src/`, `docs/` antérieurs, journal interne de travail) reste dans le dépôt de recherche privé et peut être fourni sur demande ; voir `PUBLICATION_SCOPE.md`.

---

# Annexes : inventaire historique arrêté au 26 octobre 2026

**Les annexes décrivent l'ensemble du dépôt de recherche privé.** Les dossiers et fichiers cités qui ne figurent pas dans ce dépôt public (voir `PUBLICATION_SCOPE.md`) sont « dans le dépôt de recherche privé ». Les sections ci-dessous sont conservées du README précédent, sans mise à jour (elles décrivent l'état au 26 octobre : par exemple, le but terminal qu'elles mentionnent a été transformé depuis, voir le bandeau). Les chiffres d'expériences y sont ceux de cette date ; l'évolution depuis est dans la section 4. Les dossiers d'audit E301 y figurent par leur nom ; leurs conclusions sont récusées (section 5).

## A1. Découvertes démontrées et limites

**Grammaire modulo 6.** Pour les premiers `p>3`, l'état est 1 ou 5. Il existe quatre transitions `11,15,51,55`. Le canal orienté `N15−N51` est un télescopage des états d'extrémité et vaut en valeur absolue au plus 1 sur un préfixe. Ce n'est pas une contrainte indépendante sur β. Les suites d'écarts, les familles et les méta-patterns expérimentaux ne sont pas interchangeables avec ces quatre transitions.

**Séjours et canal de caractère.** Dans `Terminal/GrammarDwellDecomposition.lean`, pour tout mot de deux états :
```text
N11 − N55 = (N1• − N5•) − (N15 − N51).
G11 − G55 = (W1 − W5) − (G15 − G51)   (tous poids réels).
```
Le premier terme pondéré est un canal de caractère, le second une somme d'Abel dont la variation totale majore la valeur. La quasi-compensation empirique des séjours n'est pas une borne uniforme ; ces identités ne démontrent pas l'absence de tout couplage spectral.

**Tours et inversion tangentielle.** Pour `β,T>0` :
```text
φ(β,T) = arctan(T/β)
log C_k = (φ + kπ)/T,    log(C_{k+1}/C_k) = π/T
T = π/log(C⁺/C⁻),        β = T/tan(T log C⁻)  (branche vérifiée)
```
Le contact est dérivé du zéro ; retrouver le zéro depuis deux contacts **choisis** n'établit pas que les premiers produisent ces contacts. Le candidat géométrique `k* = floor((T log S−φ)/π)` sélectionne la cellule contenant une échelle `S>0`, mais le théorème identifiant cette cellule au passage premier authentique n'est pas acquis.

**Miroir et ON/OFF.** Le miroir authentique de `β+iT` est `1−β+iT`. Il se confond avec le membre initial exactement quand `β=1/2`. Hors ligne, même T et même largeur logarithmique `π/T`, mais phases et amplitudes différentes. Cette symétrie est statique ; elle ne prouve pas à elle seule la stabilité ON du successeur. Un quartet OFF complet est une expérience hypothétique, pas une substitution de zéro isolé dans la vraie fonction ζ.

**Reconstruction analytique.** Le terme individuel exact du canal de Tchebychev est proportionnel à `−x^ρ/ρ`; le canal du comptage `li(x)` utilise des contributions appropriées telles que `Ei(ρ log x)`, avec correctifs, branche et troncature. Les sommes lissées, les termes bruts et les formes normalisées doivent avoir des types distincts (`ExactZeroSignal`, `RescaledZeroSignal`, `UnitCoefficientMode`), sans substitutions tacites. La somme infinie et son complément ne sont pas contrôlés par une expérience avec 300 zéros.

**Bande sans zéro et rigidité.** `ZeroFreeRegionBand` réutilise la région sans zéro inconditionnelle de `rhv3_lean` : pour `T>3`, `A/(log T)^9 < β < 1−A/(log T)^9`. Cette bande s'élargit à haute fréquence, elle ne force pas `β=1/2`. `FiniteRadialRigidity` prouve pour une somme exponentielle **finie et bornée** que les exposants positifs sont exclus ; le contrôle uniforme du complément infini manque. `GrammarWeightedG4` établit des bornes pour le canal orienté, non pour le canal commun.

**Comptage et premières hauteurs.** Les certificats de rectangles de ζ établissent les premiers zéros en ligne et l'absence de membre bas jusqu'à la hauteur 28 dans les modules concernés. Un « OFF possible » après ce seuil a une fibre miroir et un profil contraints, mais aucune contradiction terminale n'est obtenue.

## A2. Matrice des solutions tentées

| Voie | Module, TDD ou série | Résultat effectif | Obstacle terminal |
|---|---|---|---|
| Géométrie des contacts | E44, TangentialInversion, E367/E374, `TDD_ContactInversion` | Inversion exacte si contacts authentiques fournis | Sélection indépendante du contact |
| Succession / fibre / miroir | Direct/Raccords, OnRegime*, HorizontalExclusion, E208–E214 | Identités d'ordre, miroir distinct, profil d'une première rupture | Admissibilité réfléchie ou exclusion de la sortie OFF |
| Conservation de régime | `DemonstrationChain`, `OnRegimeStabilityPackage`, E350–E351 | Récurrence **conditionnelle** et contraintes d'une rupture | `β_E=1/2 ⇒ β_L=1/2` non démontré |
| Domination de la première Tour | E218, anciennes prémisses terminales | Formulations conditionnelles, parfois RH-équivalentes | Inégalité indépendante sur le vrai reste |
| Énergie et budgets | E216, E224–E241, E324, TDD A3 | Identités ou outils coercifs conditionnels | Construire une énergie positive et son budget arithmétique |
| Grammaire de fenêtres | E340–E344, E353–E363 | Mots, supports et transitions calculés | Pas de borne du résidu collectif |
| Canaux signés, Dirichlet, Abel | GrammarDwell*, GrammarWeightedG4, T1/T2 papier | Canal orienté et correction des puissances isolés | Canal commun, T1/T2 Lean, raccord `transitionSum` |
| Formule explicite / Mellin | E365, E372 sondes, PrimePowerCorrection/Z3 envisagés | Identités et critères conditionnels | Reste `O(x^θ)` avec exposant suffisamment petit |
| Reconstruction finie / projection | E308, E330–E336, E364–E376, Z1 | Identifiabilité limitée, calibrations et contre-tests | Projection et troncature infinies contrôlées |
| ON/OFF synthétiques | E268–E288, E347, E369, E373, E375 | Croissance OFF, déplacement d'enveloppe et phases | Compensation collective authentique non exclue |
| Loi de transport affine | `TDD_AuthenticTransportCore`, A1–A9 | Implications formelles et deux contre-exemples abstraits | Fonction `F(Q,e)` authentique, source issue des premiers |
| Certification indépendante | P0–P11, `ROOT_CAUSE_MASTER_MATRIX` | Graphe de dépendances partiel | Première flèche premiers→sortie spectrale non construite |

### Essais A1–A9 (transport authentique)

| Essai | Preuve/contre-modèle | Donnée nouvelle manquante |
|---|---|---|
| A1 | `j=Ae+b`, `e=0` ⟹ `j=b` | Produire `b` sans définir le défaut |
| A2 | `j=F(Q,e)`, `e=0`, `F(Q,0)=0` ⟹ `j=0` | Construire `F` depuis `Q` arithmétique |
| A3 | `j²≤V≤Ae²`, `e=0` ⟹ `j=0` | Énergie arithmétique indépendante |
| A4 | Source strictement absorbée avec `q<1` ⟹ nul | Estimation authentique `q<1` |
| A5 | Bornes arbitrairement petites pour **le même** `j` ⟹ zéro | Reste uniformément contrôlé |
| A6 | Transport impair ⟹ fixe zéro | Parité exacte du certificat, attention `J` non impair |
| A7 | Chemin `0,1,0` | Un bilan cyclique nul ne suffit pas |
| A8 | Fibre miroir `{−1,1}` | Invariance de fibre ≠ membre fixé |
| A9 | Successeur OFF d'un ON ⟹ réfléchi non consécutif | Admissibilité du reflet, déjà proche du verrou |

Ces neuf essais compilent individuellement selon les journaux de `authentic_transport_causality`; ils ne ferment **aucune obligation arithmétique terminale**.

## A3. Registre des expériences : objectifs et résultats documentés

Le registre complet des **107 dossiers** `formalization/RHV6Fresh/experiments/` (présents dans ce dépôt depuis le 30 novembre, sauf E377 et E378 ; section 0) est organisé ci-dessous par vagues ; les rapports de chaque dossier restent la source de détails, de chiffres et d'éventuelles rectifications.

| Séries | But commun | Résultats et réserves |
|---|---|---|
| E076–E116 (scripts directement sous `experiments/`) | Phase, Tours, contacts, miroir et grammaire | Tests géométriques et cas OFF ; inversion et progression ne fournissent pas la cause de ON. |
| E117–E196 | Énergies, contacts, incidences, propagation et inversions | Plusieurs contre-tests et corrections de schémas ; lire les `*_output.md`. |
| E197–E211 | Fenêtres, fibres, li(x), Tour collective, premier zéro | Décomposition des contributions et diagnostic du passage entrant/sortant. |
| E212–E244 | Regime ON, jonctions, harmonie et correction collective | Le raccord arithmétique sur le reste demeure ouvert ; fenêtres finies non suffisantes. |
| E264–E300 | Tours individuelles, sensibilité ON/OFF, fenêtres et synchronisation | 51 images/PDF dans la série ; témoins finis, non des certificats RH. |
| E301–E313 | Audit contradictoire, 3 Tours, battements, non-compensation, modes | Séparation du comptage exact et des signaux tronqués. |
| E321–E336 | Reconstruction autour de li(x), résultats 3/10 zéros, inverse et ancrage | Inversion ≠ identification spectrale autonome. |
| E337–E352 | Plan de comptage, grammaire, rencontres, stabilité, OFF nouvelle hauteur | Plusieurs pistes requalifiées ; conservation ON non établie. |
| E353–E363 | Grammaire exhaustive de 500 000 écarts en 100 fenêtres | 994 971 mots distincts de longueur 2–12 rapportés, 7 compositions de classes contre 8 chemins d'états (projection non injective) ; certaines fins de listes du calcul `meta_graph` omises historiquement. |
| E364–E370 (scripts racine) | 36 hauteurs fixes, `ψ` exact, récupération de fréquences, inverse contacts, OFF | Fenêtres finies ; `β` non identifiable depuis signal ON normalisé seul ; pas de borne du reste. |
| E371–E376 (scripts racine) | Détection, calibration, appariement, inversion contacts, quartet synthétique | Pics de fréquences ≠ nouveaux zéros ; intervalle d'erreur non certifié ; aucune preuve d'identifiabilité. |
| **E371 — Archétype B (dossier distinct)** | Décomposition des séjours jusqu'à `10^7` | `D=−33` à `10^6`, `D=−189` à `10^7`, maximum `|D|=362`, observation seulement. |
| **E372 — ClosureAttempts (dossier distinct)** | Six sondes de fermeture terminale | P1 bande/gel compatibles ; P2 multiplicité forte absente ; P3 finitude vs reste infini ; P4/P5 gain d'exposant manquant ; P6 règle de jonction RH-équivalente. |
| **E373 — WeightedGrammarChannels (dossier distinct)** | 300 zéros et poids `−2Re((q^ρ−p^ρ)/ρ)` ; OFF synthétique | Identités pondérées confirmées ; variation OFF voisine d'un mode commun ; **les anciens chiffres du reste direct sont invalidés jusqu'à recalcul**, en raison des puissances de 2 et 3 omises avant correction du script. |
| E2M (24 octobre) | Superposition zéros et premiers | 2 001 052 ordinates ; 1 912 998 intervalles de hauteurs sans transition et 88 055 transitions sur l'axe brut ; **mapping causal rétracté**. |
| Authentic transport (25 octobre) | Transports homogène/affine/énergie/absorption/miroir | A1–A9 sont conditionnels ou contre-modèles ; zéro fermeture nouvelle. |

Les **190 sous-dossiers directs de `research/`** archivent les campagnes historiques (E44, `tour10*`, rétrospectives et preuves de concept). Les **38 familles de `validation/`** contrôlent P4/zêta, KVM8, alignements et ablations. Leurs README originaux restent disponibles et leurs résultats ne sont pas convertis en théorèmes par cette consolidation.

### Index des ensembles d'expériences

- **E197–E244** : `e197_window_comparison`, `e198_transmissions_300`, `e199_increment_matrix_fibers`, `e200_arrival_fiber_hypotheses`, `e201_first_zero_contact_comparison`, `e202_cell_passage_restitution`, `e203_transition_rigidity_raccord`, `e204_three_towers_li_field`, `e205_counting_field`, `e206_prime_gap_ledger`, `e207_collective_contact_geometry`, `e208_on_regime_anchor`, `e209_regime_transport`, `e210_first_regime_change`, `e211_on_regime_induction_probe`, `e212_archaeology`, `e213_mixed_fibers`, `e214_tower_transport`, `e215_window_collective`, `e216_energy_raccords`, `e217_missing_property_probes`, `e218_global_tower_dominance`, `e219_prime_gap_zero_dna`, `e220_counting_channel_gap_contributions`, `e221_collective_compatibility`, `e222_frequency_extraction`, `e223_global_gap_invariant`, `e224_harmonic_restoring_law`, `e225_mirror_harmonic_balance`, `e226_xi_kernel_spectral_stability`, `e227_functional_equation_restoring_constraint`, `e228_zero_mode_stability`, `e229_prime_gap_harmonic_response`, `e230_terminal_closure_challenge`, `e231_contact_sign_closure`, `e232_two_gap_charge_closure`, `e233_six_beats_closure`, `e234_grammar_noncompensation`, `e235_two_gap_determinant`, `e236_raccord_additive_rigidity`, `e237_first_off_minimal_compensation`, `e238_exact_counting_closure`, `e239_first_zero_causality`, `e240_harmonic_current`, `e241_tower_coupling`, `e242_exact_signal_audit`, `e243_gap_synchronization`, `e244_amplitude_stable_sync`. Dossiers transversaux : `e224_e230_compiler_probe`, `e231_e238_euler_product_route`, `e231_e238_lean_closure_probes`.
- **E264–E352** : `E264_E300_LocalSynchronization`, `E301_AuditContradictoire`, `E302_THREE_ON_TRUE_3D_SYNCHRONIZATION`, `E303_THREE_ON_COLLECTIVE_BEATS`, `E305_FixedGapRaccords`, `E308_PrimeOnlyRadialRigidity`, `E309_PerGapSynchronizationDistinctHeights`, `E310_PrimeMusicAmplitudeStability`, `E311_SuccessiveModeExtraction`, `E312_SignalProgressionTranslation`, `E313_ConstantAmplitudeNeed`, `E321_GeneratedFrequencyMeetingPoints`, `E322_CountingReconstructionAroundLi`, `E323_SynchronizationMatrix`, `E324_ImposedAmplitudeNonCompensation`, `E325_JointGapTriple`, `E326_GoalAudit`, `E327_PrimeQuantitativeGrammar`, `E328_ThreeZerosAroundLi`, `E329_PrimeGapWindowsThreeZeros`, `E330_ThreeZeroResultant`, `E331_TenZeroResultant`, `E332_SuccessiveSumsSameGaps`, `E333_CountingFieldArchitecture`, `E334_InversePrimeSpectralReconstruction`, `E335_FirstZeroArithmeticAnchor`, `E336_LocalGlobalGapMatrix`, `E337_CountingPlane`, `E338_PrimeToCountingPlane`, `E340_GrammarWindow`, `E341_GrammarWindowQualification`, `E342_PrimeInversionThreeZeros`, `E343_GapInverseCountingPlane`, `E344_GrammarOperator`, `E345_HarmonicCollaborationFiveZeros`, `E345_E346_STABLE_TOWERS_REBUILD`, `E346_BilateralHarmonicRaccord`, `E347_OFF_NewHeight_E345_E346`, `E348_InequalityCandidates`, `E349_TwoMeetingInversion5000Gaps`, `E350_GrammarSpectralStability`, `E351_GapDemandStability`, `E352_ProjectionOnKnownZeros`.
- **Autres registres actifs** : `E371_ArchetypeB_Anatomy`, `E372_ClosureAttempts_ZeroFreeBand`, `E373_WeightedGrammarChannels`, `authentic_transport_causality`, `causal_advanced_validation`, `root_cause_validation`, `d1012_causal_validation`, `project_audit`, `audit_semantique`. Les programmes E353–E376 sont également directement sous le dossier `experiments/`.

## A4. Index des TDD et tests formels

**34 fichiers Lean contenant TDD dans leur nom ont été identifiés** dans le dépôt lors de l'inventaire Git (les logs et plans TDD ne sont pas compris). Registre primaire actif :
```text
TDD_ArithmeticCandidate.lean          TDD_ArithmeticFrequencyNecessity.lean
TDD_ArithmeticRefinement.lean         TDD_AstraDivisorMass.lean
TDD_AstraIncidenceFreedom.lean        TDD_AstraPrimeWeights.lean
TDD_CanonicalGrammarStability.lean    TDD_ContactErrorPropagation.lean
TDD_ContactInversion.lean             TDD_CriticalRemainderExponent.lean
TDD_CriticalRemainderIntegration.lean TDD_ExactFixedSpectralSignal.lean
TDD_FixedWindowGrammar.lean           TDD_FixedZeroSignal.lean
TDD_GrammarAnalyticSeparation.lean    TDD_GrammarChannelObstructions.lean
TDD_GrammarPotentialStability.lean    TDD_GrammarWeightedG4.lean
TDD_InterWindowComposition.lean       TDD_ONPhaseTransport.lean
TDD_RootCauseMirrorTransport.lean     TDD_SpectralWindowComposition.lean
TDD_ValidatedZeroMatching.lean       TDD_WindowGrammarStability.lean
authentic_transport_causality/TDD_AuthenticTransportCore.lean
authentic_transport_causality/TDD_TransportReductionAudit.lean
```
Ces 26 fichiers sont dans `formalization/RHV6Fresh/experiments/` (les deux derniers dans le sous-dossier). Les 8 autres sont dans `formalization/rh_gap_criterion/` et `research/tdd_true_off_zeta_only_20260913/` : séries `Round26FSFiberedPartnershipTDDRepair`, `Round27EFiberedPartnershipTDD`, `Round27GTwoBaseReflectedLaurentTDD`, `SemanticTransportClosure20260821/{FinalConditionalFirstReturnClosureTDD,ProgressiveFiberedFirstReturnClosureP2TDD,ProgressiveFiberedFirstReturnClosureP3TDD,ProgressiveFiberedFirstReturnClosureTDD}`, `TrueOffZetaOnlyTDD`.

Catégories de tests : **arithmétique/fréquence**, **grammaire/fenêtres**, **contact/inversion**, **reste critique et intégration**, **signaux exacts/projections**, **transport/mirroir**, **causalité/diviseurs/masses**, **routes historiques de première rupture**. Les résultats `project_audit/tdd_results.json`, `project_audit/README.md` et `authentic_transport_causality/BUILD_AND_AXIOMS.md` sont les sources des vérifications ciblées. Un PASS de TDD ne signifie pas que son hypothèse conditionnelle est vraie pour les véritables premiers.

## A5. Atlas des graphiques et figures

L'inventaire de l'arbre Git au 26 octobre recense **450 fichiers** sous extensions `.png`, `.svg`, `.jpg`, `.jpeg`, `.webp`, `.pdf` (certaines planches ont les deux formats PNG/SVG ; ne pas compter les deux comme expériences indépendantes). L'existence est vérifiée par l'arbre Git ; la correction physique de chaque tracé n'a **pas** été contrôlée image par image.

| Galerie / dossier sous `formalization/RHV6Fresh/experiments/` | Fichiers visuels | Sujet |
|---|---:|---|
| `E264_E300_LocalSynchronization/` | 51 | Tours, ON/OFF, sensibilité, contacts, compensation |
| `E302_THREE_ON_TRUE_3D_SYNCHRONIZATION/` | 18 | 3 Tours, contacts, li, écarts et reconstruction |
| `E303_THREE_ON_COLLECTIVE_BEATS/` | 18 | Battements, superposition, comptage |
| `e243_gap_synchronization/` | 14 | Contributions par écart |
| `E347_OFF_NewHeight_E345_E346/` | 13 | OFF à nouvelle hauteur et contrôles |
| `e207_collective_contact_geometry/` | 12 | Géométrie des contacts |
| `e244_amplitude_stable_sync/` | 10 | Amplitude ON stable et synchronisation |
| `E334_InversePrimeSpectralReconstruction/` | 9 | Reconstruction inverse |
| `E331_TenZeroResultant/` | 8 | Superposition de dix zéros |
| `authentic_transport_causality/` | 8 | **Schémas SVG**, pas de courbes quantitatives |
| `e208_on_regime_anchor/` | 8 | Ancrage ON |
| `e242_exact_signal_audit/` | 8 | Audit du signal exact |
| `E333_CountingFieldArchitecture/` | 7 | Architecture du comptage |
| `E342_PrimeInversionThreeZeros/` | 7 | Inversion trois zéros |
| `E345_E346_STABLE_TOWERS_REBUILD/` | 7 | Reconstruction de Tours stables |
| `e199_increment_matrix_fibers/` | 7 | Fibres et matrices |
| `e219_prime_gap_zero_dna/` | 7 | Grammaire des écarts et signatures |
| `E345_HarmonicCollaborationFiveZeros/` | 6 | Cinq zéros |
| `e198_transmissions_300/` | 6 | 300 transmissions |
| `e205_counting_field/` | 6 | Champ de comptage |
| `e209_regime_transport/` | 6 | Régime et transport |
| Autres dossiers et fichiers directs | Complément jusqu'à 450 | Voir chemins et README individuels |

Exemples de tracés nommés : `E264_A1_zeros_1_3_tours_individuelles`, `E268_fig_ON_vs_OFF_T1`, `E270_fig_contacts_contributions`, `E302/fig3_li_signaux`, `E303/fig7_comptage`, `e115_figA_analytic_plane_scaled`, `e115_figB_tower_log_view`, `e115_figC_normalized_axes`, `e364_e370_synchronized_views.png`, `e371_e376_reconstruction_audit.png`. Chaque chemin doit être interprété avec sa notice de campagne et ses hypothèses. **Une Tour ON normalisée peut être dessinée avec amplitude fixe ; le terme de comptage exact n'a pas la même enveloppe.** Les représentations circulaires isolées ne décrivent pas à elles seules le champ autour de `li(x)`.


## A8. Index exhaustifs (dans le dépôt de recherche privé)

Les trois registres suivants (`docs/RH_FIGURES_ATLAS_20261026.md`, `docs/RH_EXPERIMENTS_TDD_READMES_INDEX_20261026.md`, `docs/RH_E_NUMBERED_SCRIPTS_INDEX_20261026.md`) sont dans le dépôt de recherche privé et ne sont pas publiés ici.

## A9. Carte de navigation

- [README du dépôt](README.md) — point d'entrée.
- [README du build RHV6Fresh](formalization/RHV6Fresh/README.md) — commandes et statut.
- [Périmètre de publication](PUBLICATION_SCOPE.md) — ce qui est inclus et exclu.
- [Audit de solution](formalization/RHV6Fresh/AUDIT_SOLUTION_20261005.md) ; [Audit de fidélité aux maîtres](formalization/RHV6Fresh/AUDIT_FIDELITE_RHV6_vs_MAITRES.md).
- Dans le dépôt de recherche privé seulement : README des formalizations, des docs, des recherches, du code Python, des validations.

**Provenance et fidélité :** cette synthèse résulte de l'inventaire du tree `main` (8 698 fichiers, 117 README, 107 sous-dossiers d'expériences RHV6Fresh, 450 documents visuels, 34 fichiers Lean TDD par nom) et de la lecture des README principaux et audits ciblés. Elle n'implique **ni réexécution des 107 campagnes, ni examen individuel des 450 figures, ni certification nouvelle du build**. Les résultats divergents doivent être arbitrés par la source expérimentale corrigée, la signature Lean et le journal d'exécution, puis éventuellement par un rerun.
