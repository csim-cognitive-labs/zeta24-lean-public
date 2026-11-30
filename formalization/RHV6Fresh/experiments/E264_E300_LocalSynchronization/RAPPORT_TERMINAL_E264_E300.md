# Rapport terminal E264–E300 — synchronisation locale des 300 zéros, rigidité radiale, théorème 399 (2026-10-14)

Documents : `README_E264_E267.md` (matrice, reconstruction, par zéro, conjoint, contributions partielles), `README_E268_E288.md`
(première arrivée OFF, rigidité, contacts, campagne E271–E288, sensibilité radiale E274bis), `README_LEAN_C126.md` (module Lean, sonde,
contrôle TDD, audit « non aveugle à β »), `E289_enonce_analytique.md`, `E290_audit_premisses.md`, `AUDIT_CONTRAINTES_C126.md`.
Données : `data/e264_matrix.npz`, `E264_matrice/e264_cells.csv.gz`, `E265_reconstruction/e265_errors_per_gap.csv`,
`E267_conjoint/e267bis_partial_contributions.csv.gz`, `E271_E288_campagne/e274bis_dC_dbeta_300x1000.csv.gz`, etc. Figures : `figures/`,
`figures_E268_E288/` (28 figures PNG + SVG). Statut des zéros : 1–3 démontrés ON dans Lean ; 1–300 certifiés ON et exhaustifs hors Lean
(Arb, E174) ; 301–5000 numériques publiés (Odlyzko), utilisés pour la queue. Formule utilisée partout (correction de l'auteur) :
`C_j(a,b) = −2∫_a^b t^{β_j−1}cos(T_j log t)/log t dt = −2 Re[Ei(ρ_j log b) − Ei(ρ_j log a)]` (égalité vérifiée à 2e−29 et 6,7e−14).

## Réponses aux douze questions
1. **Contribution de chacun des 300 zéros à chaque écart** : matrice `C_{j,n}` 300 × 1000 (référence 5000 × 5000), précision 8e−14
   contre mpmath ; contributions partielles `C_j(p_n, x)` (10 positions, 200 écarts), densité `D_j(x)`, changements de signe `x_{j,k}`.
   Aucun écart n'est dominé par une Tour (part > 50 % : 0/1000 ; part dominante médiane 0,005) ; part d'énergie du zéro 1 : 1,3 %.
2. **Combinaison locale** : somme linéaire (linéarité 1e−28), compensation interne `|Σ| < max|C|` sur 8,6 % des écarts, annulation
   `|Σ|/Σ|C|` médiane 0,05 ; corrélation des lignes médiane 0,0004 (seuls les voisins en hauteur `ΔT < 1` corrèlent) ; aucun groupe.
3. **Précision de reconstruction par troncature** (canal J, médiane de `|E_n^{(N)}|`) : N = 300 → 0,020 (50 écarts) / 0,28 (1000) ;
   N = 5000 → 2,7e−3 (50), 1,3e−2 (300), 4,5e−2 (1000), 0,19 (5000 écarts) ; résolution `π/T_5000 = 5,8e−4` en log x, la loi est
   vérifiée jusqu'à p ≈ 1373 et au-delà le reste de troncature domine (Gibbs de bord). Canal lissé (loi démontrée) : 3,4e−5 (1000 écarts).
   Convention : seul le milieu des sauts est cohérent (1,5e−3 contre 0,500) ; aucun résidu transféré d'un écart à l'autre (1e−14).
4. **Contacts, phases, contributions** : relations exactes démontrées : `∂_b C = e^{ρb}/b`, `Re = e^{βb}cos(Tb)/b`
   (`marginal_contribution_re`), zéros de la densité `x_k = exp((π/2+kπ)/T)` (hauteur seule), contact de phase `C_k` décalé de
   `−arctan(β/T)/T` (`contact_vs_densitySignChange`, 3e−15), croisements de li `X_k` distincts (`≈ π/(2T)` de `C_k`) ; signe de
   `C_{j,n}` = `−cos(T log m)` sur 100 % des écarts résolus ; enveloppe `|C|√p log p/g ≤ 2`. Trois familles de points disjointes.
5. **Contraintes locales indépendantes** : télescopage, enveloppe, dérivée, signe marginal, facteur hyperbolique, synchronisation
   locale, résidu = queue, rigidité, sensibilité radiale, théorème A, inversion : toutes indépendantes de RH et vraies pour toute `β`.
6. **Retrouver `(β, T)` depuis les signatures individuelles** : OUI (`local_contribution_rigidity`, `density_radial_injective`,
   `radial_inversion_two_points` ; numérique : rang 2 dès 2 écarts, conditionnement 7,2 → 1,2, inversion exacte à 2e−15 pour
   β = 1/2, 0,25, 0,4). Identifier n'est pas contraindre : β = 1/4 est retrouvé aussi sûrement que 1/2.
7. **Depuis la reconstruction totale** : OUI si la famille est complète et connue hors du membre cherché (unicité spectrale compilée,
   `recovers_member`) ; NON sur une fenêtre finie à famille inconnue (ajustements faux à 1e−14 dans la fenêtre, résidu > 1 hors
   fenêtre) ; sept hypothèses supplémentaires listées dans `README_E268_E288.md` (E269c).
8. **Première arrivée OFF** : modification locale non nulle sur 100 % des écarts dès d = 0,01 (facteur hyperbolique exact,
   `countingGapTerm_mirror_pair`) ; violation de la reconstruction seulement sous « autres contributions inchangées »
   (remplacement, `replacement_not_reconstruct`) ; AUCUNE contradiction mathématique : une famille authentique reconstruit par théorème
   quelles que soient ses positions ; le monde témoin `W_δ` satisfait la loi locale avec ses poids (erreur 0,0025, identique à ζ).
9. **Formulation définitive de C126** : `E289_enonce_analytique.md` ; Lean `localSynchronization` (chaque écart, tous les zéros),
   `localResidual_eq_tail`, `local_contribution_rigidity`, `countingGapTerm_radial_hasDerivAt`, `density_radial_injective`.
10. **C126 ferme-t-elle 399 ?** NON. Les maillons « contributions → synchronisation exacte → rigidité » sont démontrés pour toute
    position radiale ; le maillon « ⟹ β = 1/2 » est la lecture ON de l'arrivée (`LocalOnScale`), équivalente au but et, quantifiée
    sur les passages d'historique ON, à RH (`local_on_law_iff_riemannHypothesis`). Contrôle TDD : cette lecture en hypothèse ferme le corps.
11. **Contre-modèle / prémisse manquante** : tout point `β ≠ 1/2` satisfait les trois maillons ; le monde témoin satisfait la loi
    locale ; la prémisse manquante est le théorème B de l'auteur (égalité des densités individuelles appropriées entre deux Tours
    successives), non dérivé, ⟺ but. C126 n'apporte aucune information indépendante de la formule explicite et de l'unicité spectrale
    déjà compilées (`AUDIT_CONTRAINTES_C126.md` ; « 125 contraintes » n'existe pas, SEM §12 en compte 136).
12. **État réel de la preuve RH dans Lean** : `lake build RHV6Fresh` EXIT=1, une erreur, `DemonstrationChain.lean:399`
    (`radial_conservation_anchored`, but `radialFactor ⟨l⟩ = 1` sous `hBelow`), signature inchangée ; `SORRY=0`, `ADMIT=0`, axiomes
    standard ; `riemannHypothesis_terminal` conditionnel à ce but ; RH_FOUND = FALSE.

## Tableau des verdicts
| Objet | Résultat mathématique | Résultat expérimental | Statut Lean |
|---|---|---|---|
| Contributions individuelles | intégrale exacte `−2∫ t^{β−1}cos(T log t)/log t`, télescopage, enveloppe, dérivée, signe, sensibilité radiale, inversion de β | 300 × 1000 (réf. 5000 × 5000), 8e−14 ; formule de l'auteur = Ei à 2e−29 ; `∂C/∂β` fermé = différence finie 1,5e−9 | FERMÉ (`countingGapTerm`, `zeroLocalContribution_eq_real_integral`, `countingGapTerm_radial_hasDerivAt`, `radial_inversion_two_points`) |
| Contributions collectives par écart | somme sur tous les zéros = incrément du reste ; résidu fini = queue | J : 1,3e−2 médian (300 écarts, 5000 zéros) ; ψ : 3,4e−5 ; 0 Tour dominante ; annulation 0,05 | FERMÉ canal lissé (`localSynchronization`, `localResidual_eq_tail`) ; canal J non formalisé |
| Contacts | `x_k` (hauteur seule), `C_k` (décalage `−arctan(β/T)/T`), `X_k` distincts ; signe = cos de la phase | trois familles disjointes (1e−6), décalage 3e−15, signe 100 % | FERMÉ (`realCountingDensity_eq_zero_iff`, `contact_vs_densitySignChange`, `marginal_contribution_re`) |
| Synchronisation locale C126 | identité vraie pour toute β ; reformulation de la formule explicite + unicité spectrale | vérifiée écart par écart, dans ζ et dans `W_δ` | FERMÉ (toute β) ; aucune contrainte indépendante |
| Rigidité radiale | identifiabilité individuelle (théorème A) démontrée ; théorème B (conservation au passage) non dérivé | inversion exacte pour β = 1/2, 0,25, 0,4 ; depuis le signal total : conditionnel (7 hypothèses) | A FERMÉ (`density_radial_injective`) ; B = but `:399` |
| Exclusion OFF | remplacement/insertion exclus ; membre authentique OFF non exclu | ΔC ≠ 0 partout ; aucune contradiction ; `W_δ` contre-modèle | `replacement_not_reconstruct` ; `OFF_MATHEMATICAL_CONTRADICTION = NONE` |
| Théorème 399 | lecture ON de l'arrivée ⟺ but ⟺ RH quantifié | sonde : même but ; contrôle TDD : contrat en hypothèse ferme | OUVERT (`:399`, EXIT=1, signature inchangée) |
| Fermeture RH | conditionnelle au but | — | `riemannHypothesis_terminal` conditionnel ; RH_FOUND = FALSE |
