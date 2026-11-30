# E244 : amplitude stable et synchronisation par écart

Aucun fichier Lean touché, rien de normalisé, 5000 zéros d'Odlyzko, premiers p < 2000 (303 écarts), canal lissé
(coefficient `−m/(ρ(ρ+1))` sur `x^ρ`, soit `−m/(ρ+1)` sur la densité `x^{ρ−1}`, conjugués inclus). Durée : environ 62 s.
Script : `e244_amplitude_stable_sync.py` ; sorties brutes : `e244_output.md`, `e244_metrics.json`.

## Objectif
Thèse de l'auteur à tester : « la synchronisation avec le zéro initial n'est possible qu'à amplitude stable (β = 1/2 fixé) ; seules les
fréquences (T) compensent les écarts de premiers relativement à li(x) ; des changements d'amplitude ne le peuvent pas ». On compare les
conséquences de la loi arithmétique vraie par écart (E243) sur un remplacement d'amplitude, de fréquence et de paire miroir, avec les mêmes
premiers, les mêmes coefficients (recalculés au nouveau point) et les mêmes écarts.

## Méthode
Cible par écart `C_n = R(p_{n+1}) − R(p_n)`, `R(x) = Σ_{m<x} Λ(m)(1 − m/x) − fond` (fond : `x/2 − log 2π −` terme des zéros triviaux).
Loi : `C_n = Σ_ρ 2 Re[ −Δ_{ρ,n}/(ρ+1) ]`, `Δ_{ρ,n} = (e^{ρ b} − e^{ρ a})/ρ`, `a = log p_n`, `b = log p_{n+1}`.

## T1 : loi par écart (PASS)
Erreur relative médiane 1,6e−3 ; |C_n| médian 2,39e−2 ; erreur médiane 3,2e−5 ; max 0,33 (uniquement aux petits premiers p = 2, 3, 5, 7, 13,
troncature à 5000 zéros) ; 95e centile des erreurs par écart sert de référence « erreur de la loi ».

## T2 : remplacement d'UN zéro (k = 2, 10, 100), coefficient recalculé (PASS pour les trois familles)
Défaut `Δ_n = loi_modifiée − loi_authentique` par écart. Critère : rapport médian |Δ_n| / (erreur de la loi au même écart) > 10 ; minimum
sur variantes et k : amplitude (β = 1/4) 17 ; fréquence (β = 1/2, T+0,1 / T+0,5 / T+demi-espacement) 13 ; paire miroir (1/4, 3/4 à T, poids 1+1
ou 1/2+1/2) 39. Pour k = 10, β = 1/4 : max|Δ| = 2,17e−2, RMS = 6,2e−3, soit 0,26 du |C_n| médian et 0,79 de la contribution authentique du zéro
10 ; T+0,1 : RMS 4,8e−3 (0,20 ; 0,62) ; paire 1+1 : RMS 3,3e−2 (1,39 ; 4,27). Pente log-log de |Δ| en x : +0,06 à +1,02 (positive : le défaut
croît relativement au fond ; k = 100 : +0,66 à +1,02). Les défauts diminuent avec k (zéros de plus grande hauteur, coefficient en 1/|ρ|²).
**Asymétrie** : par unité de déplacement |Δρ|, T+0,1 donne un RMS environ 2 fois celui de β = 1/4 (k = 10 : 4,8e−2 contre 2,5e−2) : différence
de magnitude seulement. L'identité exclut toute substitution, pas spécifiquement un changement d'amplitude.

![](fig1_defauts_par_ecart.png)

## T3 : compensation hypothétique du défaut d'amplitude (k = 10), G = 12, 24, 36 écarts autour de p ≈ 500
K = G et K = 2G autres zéros (les plus proches en hauteur) ; ajustement non linéaire par moindres carrés (plusieurs départs).
- Dans la fenêtre : fréquence seule (β = 1/2, ΔT_j libres, |ΔT| ≤ 0,2) résidu relatif médian 3,5e−6 ; amplitude seule (T fixé, β_j libres)
  4,6e−5 ; coefficients libres ~1e−13 à 1e−15. Les trois familles ajustent la fenêtre (K ≥ G paramètres pour G équations) : la fréquence seule
  ajuste mieux que l'amplitude seule dans la fenêtre (facteur ~10).
- Transport sur les 36 écarts suivants : fréquence seule résidu médian 1,53 (min 0,67 ; deux cas sur six sous 1, 0,67 et 0,77, les quatre autres au-dessus : 1,23 à 2,12) ; amplitude seule 3,34
  (min 2,67) ; coefficients libres 3,04. **Aucune famille ne transporte.** Le seul net avantage de la fréquence est un résidu moindre (pire en
  moyenne que ne rien corriger : 1,5 > 1), sans aucun transport au sens d'une annulation.
Verdict : « seules les fréquences compensent » n'est pas confirmé : la fréquence ajuste mieux dans la fenêtre, mais ne compense rien hors de la
fenêtre ; amplitude, fréquence et coefficients libres échouent tous au transport. (Ajustement hypothétique, aucun vrai zéro.)

![](fig2_ajustement_et_transport.png)

## T4 : contre-modèle β_l = 1/4 (départ zéro 1 ON, arrivée T_2 = 21,0220)
Phase arctan(T/β) − arctan 2T = 0,01189 ∈ [0, 1/(2T) = 0,02378[ ; λ = 1,000566 ∈ [1, e^{1/(2T²)} = 1,001132[ ; contacts = contacts de ligne × λ
(égalité à 1e−12) ; emboîtement C_k(l) < C_k(e) pour tous k ≥ 0 testés (rapports de 0,052 à 0,898 pour k ≥ 1). Tous les contrats réduits sont
satisfaits : ils sont aveugles à β. Côté arithmétique, remplacer le zéro 2 par 1/4 + iT_2 laisse un défaut RMS = 1,6e−2 (0,66 du |C_n| médian),
médiane |Δ|/erreur_loi = 2,6e2 : nul n'est le reste reconstruit. Cela montre seulement qu'un point de remplacement n'est pas un zéro de ζ ;
rien sur le zéro authentique.

![](fig3_contremodele_quart.png)

## T5 : reclassification des anciens T5a/T5b d'E243
(a) R² de C_n (lissé, N = 300) : somme linéaire 0,802 ; intensité quadratique |ΣΔ|² 0,0001 ; somme croisée (battements) projetée linéairement
0,003 ; ajouter l'intensité à la somme linéaire gagne 0,0004. Canal ψ brut : 0,852 ; 0,414 ; 0,096 ; gain 0,006. Verdict :
QUADRATIC_INTENSITY_AS_DIRECT_CORRECTION = REFUTED (l'intensité n'est pas la correction directe ; les battements ne sont pas réfutés comme
structure).
(b) Contacts, N = 1000 : corrélation de la somme sur les zéros à contact dans l'écart avec C_n : +0,549 (lissé), +0,671 (ψ brut). Hasard non
stratifié : +0,870 ± 0,004 et +0,916 ± 0,007 (biais de sélection par la hauteur : les contacts retirent les zéros bas). Hasard STRATIFIÉ par
hauteur (20 tranches, 40 tirages) : +0,631 ± 0,032 (z = −2,6) et +0,783 ± 0,017 (z = −6,7). Après stratification, le sous-ensemble à contacts
n'est pas meilleur, il est même moins corrélé : CONTACTS_STRATIFIED = NOT_SPECIFIC.

![](fig4_intensite_quadratique.png)
![](fig5_contacts_stratifies.png)

## Tableau des verdicts
| Clé | Valeur |
|---|---|
| PER_GAP_LAW | PASS |
| AMPLITUDE_CHANGE_BREAKS_RECONSTRUCTION | TRUE |
| FREQUENCY_CHANGE_BREAKS_RECONSTRUCTION | TRUE |
| MIRROR_PAIR_BREAKS_RECONSTRUCTION | TRUE |
| FREQUENCY_ONLY_COMPENSATION_TRANSPORTS | FALSE |
| AMPLITUDE_ONLY_COMPENSATION_TRANSPORTS | FALSE |
| COUNTERMODEL_QUARTER_SATISFIES_CONTRACTS | TRUE |
| QUADRATIC_INTENSITY_AS_DIRECT_CORRECTION | REFUTED |
| CONTACTS_STRATIFIED | NOT_SPECIFIC |

## Conclusion
Tout remplacement d'un zéro authentique (amplitude, fréquence ou paire miroir) casse la reconstruction par les premiers de ζ ; le défaut ne
distingue pas amplitude et fréquence par la nature, seulement par la magnitude. La thèse « seules les fréquences compensent » n'est pas
corroborée : la fréquence seule ajuste un peu mieux dans la fenêtre, mais aucune famille ne transporte. Le contre-modèle β = 1/4 satisfait tous
les contrats géométriques (aveugles à β) et ne reconstruit pas le reste. Un point remplacé n'est pas un zéro de ζ ; la famille authentique de ζ
reconstruit le reste par théorème, quelles que soient ses positions. Ceci ne ferme ni RH ni le but :399.

## Lean (2026-10-13) : module fermé, sonde de fermeture du but `:399`, contrôle TDD
`Terminal/AmplitudeStableSynchronization.lean` (14 théorèmes, 2 objets `memberDensity`, `AmplitudeStableSync`, importé ; chaîne non
modifiée, axiomes standard) : contrat `AmplitudeStableSync p` (densité du membre atteint d'amplitude égale à celle du départ en toute
abscisse) ⟺ rapport des densités de module 1 (`frequency_only_iff`) ⟺ `β_l = β_e` (`amplitudeStableSync_iff`) ; départ ON + contrat ⟹
`radialFactor = 1` (`amplitudeStableSync_closes`) ; contrat sur tous les passages qui montent depuis un membre ON ⟺ RH sous l'ancre
(`amplitudeStable_law_iff_riemannHypothesis`, `amplitudeStable_history_law_iff_riemannHypothesis`) ; tout remplacement d'un point par un
autre ne reconstruit pas (`replacement_not_reconstruct`, instances `amplitude_change_not_reconstruct`, `frequency_change_not_reconstruct`) ;
la représentation exacte ne mentionne aucune position (`authentic_family_reconstructs_any_radial`).
Sonde `ProbeE244_AmplitudeStable.lean` (hors build, hypothèses exactes de `radial_conservation_anchored`) : tout ce qui précède en
contexte, but inchangé `⊢ radialFactor ⟨p.zLaterMember, hL⟩ = 1` (`ProbeE244_AmplitudeStable.out.txt`). Contrôle TDD
`probe_ProbeE244_control` : le contrat en hypothèse ferme le corps. Le contrat de l'auteur est le but écrit sur les densités ; il n'est
dérivé d'aucun théorème ; le but `:399` est fidèle au verrou et reste inchangé (aucune définition modifiée).
