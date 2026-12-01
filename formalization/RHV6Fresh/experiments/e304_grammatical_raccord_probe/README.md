# E304 : théorèmes A et B de l'auteur — saut collectif à l'événement premier, contacts partagés, condition de ligne (2026-10-15)

Module compilé dans le build principal : `RHV6Fresh/Terminal/GrammaticalRaccordJump.lean` (13 théorèmes, axiomes standard, importé par
`RHV6Fresh.lean`). Seconde livraison : chaîne modifiée, but réduit à la séparation stricte à l'occurrence du membre atteint (`:400`, signature 29bba26d88ce ; condition suffisante, non ⟺ RH, non dérivée).

Sonde (première livraison, SUPPRIMÉE à la seconde sur instruction de l'auteur, réintégrée dans `Terminal/DemonstrationChain.lean` avec tous ses théorèmes ; historique dans git) : `ProbeE304_GrammaticalRaccord.lean`, compilée seule
(`lake env lean experiments/e304_grammatical_raccord_probe/ProbeE304_GrammaticalRaccord.lean`), sortie brute
`ProbeE304_GrammaticalRaccord.out.txt`. Hypothèses exactement celles de `radial_conservation_anchored`. En contexte : théorème A à
l'occurrence du membre atteint (`collective_jump_at_arrival_occurrence`), complément forcé sur le paquet de hauteur de l'arrivée
(`complement_forced_at_prime_event`), théorème B forme exacte (`contact_eq_line_iff_onLine`), contacts consécutifs partagés
(`shared_consecutive_contacts_same_member`), admissibilité de toute `β ≤ 1/2` (`grammar_contacts_admit_any_radial`), profil du passage,
`λ > 1 ⟺ β_l < 1/2`. Résultat : `unsolved goals`, but `⊢ radialFactor ⟨p.zLaterMember, hL⟩ = 1`, inchangé. Aucun `sorry`, `admit`, axiome.

Contrôle TDD (`probe_ProbeE304_control`) : la condition de ligne sur UN contact de l'arrivée, posée en hypothèse, ferme le corps
(caractérisation, jamais une preuve).

## Portée
- Théorème A : identité vraie pour la famille authentique telle qu'elle est, sans hypothèse radiale ; elle nomme l'unique entrée des poids
  exacts `Λ(p) = log p` dans la famille des zéros, elle ne borne rien.
- « Les contacts doivent être les mêmes » : impossible entre zéros distincts (démontré : deux contacts consécutifs partagés ⟹ même membre).
- Théorème B « condition de contact ou de phase » : caractérisation du but ; la grammaire ne l'impose pas (contre-modèle `β = 1/4`).
- Reste à faire : une inégalité démontrée sur les poids exacts, fausse dans `ζ(s−δ)ζ(s+δ)`, bornant le complément au saut d'exposant
  `< 1 − β_l`.

## Vérifications des expériences OFF (demande de l'auteur, voir audit §83)
Hauteur de l'OFF hypothétique (109 scripts E094–E303) : 70 à la hauteur d'un ON de ζ, 23 mondes témoins entiers, 16 à hauteur nouvelle
(milieu), 11 sans hauteur. Normalisation (88 scripts) : 19 brutes, 26 par `√x`, 16 rapports `x^{Δβ}`, 24 lectures sans normalisation
(5 sans `β`), 3 aveugles par énergie propre (E154 `Tr`, E187 §6, E284 (i)), annoncées comme telles.
