# E142, candidat différentiel — Réponse radiale aux poids premiers (auteur, 2026-10-01)

Numérotation : livrée sous le nom E141 ; dans la numérotation finale de l'auteur c'est un candidat prédicteur de E142 (voir `e141_e145_change_predictor.md`).

Code : `RHV6Fresh/Terminal/PrimeWeightResponse.lean`. Aucune prémisse ajoutée, aucun membre hors ligne posé.

## Protocole

Famille construite d'abord, coefficients premiers dérivés ensuite, zéro suivi, `dβ/dε` comparé à `dT/dε` en `ε = 0`.

## Résultats compilés

| Direction | Famille | Coefficients premiers | Réflexion par rapport à la ligne | `dβ/dε` | `dT/dε` | Théorème |
|---|---|---|---|---|---|---|
| verticale | `ζ(s − iε)` | `Λ(n)·n^{iε}`, module `Λ(n)` | conservée | `0` | `1` | `weightFamily_member_response`, `vertical_direction_keeps_reflection` |
| facteur du monde de contrôle | `ζ(s − ε·c)` | `Λ(n)·n^{ε·c}`, module `Λ(n)·n^{ε·Re c}` | non conservée si `Re c ≠ 0` | `Re c` | `Im c` | `weightFamily_member_response`, `weightFamily_weight_norm` |
| réelle sur la ligne, membre simple en ligne | `Ξ + ε·Φ` | non définis en général | conservée | `0` | `Φ(ρ)/Im Ξ'(ρ)` | `reflection_direction_response`, `engaged_member_reflection_response` |
| même direction, fonction fixe sans premiers | `regimeWitness + ε·Φ` | aucun | conservée | `0` | `Φ(ρ)/(2465/128)` | `regimeWitness_reflection_response` |

Dans la famille par déplacement : réponse radiale nulle ⟺ module de chaque poids conservé (`weightFamily_radial_zero_iff_weight_modulus`).

## Verdict

L'annulation de la réponse radiale au premier ordre vient de la réflexion et de la simplicité du membre en ligne. Elle ne lit aucun poids premier ; elle tient pour `regimeWitness`, dont le régime change au membre suivant. Elle suppose le membre suivi déjà en ligne : sur l'arrivée, elle demande que l'arrivée soit en ligne. Elle ne donne pas `G_β(T) = 1/2`.

## Non compilé

- Existence de la courbe de zéros (fonctions implicites).
- Hamburger (1921) : une série de Dirichlet qui vérifie l'équation fonctionnelle de `ζ` est un multiple de `ζ` ; aucune direction de déformation des coefficients ne conserve donc toute la structure.
- Comportement à un membre multiple en ligne (seul lieu où une déformation qui conserve la réflexion peut faire quitter la ligne).
