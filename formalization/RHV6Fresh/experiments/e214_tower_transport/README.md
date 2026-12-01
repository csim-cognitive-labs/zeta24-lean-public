# E214 — transport global des Tours : quatre domaines d'abscisse

Script : `../e214_tower_transport.py` (3 s). Sorties : `e214_output.md` (8 PASS, 0 FAIL), `e214_arrivees_basses.csv` (299 passages ×
5 profondeurs : rapport en `x = 1`, support, seuil `x*`, inclusion sur `x ≥ 1`, sur `0 < x ≤ 1`, sur les premiers, rapport au premier
partagé, égalité des rapports en deux raccords), `e214_metrics.json`. Zéros : les 300 premiers zéros publiés (certifiés simples et ON
sous 543,09 hors Lean, E174). Les arrivées basses `β = 1/2 − d` sont HYPOTHÉTIQUES.

## Théorèmes (nouveaux, `Terminal/RegimeTransportAudit.lean`, axiomes standard)

| Domaine | Inclusion de la Tour `w` dans une Tour ON `z` | Théorème |
|---|---|---|
| `x ≥ 1` | `β_w ≤ 1/2` ∧ `‖ρ_z‖ ≤ ‖ρ_w‖` | `inside_large_iff` |
| `0 < x ≤ 1` | `1/2 ≤ β_w` ∧ `‖ρ_z‖ ≤ ‖ρ_w‖` | `inside_small_iff` |
| tout `x > 0` | `β_w = 1/2` ∧ supports ordonnés | `whole_tower_inside_iff` (historique) |
| premiers | inclusion en `x = 2` seulement (si `β_w ≤ β_z`) | `inside_primes_iff_at_two` |
| passage qui monte depuis ON | `x ≥ 1` ⟺ support ; `0 < x ≤ 1` ⟺ arrivée ON ∧ support | `passage_inclusion_split` |

Toute la conservation radiale vit dans la zone `0 < x < 1`, qui ne contient aucun premier et aucun entier `≥ 2`. Les deux limites
`x → 0+` et `x → ∞` contraignent les deux sens de l'inégalité des exposants ; sur `x ≥ 1` un seul sens subsiste, et il est déjà acquis
(`passage_entry_radial_le_half`).

![rapports et domaines](e214_fig_rapports_domaines.png)

Gauche : rapport `A_{n+1}/A_n` plat pour les zéros ON (écart ≤ 1e−9 sur `[1e−12, 1e12]`, 299 passages), égal à `|ρ_n|/|ρ_{n+1}| < 1`
(la hauteur monte) ; une arrivée basse hypothétique ne dépasse 1 que pour `x < x*`. Milieu : gros plan autour de `x = 1`, traits gris
aux premiers. Droite : `x* = (|ρ_e|/|ρ_l|)^{1/d} < 1` sur les 299 passages, toutes profondeurs.

![candidats](e214_fig_candidats.png)

## La vraie question

« Quelle propriété de ζ imposerait la platitude du rapport avant de savoir `β_{n+1} = 1/2` ? » Tableau des candidats historiques :
enroulement des contacts, captivité au raccord, orientation, charge de la grammaire, progression du premier partagé, inclusion sur
`x ≥ 1` ou sur les premiers : VRAIS pour toute profondeur (aveugles, théorèmes compilés pour toute position radiale). Invariance
d'amplitude, égalité des rapports en deux raccords, inclusion sur `0 < x ≤ 1` : ÉQUIVALENTES à `d = 0`, écartées (réduction immédiate à
la conclusion). Aucune propriété lue sur les premiers ou sur `x ≥ 1` ne peut porter la conservation : `inside_primes_iff_at_two` la
réduit à une condition de support en `x = 2`. GLOBAL_TOWER_TRANSPORT = NOT_PROVED.
