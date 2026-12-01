# E239–E241 — contre-modèles (2026-10-13)

Les arrivées et paires hors ligne sont HYPOTHÉTIQUES : jamais des zéros de ζ. Chaque contre-modèle réfute une IMPLICATION
candidate (« relation de courant ou de couplage ⟹ `d = 0` »), pas l'hypothèse de Riemann. CM1–CM9 (E231–E238) et les
contre-modèles E224–E230 (`Λ(s − δ)Λ(s + δ)`, noyaux positifs à zéros non réels, `F_δ`, matrice symétrique complexe) restent
valides et ne sont pas refaits.

| # | Route | Modèle | Ce qui est respecté | Restriction qui l'éliminerait | Nature |
|---|---|---|---|---|---|
| CM10 | E240 A, F3 | Arrivée `β ∈ ]0, 1/2[` à la hauteur du zéro suivant, grille paramétrée | fenêtre de phase, contacts = ligne × `λ`, `1 ≤ λ < e^{1/(2T²)}` (`parameter_grid_admissible`) ; `Q(C_k) = C_k^{2(β − 1/2)} ≠ 1` (`winding_admissible_current_free`, compilé) | une obligation imposant `Q(C_0) = Q(C_1)` | ⟺ but (`contact_current_transport_iff`) |
| CM11 | E241 F1 | Paire miroir `(d, −d)` à la hauteur `T` contre double ON | même partie croisée `2T` en tout point (`cross_current_mirror_eq_double`, compilé) ; verrou de phase de même hauteur | une lecture du courant total `4T cosh²` contre `4T` | caractérisation (`mirror_pair_current_eq_double_iff`) = `pair_modulus_sum` |
| CM12 | E241 flux | Double ON contre paire `d = 0,1` + complément réel `−(2cosh(dt) − 2)cos(Tt)` | même partie réelle sur toute la fenêtre (canal arithmétique, écart 6,7·10⁻¹⁶) ; courants différents (écart 38) | une identité arithmétique sur la partie conjuguée | inexistante : la formule explicite est linéaire en la partie réelle (E163 : canal antisymétrique absent) |
| CM13 | E239 | `regimeWitness` (premier zéro en ligne, jumeaux hors ligne ensuite) ; `Λ(s − δ)Λ(s + δ)` | premier membre ON, miroir, réalité sur la ligne, équation fonctionnelle | une loi transmettant l'état du premier événement | non structurelle : doit lire les poids exacts |

## Classement

- **Algébrique.** `Q = e^{2Δd t}`, `W` explicite, développement collectif : identités pour tout `(d, T)`.
- **Géométrique.** Contacts, phase, enroulement : vrais pour toute `β ∈ ]0, 1/2]` (CM10).
- **Arithmétique.** Le côté premier ne voit que `Re Σ x^ρ/ρ` ; le courant n'est pas une donnée arithmétique (CM12).
- **Analytique.** Seule une borne de croissance du complément d'exposant `< 1/2 + d` élimine CM10–CM12 (bande sans zéro, nature
  RH), comme CM1, CM4, CM7.
