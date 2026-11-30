# E231–E238 — diagnostic du compilateur (2026-10-13)

1. **Build.** `lake build RHV6Fresh` donne EXIT=1 et une seule erreur, `DemonstrationChain.lean:399:81` (unsolved goals),
   signature `643740d74406`, identique à la livraison E224–E230. Le nouveau module `Terminal/TwoGapWindow.lean` est importé par
   `RHV6Fresh.lean` et compile seul (EXIT=0). La chaîne n'est pas modifiée.
2. **But.** `⊢ radialFactor ⟨p.zLaterMember, hL⟩ = 1`. Il est posé par `refine absurd ?_ (ne_of_gt hLambda)` sous
   `hBelow : β_l < 1/2`, donc il équivaut à `False` dans son contexte (diagnostic E224–E230, non refait).
3. **Sondes.** Neuf sondes hors build, `experiments/e231_e238_lean_closure_probes/`, une par route plus la route eulérienne. Toutes
   ont le même en-tête que `radial_conservation_anchored` (ancre `h₁`, passage `p`, `hE`, `hV`, `hOn`, `hHist`) et la même réduction
   au facteur radial. Chacune a été compilée seule avec `lake env lean` ; les journaux sont dans `*.out.txt`. Résultat :
   - huit sondes : erreur unique `unsolved goals`, but `radialFactor ⟨p.zLaterMember, hL⟩ = 1` ;
   - la sonde E232 : but `(1/2 − rZeroRadialPosition p.zLaterMember) * Real.log (↑3 ^ 2 / (↑2 * ↑5)) = 0`, réécriture exacte du
     but par `windowCharge_log_eq_zero_iff`.

   La seule erreur d'élaboration rencontrée (E234, arguments implicites `a`, `b` de `tail_window_increment_bound`) a été corrigée
   par `@` ; le journal final ne contient que le but.
4. **Hypothèses vérifiées.** Aucune sonde n'ajoute d'hypothèse au-delà de celles de `radial_conservation_anchored`. Les faits
   composés sont des théorèmes fermés du dépôt, introduits par `have`.
5. **Existence de la fenêtre canonique dans Lean.** `RegimeCell` (`Terminal/RegimeCell.lean`) est une STRUCTURE : quatre membres
   consécutifs, `T_a < T_e = T_l < T_b`. Les éléments suivants ne sont pas compilés :
   - son existence à partir d'une arrivée basse ;
   - le fait que les membres extérieurs `a` et `b` soient ON : seul `a`, le départ, l'est par `hOn`, et `b` est un membre futur
     quelconque ;
   - la consécutivité `l → l*`, car la fibre peut contenir deux points ou plus (E177, E213).

   Les identités de la fenêtre sont donc énoncées sur des paramètres `(d, T, p, q, r)` et non sur une cellule déjà construite.
6. **Ce que chaque route a composé.** Voir `e231_e238_lean_closure_probes/README.md`. Aucune propriété composée ne lit la position
   radiale de l'arrivée sans être le but lui-même : la charge (E232) en est une réécriture exacte, les autres sont vraies pour toute
   `β` ou sont des caractérisations.
7. **Classement du but.** C'est un blocage mathématique (aucun fait acquis n'exclut `hBelow`), pas une erreur d'implémentation. La
   première flèche non démontrée reste la même : une borne indépendante des zéros du complément collectif, d'exposant `< 1/2 + d`
   (bande sans zéro au-dessus de `T_e`), ou une lecture de la ligne indépendante de la position des zéros.
