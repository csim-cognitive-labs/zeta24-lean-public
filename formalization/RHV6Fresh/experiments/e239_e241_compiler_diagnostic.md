# E239–E241 — diagnostic du compilateur (2026-10-13)

1. **Modules.** `Terminal/HarmonicCurrentTransport.lean` (18 théorèmes, 5 objets) et `Terminal/HarmonicCrossCurrent.lean`
   (15 théorèmes, 1 objet) compilent seuls (EXIT=0, axiomes standard) et sont importés par `RHV6Fresh.lean` après
   `TwoGapWindow`. `DemonstrationChain.lean` n'est pas modifié.
2. **Build.** `lake build RHV6Fresh` : EXIT=1, une seule erreur `DemonstrationChain.lean:399:81` (unsolved goals), but
   `⊢ radialFactor ⟨p.zLaterMember, hL⟩ = 1`, signature `643740d74406` inchangée. Le but est posé sous `hBelow : β_l < 1/2`
   par `refine absurd ?_ (ne_of_gt hLambda)` : il équivaut à `False` (diagnostic E224–E230, non refait).
3. **Sondes hors build** (compilées seules par `lake env lean`, journaux `*.out.txt`), en-tête identique à
   `radial_conservation_anchored`, aucune hypothèse ajoutée :
   - `e239_first_zero_causality/ProbeE239_FirstZero` : mode borné et courant plat du premier zéro, transport depuis le premier
     et depuis le départ (caractérisations) ; but inchangé ;
   - `e240_harmonic_current/ProbeE240_TwoContactCurrent` : but RÉÉCRIT exactement en
     `currentRatio (zeroDepth e) (zeroDepth l) (log C_0) = currentRatio … (log C_1)` par `contact_current_transport_iff` ;
     `two_point_current_iff_norm_ratio` et `currentRatio_eq_tower_ratio_sq` en contexte ;
   - `e241_tower_coupling/ProbeE241_Coupling` : courant croisé départ / arrivée, paire miroir aveugle, courant collectif,
     contre-modèle d'enroulement ; but inchangé.
   Chaque sonde : une seule erreur `unsolved goals`.
4. **Classement.** Blocage mathématique, pas d'implémentation : aucune identité de courant ne lit la position radiale de
   l'arrivée sans être le but lui-même (E240 C/E) ou une réécriture d'une égalité déjà classée (E216). Première flèche non
   démontrée inchangée : borne indépendante des zéros du complément collectif d'exposant `< 1/2 + d`.
