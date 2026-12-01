# E234 — non-compensation par la grammaire

![E234 — non-compensation par la grammaire](e234_fig_F.png)

Script : `../e234_grammar_noncompensation.py` (1 s) ; sorties : `e234_output.md`, métriques JSON, données CSV. Paires hors ligne : HYPOTHÉTIQUES, jamais des zéros de ζ.

**Objet.** Canal lissé, le seul où une borne du complément est démontrée. Première rupture hypothétique : le zéro `j` est
remplacé par une paire. Complément requis : `C_d = R − historique − B_d`. L'ensemble admissible est construit UNIQUEMENT depuis
des théorèmes : `C_auth = {|ΔQ| ≤ budget(T_j)(a + b)}` (`tail_window_increment_bound`).

**Mesures.** 224 cas (`j` ∈ {2, 100, 300, 1000}, sept fenêtres de 2 à 1,9·10⁶, `d` de 0,05 à 0,4). Le rapport
`(|ΔQ_vrai| + |déplacement requis|)/borne` vaut au plus 0,119, médiane 1,0·10⁻⁴. Les deux grandeurs suivantes sont des
estimations externes, non certifiées :
- le budget au-delà de `T₅₀₀₀` (densité de Riemann–von Mangoldt) ;
- `ΔQ_vrai`, tronqué à 5000 zéros.

**Lecture.** `C_auth` démontré contient le complément de toute paire testée. La queue `Q' = Q_vrai + déplacement` est un
contre-modèle de compensation qu'aucun théorème n'exclut. Dans le canal de comptage, aucune borne n'est compilée
(`C_auth = ℝ²`). Un `C_auth` qui exclurait la paire exigerait une borne de la queue d'exposant `< 1/2 + d`. Verdict :
`E234_NONCOMPENSATION=REFUTED`.
