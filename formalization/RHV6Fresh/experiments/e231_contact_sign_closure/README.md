# E231 — contradiction de signe sur les contacts

![E231 — contradiction de signe sur les contacts](e231_fig_E_G.png)

Script : `../e231_contact_sign_closure.py` (451 s) ; sorties : `e231_output.md`, métriques JSON, données CSV. Paires hors ligne : HYPOTHÉTIQUES, jamais des zéros de ζ.

**Objet.** Déformation additive de la paire miroir hypothétique `1/2 ± d + iT` sur un écart, par rapport au témoin analytique
`d = 0` : `D_d(a, b) = −4∫_a^b x^{−1/2} cos(T log x)(cosh(d log x) − 1) dx = G_d − G_0` (Lean `Terminal/TwoGapWindow.lean`).

**Démontré (Lean).** `D_d` est paire en `d` et nulle en `0`. Son signe est OPPOSÉ à celui de `cos(T log x)` sur tout segment entre
deux annulations du cosinus ; il est strict pour `d ≠ 0` et `1 ≤ a < b` (`gapPairDeformation_nonpos_of_cos_nonneg`,
`_nonneg_of_cos_nonpos`, `_neg_of_cos_pos`).

**Mesures.** Sur 1344 écarts (six hauteurs `T₁` à `T₅₀₀₀`, quatre profondeurs, premiers de 2 à 1,9·10⁶) :
- identité fermée contre quadrature mpmath à `2·10⁻⁹` ;
- règle de signe vérifiée sur 53 712/53 712 segments ;
- ordre `d²` (rapport 4,0008) ;
- signe de `D` contre signe du reste ψ requis : même signe sur 0,586 des écarts (aucune corrélation) ;
- `|D|/|requis|` médian 2,7·10⁻² ;
- écarts à un seul segment : 0,304 ; à signe mixte : 0,696.

Contacts : `e` et `l` ont le même pas `π/T` et une translation rigide.

**Lecture.** Le signe de la déformation est fixé par la PHASE, donc par la hauteur. Il n'est contraint par aucune donnée
arithmétique de l'écart. Le complément `C' = C − D` restitue exactement chaque écart. Verdict : `E231_SIGN_CLOSURE=REFUTED` comme
fermeture (identité démontrée, contre-modèle de compensation libre).
