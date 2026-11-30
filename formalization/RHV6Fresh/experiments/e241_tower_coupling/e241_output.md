# E241 — sortie

- W_{nm} = e^{(d_n+d_m)t}[T_m cos(ΔT t) + d_m sin(ΔT t)] (200 tirages) : PASS — 5.7e-14
- courant collectif = Σ_n Σ_m W_{nm}, diagonale comprise (familles de 2 à 5 modes) : PASS — 1.0e-13
- paire miroir de même hauteur : partie croisée = 2T pour toute d (mirror_cross_current_blind) : PASS — 2T₂ = 42.0441
- fenêtre ON–OFF–OFF–ON moins fenêtre ON–(double ON)–ON = (4T cosh²(dt) − 4T) + croisés avec a, b en e^{±dt} → cosh(dt) : toute la différence est paire en d : PASS — max|diff| = 144.576
- la fenêtre est invariante par d → −d (échange des deux membres de la paire) : PASS — 
- ON → OFF : la partie croisée lue aux contacts, au raccord et sur les deux écarts diffère de la référence ON dès d ≠ 0 (détection) ; elle vaut e^{−dt}[(T₁+T₂)cos + (−d)sin] (crossCurrent_symm_on_off) : enveloppe e^{dt} et phase arctan déjà lues par les contacts : PASS — 
- aucune identité aux contacts, aux passages ou sur les deux écarts ne FIXE d : les lectures sont des détecteurs (différence ≠ 0 ⟺ d ≠ 0), jamais des obligations
- formule explicite : le canal arithmétique (ψ − x) ne fixe que Re Σ x^ρ/ρ (somme LINÉAIRE des modes pondérés) ; le courant Im(S̄ S') est QUADRATIQUE et lit la partie conjuguée, absente du côté premier (E163 : canal antisymétrique absent de ζ) ; aucune identité de flux ne résulte de la grammaire ni de la formule explicite
- contre-modèle de flux : double ON et paire miroir d = 0,1 + complément réel −(2cosh(dt) − 2)cos(Tt) ont la même partie réelle sur toute la fenêtre (le canal arithmétique) et des courants différents : PASS — max|ΔRe| = 6.7e-16, max|ΔJ| = 38.04 ; le complément réel est libre sur fenêtre finie (CM1, CM7)
- inventaire D : 23 théorèmes de couplage, signatures exactes lues dans les sources : PASS — 
- aucun théorème de l'inventaire ne fixe la profondeur de l'arrivée sans la supposer : chacun est une identité vraie pour toute β, un détecteur, ou porte « même β » / « ON » en hypothèse : PASS — 
- F1 verrouillage de phase : seul horizontal_term_phase_lock relie deux phases, à MÊME hauteur ; la paire miroir le satisfait (contacts translatés, rotation constante) : aucune équation ne fixe d — REFUTED comme fermeture
- F2 verrouillage d'amplitude : successive_tower_ratio et central_amplitude_readings sont des identités vraies pour toute β ; l'égalité des rapports en deux raccords ⟺ même β (E216) ⟺ test C : CIRCULAR
- F3 confinement : F1 ∧ F2 ∧ grammaire (données sans d, E232) n'excluent pas le déplacement : contre-modèle = grille admissible + Q libre (winding_admissible_current_free) + charge non neutre lue mais non interdite
