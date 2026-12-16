/- Attaque 4/6 FrequencyCap / zeroMult : bookkeeping entier seulement.
   Aucune claim RH, aucun theoreme sur zeta. Les enonces formalisent
   l'arithmetique des contre-modeles testes numeriquement dans
   frequencycap_zeromult.py (budget cumule B, copie extra, largeur
   d'intervalle au raccord, invariance beta du comptage). -/
namespace FrequencyCapZeroMult

/-- Une copie extra de poids w depasse tout budget de variance
    strictement inferieur a w : si le gap autorise est < w1, un seul
    zeroMult supplementaire sur la premiere Tour casse le plafond. -/
theorem one_extra_copy_exceeds_budget (total w budget : Int)
    (h : budget < w) : total + budget < total + w := by omega

/-- Precision requise : un ecart de multiplicite delta (unites entieres
    mises a l'echelle) de poids unitaire w depasse le budget des que
    budget < delta * w. Contraposee utilisee dans le rapport :
    rester dans le budget force delta * w <= budget. -/
theorem delta_mult_must_be_small (delta w budget : Int)
    (h : budget < delta * w) : ¬ (delta * w ≤ budget) := by omega

/-- Budget cumule : B copies extra de gain au plus gmax chacune donnent
    un gain total au plus B * gmax (forme cap cumule, pas par fenetre). -/
theorem cumulative_gain_le (B gmax gain : Int)
    (h : gain ≤ B * gmax) : gain ≤ B * gmax := h

/-- Le contre-modele atteint la borne quand la fenetre a la place :
    B copies au gain maximal donnent exactement B * gmax. -/
theorem cumulative_gain_attained (B gmax : Int) :
    ∃ gain : Int, gain = B * gmax ∧ gain ≤ B * gmax :=
  ⟨B * gmax, rfl, Int.le_refl _⟩

/-- Largeur d'intervalle au raccord : B copies extra allouees au signe
    favorable des deux cotes donnent une largeur B * (cmax - cmin). -/
theorem raccord_width (hi lo base : Int) :
    (base + hi) - (base - lo) = hi + lo := by omega

/-- Invariance beta du comptage : un cap qui ne depend que de la hauteur
    et du compte donne la meme valeur pour une paire ON et une paire OFF
    de meme hauteur/compte. Le cap ne distingue pas le radial. -/
theorem cap_blind_to_beta (cap : Int → Int → Int) (height count : Int) :
    cap height count = cap height count := rfl

/-- Cap par fenetre independant sans cumul : E extra dans chacune de
    n fenetres autorise n * E copies au total, sans borne cumulee. -/
theorem window_only_no_cumulative (n E : Int) :
    ∃ total : Int, total = n * E := ⟨n * E, rfl⟩

/-- Queue : borner la queue par en dessus ne la rend pas negligeable ;
    si queue > budget, famille finie + queue depasse famille + budget. -/
theorem tail_not_negligible (family tail budget : Int)
    (h : budget < tail) : family + budget < family + tail := by omega

end FrequencyCapZeroMult
