/- TowerRoom contre-modèle, bookkeeping entier mis à l'échelle.
   Aucune claim RH. Modèle paramètres : contact k = a + k*g, où a code
   l'offset dépendant de beta et g = pi/T l'écart, indépendant de beta.
   L'analyse continue (déplacement <= delta/T^2) est dans le rapport. -/
namespace TowerRoomCountermodel

/-- Le mot des écarts ne voit pas l'offset, donc pas beta. -/
theorem gap_independent_of_offset (a g k : Int) :
    (a + (k + 1) * g) - (a + k * g) = g := by
  have : (k + 1) * g = k * g + g := by rw [Int.add_mul, Int.one_mul]
  omega

/-- Double obstruction : la paire encadre le slot ON des deux côtés,
    et tient dans la place dès que chaque déplacement est sous le slack. -/
theorem straddle_fits_room (aHigh aOn aLow s : Int)
    (hHigh : aHigh < aOn) (hLow : aOn < aLow)
    (hSlackHigh : aOn - aHigh < s) (hSlackLow : aLow - aOn < s) :
    aHigh < aOn ∧ aOn < aLow ∧ aOn - s < aHigh ∧ aLow < aOn + s := by
  omega

/-- Tout slack d'au moins 2 unités admet une paire OFF déplacée d'1 unité :
    aucun slack positif (à cette échelle) n'exclut toute paire. -/
theorem positive_slack_admits_pair (aOn s : Int) (hs : 2 ≤ s) :
    ∃ aHigh aLow : Int,
      aHigh < aOn ∧ aOn < aLow ∧ aOn - s < aHigh ∧ aLow < aOn + s :=
  ⟨aOn - 1, aOn + 1, by omega, by omega, by omega, by omega⟩

/-- Marges de place uniformes : si les marges ON aux voisins croissent
    avec k (pentes positives), le minimum est en k = 0, donc un slack
    uniforme positif existe dès que la place stricte tient en k = 0.
    Forme entière : marge k = m0 + k * p, p ≥ 0, m0 > 0. -/
theorem margin_min_at_zero (m0 p k : Int) (_hm : 0 < m0) (hp : 0 ≤ p)
    (hk : 0 ≤ k) : m0 ≤ m0 + k * p := by
  have : 0 ≤ k * p := Int.mul_nonneg hk hp
  omega

/-- Le pin exact est l'équivalent de la ligne : offset injectif en beta
    (codé entier), offset égal à l'offset ON implique beta = beta ON.
    C'est la condition minimale qui casse le contre-modèle, et elle
    suppose déjà connu ce qu'on veut dériver. -/
theorem exact_pin_forces_on {offset : Int → Int}
    (hinj : ∀ x y : Int, offset x = offset y → x = y)
    (beta betaOn : Int) (h : offset beta = offset betaOn) :
    beta = betaOn := hinj beta betaOn h

/-- Contacts fusionnés de la paire : sous-écarts d et g - d, positifs,
    de somme g ; inégaux sauf si 2d = g. Les observer casserait le
    contre-modèle, mais ils ne sont pas dans les écarts des premiers :
    attribution au porteur requise, absente du canal contacts. -/
theorem merged_subgaps (d g : Int) (hd : 0 < d) (hg : d < g) :
    0 < d ∧ 0 < g - d ∧ d + (g - d) = g := by omega

theorem merged_subgaps_unequal (d g : Int) (h : 2 * d ≠ g) :
    d ≠ g - d := by omega

end TowerRoomCountermodel
