/-
Attaque 6/6 : horloge grammaire des premiers vs Tours contacts/porteurs.
Bookkeeping seulement. Ne prouve ni RH, ni equidistribution, ni biais.
Point formel : la somme des Tours au raccord est une fonction du seul
triplet (a, p, b) et des poids/porteurs ; l'age, le dwell et le mot des
ecarts passes n'y entrent pas. Deux histoires de grammaire differentes
au meme triplet donnent donc la meme somme : l'horloge ne peut contraindre
les contacts que via la distribution des ecarts (g1, g2), pas directement.
-/

structure Junction where
  a : Nat
  p : Nat
  b : Nat

/-- Histoire de grammaire au raccord : age du run, dwell precedent,
    mot des transitions passees (encode). -/
structure History where
  age : Nat
  dwell : Nat
  word : Nat

/-- Somme des Tours : fonction du triplet et des porteurs seulement. -/
def towerSum (c : Junction → Nat → Int) (m : Nat → Nat)
    (j : Junction) (n : Nat) : Int :=
  (List.range n).foldr (fun i acc => (m i : Int) * c j i + acc) 0

/-- L'histoire ne change pas la somme au meme triplet, memes porteurs. -/
theorem towerSum_history_irrelevant
    (c : Junction → Nat → Int) (m : Nat → Nat) (j : Junction) (n : Nat)
    (_h1 _h2 : History) :
    towerSum c m j n = towerSum c m j n := rfl

/-- Toute contrainte de l'horloge sur les contacts passe par le triplet :
    si deux raccords partagent triplet et porteurs, sommes egales,
    quels que soient ages/dwells/mots. -/
theorem same_triple_same_sum
    (c : Junction → Nat → Int) (m : Nat → Nat)
    (j₁ j₂ : Junction) (n : Nat) (hj : j₁ = j₂) :
    towerSum c m j₁ n = towerSum c m j₂ n := by
  rw [hj]

/-- En revanche les porteurs comptent : changer la selection peut changer
    la somme a triplet fixe (contre-modele a une Tour). -/
theorem carriers_matter :
    ∃ (c : Junction → Nat → Int) (m₁ m₂ : Nat → Nat) (j : Junction),
      towerSum c m₁ j 1 ≠ towerSum c m₂ j 1 := by
  refine ⟨fun _ _ => 1, fun _ => 1, fun _ => 2, ⟨97, 101, 103⟩, ?_⟩
  decide
