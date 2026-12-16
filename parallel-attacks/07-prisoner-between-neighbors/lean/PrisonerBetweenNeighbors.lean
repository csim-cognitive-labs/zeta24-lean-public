/- Attaque 07 : prisonnier entre deux Tours voisines, bookkeeping abstrait.
   Aucune claim RH. Modeles entiers mis a l'echelle : on teste ce que
   chaque forme de sandwich entre voisines implique logiquement. -/
namespace PrisonerBetweenNeighbors

/-- Sandwich ordinal avec egalites (constante) : chaque interieur est
    entre ses deux voisines, somme de n termes = n, aucun cap somme. -/
def sumCopies : Nat → Nat
  | 0 => 0
  | n + 1 => sumCopies n + 1

theorem sumCopies_eq (n : Nat) : sumCopies n = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumCopies, ih]

theorem constant_sandwich_no_sum_cap (M : Nat) :
    ∃ n : Nat, (1 ≤ 1 ∧ 1 ≤ 1) ∧ M < sumCopies n :=
  ⟨M + 1, ⟨Nat.le_refl 1, Nat.le_refl 1⟩, by
    rw [sumCopies_eq]; exact Nat.lt_succ_self M⟩

/-- Corde renversee (concave) : si les chutes sont croissantes
    (d_k >= d_0 pour tout k, forme affaiblie de la concavite) et
    d_0 >= 1 (echelle entiere), la chaine descend d'au moins n en
    n pas : elle ne peut pas rester positive longtemps.
    Forme reelle : chute initiale 0,548 w1, chaine positive de
    longueur 200, donc la concavite est falsifiee (voir rapport). -/
theorem concave_chain_dies (a : Nat → Int) (n : Nat)
    (hdrop : ∀ k, k < n → 1 ≤ a k - a (k + 1)) :
    a n ≤ a 0 - n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have ih' := ih (fun k hk => hdrop k (Nat.lt_succ_of_lt hk))
    have hm := hdrop m (Nat.lt_succ_self m)
    have : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by
      exact_mod_cast rfl
    omega

/-- Prison payee par l'ecart entre voisines, forme finie qui telescope :
    w2 <= w1 - w3, w3 <= w2 - w4, w4 <= w3 - w5 (C = 1), termes >= 0,
    alors w2 + w3 + w4 <= w1 + w2. C'est la seule forme qui caperait
    la somme ; les agregats reels la falsifient a C = 1 (C >= 1,897
    deja a 200 Tours, voir rapport). -/
theorem gap_paid_telescopes (w1 w2 w3 w4 w5 : Int)
    (h2 : w2 ≤ w1 - w3) (h3 : w3 ≤ w2 - w4) (h4 : w4 ≤ w3 - w5)
    (h4' : 0 ≤ w4) (h5' : 0 ≤ w5) :
    w2 + w3 + w4 ≤ w1 + w2 := by omega

/-- Ratio voisin uniformement <= 1/2 (forme forte log-concave) :
    decroissance exponentielle, w4 <= w1 / 8 a l'echelle entiere.
    C'est le cap qu'on voudrait ; le ratio reel tend vers 1. -/
theorem uniform_half_ratio_caps (w1 w2 w3 w4 : Int)
    (h1 : 2 * w2 ≤ w1) (h2 : 2 * w3 ≤ w2) (h3 : 2 * w4 ≤ w3) :
    8 * w4 ≤ w1 := by omega

/-- Sandwich OFF entre voisines : ne au x = 1 entre la precedente
    (dessus) et la suivante (dessous), le membre haut sort par le mur
    du haut et le membre bas par le mur du bas. Le sandwich seul
    n'interdit aucune des deux sorties ; la fenetre en x est finie
    (log x* = log s / delta, voir rapport). -/
theorem sandwich_exits_both_walls :
    ∃ prev next upperStart upperEnd lowerStart lowerEnd : Int,
      next < upperStart ∧ upperStart < prev ∧ prev < upperEnd ∧
      next < lowerStart ∧ lowerStart < prev ∧ lowerEnd < next :=
  ⟨10, 5, 7, 11, 7, 4, by omega, by omega, by omega,
   by omega, by omega, by omega⟩

/-- Chaine de sandwichs = monotonie, rien de plus : trois interieurs
    chacun entre leurs voisines donnent l'ordre total, aucune borne
    sur la somme (comparer constant_sandwich_no_sum_cap). -/
theorem sandwich_chain_is_monotonicity (a1 a2 a3 a4 a5 : Int)
    (h2 : a3 ≤ a2 ∧ a2 ≤ a1) (h3 : a4 ≤ a3 ∧ a3 ≤ a2)
    (h4 : a5 ≤ a4 ∧ a4 ≤ a3) :
    a5 ≤ a4 ∧ a4 ≤ a3 ∧ a3 ≤ a2 ∧ a2 ≤ a1 := by omega

end PrisonerBetweenNeighbors
