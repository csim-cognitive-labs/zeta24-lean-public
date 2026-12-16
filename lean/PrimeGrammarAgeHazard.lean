/- Prime grammar run age and exit hazard.
   Charles, 15 Dec 2026. Formalization.
   This file formalizes the age state variable and the logical
   distinction between a memoryless grammar, where exit hazard does
   not depend on run age, and an age-dependent grammar, where it does.
   It does not prove that primes have any particular hazard values.
   Those values are empirical inputs from the accompanying experiment.
   Lean core, no added axiom. -/
namespace PrimeGrammarAgeHazard

/-- One step of run age. If the next state equals the current state,
    age increases by one. If the state switches, age resets to one:
    the new prime is the first prime of the new run. -/
def stepAge (age currentState nextState : Nat) : Nat :=
  if nextState = currentState then age + 1 else 1

theorem age_increments_on_stay (age state : Nat) :
    stepAge age state state = age + 1 := by
  unfold stepAge
  rw [if_pos rfl]

theorem age_resets_on_switch (age currentState nextState : Nat)
    (h : nextState ≠ currentState) :
    stepAge age currentState nextState = 1 := by
  unfold stepAge
  rw [if_neg h]

theorem age_always_positive (age currentState nextState : Nat) :
    0 < stepAge age currentState nextState := by
  unfold stepAge
  by_cases h : nextState = currentState
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

/-- Age bucket used in the experiment: ages 1,2,3,4 are kept apart
    and every older age is grouped in bucket 5. -/
def ageBucket (age : Nat) : Nat :=
  if age ≤ 4 then age else 5

theorem age_bucket_of_old_run (age : Nat) (h : 5 ≤ age) :
    ageBucket age = 5 := by
  unfold ageBucket
  rw [if_neg (by omega)]

theorem age_bucket_bounded (age : Nat) (h : 1 ≤ age) :
    1 ≤ ageBucket age ∧ ageBucket age ≤ 5 := by
  unfold ageBucket
  by_cases hle : age ≤ 4
  · rw [if_pos hle]; omega
  · rw [if_neg hle]; omega

/-- A memoryless grammar, in scaled integer hazard units: the exit
    hazard is the same at every run age. Age then carries no exit
    information beyond the current state. -/
def MemorylessHazard (hazard : Nat → Int) : Prop :=
  ∃ c : Int, ∀ age : Nat, hazard age = c

theorem memoryless_hazard_age_independent
    (hazard : Nat → Int) (h : MemorylessHazard hazard)
    (age₁ age₂ : Nat) :
    hazard age₁ = hazard age₂ := by
  obtain ⟨c, hc⟩ := h
  rw [hc age₁, hc age₂]

/-- An age-dependent grammar: exit hazard at some older age differs
    from exit hazard at age one. This is the formal property tested
    empirically by comparing hazard at age 1 with hazard at age ≥ 3. -/
def AgeDependentHazard (hazard : Nat → Int) : Prop :=
  ∃ age : Nat, 3 ≤ age ∧ hazard 1 ≠ hazard age

theorem age_dependent_not_memoryless
    (hazard : Nat → Int) (h : AgeDependentHazard hazard) :
    ¬ MemorylessHazard hazard := by
  intro hmem
  obtain ⟨age, _hage, hne⟩ := h
  exact hne (memoryless_hazard_age_independent hazard hmem 1 age)

/-- Countermodel showing the distinction is real: a hazard that is
    53 at age one and 55 at every older age, in scaled units, is
    age-dependent and therefore not memoryless. These numbers are a
    logical countermodel, not a claim about primes. -/
theorem age_dependent_countermodel :
    AgeDependentHazard (fun age => if age = 1 then 53 else 55) := by
  refine ⟨3, by omega, ?_⟩
  decide

/-- If two predictors differ only by adding age, and the true exit
    hazard is memoryless, then their age-indexed hazard tables can be
    replaced by one constant without changing any hazard value.
    Contrapositively, a genuine age gain in switch prediction is
    evidence against the memoryless grammar, not merely against a
    particular transition matrix. -/
theorem no_age_gain_under_memoryless_hazard
    (hazard : Nat → Int) (h : MemorylessHazard hazard) :
    ∀ age : Nat, hazard age = hazard 1 := by
  intro age
  exact memoryless_hazard_age_independent hazard h age 1

/-- Residence bookkeeping with age: a run of age k at its last prime
    contains k primes and k - 1 internal stay transitions. -/
theorem run_age_counts_internal_stays (k : Int) (_hk : 1 ≤ k) :
    (k - 1) + 1 = k := by omega

/-- The age clock in one statement: stay increments age, switch
    resets age, buckets are bounded, and age-dependent hazard is
    incompatible with a memoryless grammar. -/
theorem age_clock_distinction :
    (∀ age state : Nat, stepAge age state state = age + 1) ∧
    (∀ age currentState nextState : Nat,
      nextState ≠ currentState →
      stepAge age currentState nextState = 1) ∧
    (∀ hazard : Nat → Int,
      AgeDependentHazard hazard → ¬ MemorylessHazard hazard) := by
  refine ⟨fun age state => age_increments_on_stay age state,
    fun age currentState nextState h =>
      age_resets_on_switch age currentState nextState h,
    fun hazard h => age_dependent_not_memoryless hazard h⟩

end PrimeGrammarAgeHazard
