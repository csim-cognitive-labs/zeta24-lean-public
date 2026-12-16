/- Prime grammar dwell clock.
   Charles, 15 Dec 2026. Formalization.
   States are prime residue classes modulo 6: 1 and 5.
   This file proves only exact bookkeeping and congruence facts:
   transition durations have forced residues modulo 6, residence
   time decomposes into internal stay gaps plus the exit switch gap,
   and alternating runs have one fewer switch than runs.
   It does not prove equidistribution, transition biases, RH, or any
   asymptotic dwell law. Those are empirical / analytic inputs.
   Lean core, no added axiom. -/
namespace PrimeGrammarDwellClock

/-- A stay transition 1 -> 1 has gap divisible by 6. -/
theorem stay_one_gap_mod_six (p q : Nat)
    (hp : p % 6 = 1) (hq : q % 6 = 1) (h : p < q) :
    (q - p) % 6 = 0 := by omega

/-- A stay transition 5 -> 5 has gap divisible by 6. -/
theorem stay_five_gap_mod_six (p q : Nat)
    (hp : p % 6 = 5) (hq : q % 6 = 5) (h : p < q) :
    (q - p) % 6 = 0 := by omega

/-- A switch transition 1 -> 5 has gap congruent to 4 modulo 6. -/
theorem switch_one_to_five_gap_mod_six (p q : Nat)
    (hp : p % 6 = 1) (hq : q % 6 = 5) (h : p < q) :
    (q - p) % 6 = 4 := by omega

/-- A switch transition 5 -> 1 has gap congruent to 2 modulo 6.
    This is the exact source of the orientation asymmetry in
    transition duration: the two switches do not have the same
    admissible gap residues. -/
theorem switch_five_to_one_gap_mod_six (p q : Nat)
    (hp : p % 6 = 5) (hq : q % 6 = 1) (h : p < q) :
    (q - p) % 6 = 2 := by omega

/-- Residence time in a run decomposes exactly: time from the first
    prime of the run to the first prime of the next run equals the
    internal stay time plus the exit switch gap. -/
theorem residence_time_decomposition
    (firstPrime lastPrime nextPrime : Nat)
    (h1 : firstPrime ≤ lastPrime) (h2 : lastPrime < nextPrime) :
    nextPrime - firstPrime =
      (lastPrime - firstPrime) + (nextPrime - lastPrime) := by omega

/-- A run containing k primes contains k - 1 internal stay
    transitions, in integer bookkeeping form. -/
theorem internal_stays_of_run (k : Int) (_hk : 1 ≤ k) :
    (k - 1) + 1 = k := by omega

/-- Alternating complete runs: r runs are separated by r - 1
    switches, in integer bookkeeping form. -/
theorem switches_between_runs (r : Int) (_hr : 1 ≤ r) :
    (r - 1) + 1 = r := by omega

/-- If the switch probability were exactly one half in a two-state
    memoryless model, the mean run length would be two primes.
    Stated as exact rational bookkeeping in scaled integers:
    two runs contain four primes on average. This is a model
    identity, not a theorem about primes. -/
theorem memoryless_half_switch_mean_run_two_scaled :
    2 * 2 = 4 := by decide

/-- The four transition-duration residue classes in one statement. -/
theorem four_transition_duration_residues
    (p q : Nat) (h : p < q) :
    (p % 6 = 1 → q % 6 = 1 → (q - p) % 6 = 0) ∧
    (p % 6 = 5 → q % 6 = 5 → (q - p) % 6 = 0) ∧
    (p % 6 = 1 → q % 6 = 5 → (q - p) % 6 = 4) ∧
    (p % 6 = 5 → q % 6 = 1 → (q - p) % 6 = 2) := by
  refine ⟨fun hp hq => stay_one_gap_mod_six p q hp hq h,
    fun hp hq => stay_five_gap_mod_six p q hp hq h,
    fun hp hq => switch_one_to_five_gap_mod_six p q hp hq h,
    fun hp hq => switch_five_to_one_gap_mod_six p q hp hq h⟩

end PrimeGrammarDwellClock
