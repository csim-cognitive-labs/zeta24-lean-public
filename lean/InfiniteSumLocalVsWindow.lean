/- Infinite sum, local jump, and window ceiling.
   Charles, 15 Dec 2026. Formalization of a distinction.
   This file does NOT prove the explicit formula and does NOT prove RH.
   It formalizes three separate logical points:
   1. A finite partial sum can miss an exact integer target at every
      finite stage, while the completed infinite sum has that exact
      integer value. Model: halves, written in scaled integers.
      At stage n, the partial sum is (2^n - 1) / 2^n, so the scaled
      numerator is 2^n - 1, the scaled target is 2^n, and the scaled
      remainder is exactly 1 while the denominator doubles.
   2. A finite continuous approximation cannot reproduce a jump
      exactly at the jump point: left error + right error is at least
      jump - variation.
   3. Local absorption is possible at one shared prime, whereas a
      growing distortion contradicts fixed ceilings only when those
      ceilings are imposed over a window / at all scales. The ceilings
      are named inputs here, never asserted.
   Integer abstraction, Lean core, no added axiom. -/
namespace InfiniteSumLocalVsWindow

/-- Scaled numerator of the finite sum of halves at stage n.
    The unscaled partial sum is scaledPartial n / 2^n. -/
def scaledPartial (n : Nat) : Nat := 2 ^ n - 1

theorem pow_two_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      have h : 2 ^ (n + 1) = 2 * 2 ^ n := by
        rw [Nat.pow_succ]
        omega
      omega

/-- At every finite stage, partial sum plus the exact remainder
    equals the completed integer target, in scaled units. -/
theorem finite_partial_plus_remainder (n : Nat) :
    scaledPartial n + 1 = 2 ^ n := by
  unfold scaledPartial
  have h := pow_two_pos n
  omega

/-- No finite partial sum reaches the completed integer target. -/
theorem finite_partial_never_reaches_target (n : Nat) :
    scaledPartial n ≠ 2 ^ n := by
  have h := finite_partial_plus_remainder n
  omega

/-- Every finite partial sum stays strictly below the target. -/
theorem finite_partial_below_target (n : Nat) :
    scaledPartial n < 2 ^ n := by
  have h := finite_partial_plus_remainder n
  omega

/-- The scaled remainder stays 1 while the denominator doubles:
    the unscaled remainder is therefore halved at each stage. -/
theorem remainder_halves_in_scaled_units (n : Nat) :
    scaledPartial (n + 1) + 1 = 2 * (scaledPartial n + 1) := by
  rw [finite_partial_plus_remainder (n + 1),
      finite_partial_plus_remainder n, Nat.pow_succ]
  omega

/-- Exact finite reproduction of a jump is impossible for a
    continuous approximation whose variation across the jump is at
    most e: the two one-sided errors add to at least jump - e. -/
theorem finite_cannot_reproduce_jump
    (targetL targetR approxL approxR jump variation : Int)
    (hjump : targetR - targetL = jump)
    (hvariation : approxR - approxL ≤ variation) :
    jump - variation ≤
      (targetR - approxR) + (approxL - targetL) := by
  omega

/-- A growing linear floor exceeds every fixed bound. This is the
    integer abstraction of an off-line distortion growing without
    bound at large scales. -/
theorem growing_floor_exceeds_fixed (a b bound : Int) (ha : 0 < a) :
    ∃ n : Int, 0 ≤ n ∧ bound < a * n + b := by
  by_cases h : bound - b ≥ 0
  · refine ⟨bound - b + 1, by omega, ?_⟩
    have ha1 : (1 : Int) ≤ a := ha
    have hnn : 0 ≤ bound - b + 1 := by omega
    have hmul : (bound - b + 1) ≤ a * (bound - b + 1) := by
      calc bound - b + 1 = 1 * (bound - b + 1) := by rw [Int.one_mul]
        _ ≤ a * (bound - b + 1) :=
            Int.mul_le_mul_of_nonneg_right ha1 hnn
    omega
  · refine ⟨1, by omega, ?_⟩
    have ha1 : (1 : Int) ≤ a := ha
    omega

/-- Local countermodel at one shared prime: a distortion larger
    than the ceiling can be present while the observed total stays
    below the ceiling, because the other contributions absorb it
    locally. One local point therefore excludes nothing by itself. -/
theorem local_absorption_countermodel :
    ∃ total others distortion ceiling : Int,
      ceiling < distortion ∧
      ¬ ceiling < total ∧
      distortion - others ≤ total :=
  ⟨0, 3, 3, 1, by omega, by omega, by omega⟩

/-- Window closure is conditional: if a growing distortion is
    present at all scales, if the other contributions stay below a
    fixed ceiling, and if the total also stays below that same fixed
    ceiling at all scales, contradiction. The two fixed ceilings are
    named hypotheses, not proved here; the total ceiling is the
    RH-strength input in the zeta application. -/
theorem window_ceiling_closes_only_conditionally
    (total others distortion floor : Int → Int) (ceiling a b : Int)
    (ha : 0 < a)
    (hfloor : ∀ n, a * n + b ≤ floor n)
    (hdistortion : ∀ n, floor n ≤ distortion n)
    (htriangle : ∀ n, distortion n - others n ≤ total n)
    (hothers : ∀ n, others n ≤ ceiling)
    (htotal : ∀ n, total n ≤ ceiling) : False := by
  obtain ⟨n, _hn, hbig⟩ :=
    growing_floor_exceeds_fixed a b (2 * ceiling) ha
  have h1 := hfloor n
  have h2 := hdistortion n
  have h3 := htriangle n
  have h4 := hothers n
  have h5 := htotal n
  omega

/-- The distinction in one statement:
    finite stages never reach the exact integer target, although
    partial sum plus remainder is exact at every stage; a single
    local point admits absorption; contradiction appears only after
    adding fixed ceilings over all scales. -/
theorem local_exactness_vs_window_ceiling :
    (∀ n : Nat,
      scaledPartial n + 1 = 2 ^ n ∧ scaledPartial n ≠ 2 ^ n) ∧
    (∃ total others distortion ceiling : Int,
      ceiling < distortion ∧
      ¬ ceiling < total ∧
      distortion - others ≤ total) ∧
    (∀ total others distortion floor : Int → Int,
      ∀ ceiling a b : Int, 0 < a →
      (∀ n, a * n + b ≤ floor n) →
      (∀ n, floor n ≤ distortion n) →
      (∀ n, distortion n - others n ≤ total n) →
      (∀ n, others n ≤ ceiling) →
      (∀ n, total n ≤ ceiling) → False) := by
  refine ⟨fun n => ⟨finite_partial_plus_remainder n,
      finite_partial_never_reaches_target n⟩,
    local_absorption_countermodel, ?_⟩
  intro total others distortion floor ceiling a b ha
    hfloor hdistortion htriangle hothers htotal
  exact window_ceiling_closes_only_conditionally
    total others distortion floor ceiling a b ha
    hfloor hdistortion htriangle hothers htotal

end InfiniteSumLocalVsWindow
