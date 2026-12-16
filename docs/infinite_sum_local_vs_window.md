# Infinite sum, local jump, and window ceiling

*Charles, 15 December 2026. Note. This does not prove the
explicit formula and does not prove RH.*

## Question

If the staircase is recovered by an infinite sum over zeros, and that
sum has no finite stopping point, how can it reproduce an exact jump?
And if no finite local ceiling exists at the shared prime, how can an
Alpöge-type constraint contradict an off-line zero?

## Answer formalized here

Three different statements must not be conflated.

1. **An infinite sum can have an exact integer value.** The model is
   the sum of halves. At stage `n`, the partial sum is
   `(2^n - 1) / 2^n`. It never reaches `1` at any finite stage, the
   remainder is exactly `1 / 2^n`, and the completed infinite sum is
   exactly `1`. Exactness belongs to the limit, not to any finite
   truncation.

2. **A finite truncation cannot reproduce the jump exactly.** A finite
   sum over zeros is continuous, while the staircase jumps. In the
   integer abstraction, if the jump is `J` and the approximation varies
   by at most `e` across the jump, then the left and right errors add
   to at least `J - e`. The sharp edge appears only in the completed
   limit, with the prescribed pairing/order in the explicit formula.
   That analytic input is named here, not proved in this file.

3. **The ceiling is a window statement, not a local exactness
   statement.** At one shared prime, absorption is possible: a local
   distortion can exceed a ceiling while the observed total remains
   below it, because other contributions compensate locally. The
   contradiction appears only when a growing distortion is combined
   with fixed ceilings on the other contributions and on the total at
   all scales. Those fixed ceilings are hypotheses in the Lean file,
   never asserted. In the zeta application, the fixed total ceiling
   remains the RH-strength input.

## Conclusion

There is no contradiction in an infinite sum constituting an exact
integer jump. The real obstruction is local and finite: no finite
truncation gives the sharp jump, and one shared prime alone does not
exclude absorption. An Alpöge-type constraint is global and averaged;
it does not claim a finite exact ceiling at the jump point.

## Lean

`lean/InfiniteSumLocalVsWindow.lean`, compiled with Lean 4.15.0, no
`sorry`, no `admit`, no added axiom. Theorems: finite partial sums of
halves in scaled integers, remainder halving, finite jump
non-reproduction, growing floor exceeds every fixed bound, local
absorption countermodel, conditional window closure, and the combined
distinction statement.
