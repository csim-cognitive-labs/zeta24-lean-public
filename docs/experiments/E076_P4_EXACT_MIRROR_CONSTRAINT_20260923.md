# E076 / P4 — Exact mirror constraint on V (pure algebra on the Tower formulas)

Status: ANALYSIS (exact algebra). No numerical evaluation at any β ≠ 1/2, no synthetic zero, no retreat computed, no discussion of RH ⇒ V. Nothing in the repository was modified.

Sources used (statements only): `formalization/RHV5Fresh/RHV5Fresh/Off/ExactMirrorDisplacement.lean` (`mirrorPhaseDisplacement`, `thm_mirror_sameStage_displacement_exact`, `thm_mirrorPhaseDisplacement_abs_lt_halfStep`); `formalization/RHV6Fresh/experiments/k_reading_characterization_published.py` and its output (E075: `k_of_radius(T,x) = ⌊(T log x − φ)/π⌋`, cell `[C_k, C_{k+1})`, `m = 1`, 300/300 on Odlyzko zeros1, β = 1/2); `formalization/RHV6Fresh/RHV6Fresh/Tower/ProperTower.lean` (readings `entryCoordinate`, `stageCount`).

---

## 0. Conventions and notation

* Zero `z = (β, T)`, `0 < β < 1`, `T > 0`. Mirror `z* = (1−β, T)`.
* Phases: `φ = atan(T/β)`, `φ* = atan(T/(1−β))`. Both lie in `(0, π/2)` because `T/β > 0` and `T/(1−β) > 0`.
* Rays: `log C_k(z) = (φ + kπ)/T`, `log C_k(z*) = (φ* + kπ)/T`, `k ∈ ℤ`.
* Tower of `z`: entry `C⁻(z) = C_k(z)`, last ray `C⁺(z) = C_{k+m}(z)`, `m ≥ 1`. Tower of `z*`: `C⁻(z*) = C_{k*}(z*)`, `C⁺(z*) = C_{k*+m*}(z*)`, `m* ≥ 1`.
* Abbreviations: `N := k + m`, `N* := k* + m*` (index of the last ray of each Tower). Only `N` and `N*` enter `R₁`, `E`, `V`, because those three statements mention `C⁺` only.
* Reference prime `p := p_min(z) = p_{n(z)+1}`, `L := T log p`.
* Angular coordinate of a radius `x > 0` on the grid of `z`: `Θ_z(x) := T log x − φ`; on the grid of `z*`: `Θ_{z*}(x) := T log x − φ*`. A ray `C_k(z)` has `Θ_z = kπ`.
* `⌊x⌋` floor, `frac(x) := x − ⌊x⌋ ∈ [0, 1)`, `dist(x, ℤ) := min(frac(x), 1 − frac(x))`.
* Cell index of `p` on the grid of `z`: `j := ⌊(L − φ)/π⌋ = ⌊Θ_z(p)/π⌋`, so that
  `φ + jπ ≤ L < φ + (j+1)π`, i.e. `C_j(z) ≤ p < C_{j+1}(z)`.  (0.1)
  This `j` is exactly the E075 quantity `k_pivot(z) = ⌊(T log p_{n+1} − φ)/π⌋`.
* Historical entry operator, for a reference `A > 0`:
  `k_after(z, A) := ⌊(T log A − φ)/π⌋ + 1`, so `C_{k−1}(z) ≤ A < C_k(z)` with `k = k_after(z, A)`.  (0.2)
  Note `k_after(z, p) = j + 1` while the E075 rule reads `k = j`: the two conventions differ by one. Both are treated below.
* The three statements, in `Θ`-coordinates (all exact, `log` strictly increasing):
  * `R₁ : p ≤ C⁺(z)  ⇔  L ≤ φ + Nπ`.  (0.3)
  * `E  : p ≤ C⁺(z*) ⇔  L ≤ φ* + N*π`.  (0.4)
  * `V  : C⁺(z*) < p ⇔  φ* + N*π < L`.  (0.5)

Sign convention for the whole note: WLOG `β < 1/2` in §§1–5 (so `1−β > β`, `T/(1−β) < T/β`, `φ* < φ` since `atan` is strictly increasing). The case `β > 1/2` is treated in §1.5 and §6. On the line `β = 1/2`, `φ* = φ` and everything below degenerates to the identity `z* = z`.

---

## 1. Exact mirror displacement `Δ`

### 1.1 Definition and the compiled fact

`Δ := (φ* − φ)/T = (atan(T/(1−β)) − atan(T/β))/T`.

Compiled (RHV5 `thm_mirror_sameStage_displacement_exact`, same formula in RHV6 since the rays are the same expressions):

`log C_k(z*) − log C_k(z) = ((φ* + kπ) − (φ + kπ))/T = (φ* − φ)/T = Δ`  for every `k ∈ ℤ`.  (1.1)

So the whole grid of `z*` is the grid of `z` translated by `Δ` in `log`-scale (by `TΔ = φ* − φ` in `Θ`-scale).

### 1.2 Sign

`β < 1/2 ⇔ β < 1−β ⇔ T/(1−β) < T/β ⇔ φ* < φ ⇔ Δ < 0`. Likewise `β > 1/2 ⇔ Δ > 0`, `β = 1/2 ⇔ Δ = 0`. Also `Δ(z*) = −Δ(z)` (swap `β ↔ 1−β`).

### 1.3 Closed form of `φ − φ*`

Identity: for real `a, b` with `ab > −1`, `atan a − atan b = atan((a − b)/(1 + ab))`.
Domain check: `a = T/β > 0`, `b = T/(1−β) > 0`, so `ab = T²/(β(1−β)) > 0 > −1`; moreover `atan a − atan b ∈ (−π/2, π/2)` because both terms are in `(0, π/2)`, which is the range where the identity is unconditionally valid (no `±π` correction).

Computation:
`a − b = T(1/β − 1/(1−β)) = T((1−β) − β)/(β(1−β)) = T(1−2β)/(β(1−β))`,
`1 + ab = (β(1−β) + T²)/(β(1−β))`,
hence
`(a − b)/(1 + ab) = T(1−2β)/(β(1−β) + T²)`.

Therefore

`φ − φ* = atan(T/β) − atan(T/(1−β)) = atan( T(1−2β) / (β(1−β) + T²) )`.  (1.2)

Check of sign: the argument has the sign of `1−2β`, consistent with §1.2. Check on the line: `β = 1/2` gives `atan 0 = 0`.

### 1.4 Exact bounds

Using `0 < atan x < x` for `x > 0`, and `β(1−β) + T² > T²`:

`0 < φ − φ* < T(1−2β)/(β(1−β) + T²) < (1−2β)/T`  (for `β < 1/2`),

so

`0 < |Δ| = (φ − φ*)/T < (1−2β)/T² ≤ 1/T²`.  (1.3)

This is sharper than the compiled `|Δ| < π/(2T)` (which only uses `φ, φ* ∈ (0, π/2)`); `1/T² < π/(2T)` for `T > 2/π`. The sliver width as a fraction of a cell (cell width `π/T` in `log`, `π` in `Θ`):

`|Δ|/(π/T) = (φ − φ*)/π < (1−2β)/(πT)`.  (1.4)

For every `T ≥ 14` (all published ordinates) this fraction is `< 0.0228·(1−2β) < 0.0228`; the bound depends on `T` only.

### 1.5 Asymptotics for `T ≫ 1`

With `x = T(1−2β)/(β(1−β) + T²) = ((1−2β)/T)·(1 + β(1−β)/T²)⁻¹ = (1−2β)/T − (1−2β)β(1−β)/T³ + O(T⁻⁵)` and `atan x = x − x³/3 + O(x⁵)`:

`φ − φ* = (1−2β)/T − (1−2β)[β(1−β) + (1−2β)²/3]/T³ + O(T⁻⁵)`,

`Δ = −(1−2β)/T² + O(T⁻⁴)`,   `|Δ| ≈ (1−2β)/T²`,   `|Δ|/(π/T) ≈ (1−2β)/(πT)`.  (1.5)

### 1.6 Case `β > 1/2`

Same identity (1.2), argument negative: `φ − φ* = −atan(T(2β−1)/(β(1−β)+T²))`, `Δ > 0`, `0 < Δ < (2β−1)/T² ≤ 1/T²`.

---

## 2. Item 1 — exact condition for `E ∧ V`, and for `R₁ ∧ V`

### 2.1 `E ∧ V`

From (0.4) and (0.5): `E ∧ V ⇔ (L ≤ φ* + N*π) ∧ (φ* + N*π < L) ⇔ False`.

There is **no** choice of `(k, m, k*, m*, L)` satisfying `E ∧ V`: the conjunction is contradictory for every integer quadruple and every `p`. This is exactly the compiled `two_towers_false` (E ∧ V → False). The substantive question is therefore which integers and which `L` satisfy `R₁ ∧ V`; then `E` is automatically false, and the collision is between `E` (demanded by the progression) and `V` (computed).

Side identity: `R₁ ∧ E ⇔ L ≤ min(φ + Nπ, φ* + N*π)`.

### 2.2 `R₁ ∧ V` in `Θ`-coordinates

`R₁ ∧ V ⇔ φ* + N*π < L ≤ φ + Nπ`.  (2.1)

Non-emptiness of the interval requires `φ* + N*π < φ + Nπ ⇔ (N* − N)π < φ − φ*`. For `β < 1/2`, `0 < φ − φ* < π/2` by (1.3), hence

`R₁ ∧ V ⇒ N* ≤ N`.  (2.2)

(`N* = N` is allowed: the interval is then `(φ* + Nπ, φ + Nπ]`, of `Θ`-length `φ − φ* = T|Δ| > 0`.)

### 2.3 Exact trichotomy for `V` (depends only on `z*`, `p`, and the cell index `j`)

`V` mentions `z*` and `p` only. Locate the last ray of `z*` on the grid of `z`. For `β < 1/2`, `0 < φ − φ* < π`, so

`φ + (N* − 1)π < φ* + N*π < φ + N*π`,  (2.3)

i.e. `C_{N*}(z*)` lies strictly inside the cell `(C_{N*−1}(z), C_{N*}(z))` of `z`, at `log`-distance `|Δ|` below `C_{N*}(z)`. With `p ∈ [C_j(z), C_{j+1}(z))` by (0.1):

* **`N* ≤ j`**: `φ* + N*π < φ + N*π ≤ φ + jπ ≤ L` ⇒ **V true**, for every position of `p` in its cell.
* **`N* = j + 1`**: `V ⇔ L > φ* + (j+1)π`. Since also `L < φ + (j+1)π`, **V ⇔ L ∈ (φ* + (j+1)π, φ + (j+1)π)** — the *sliver*: `Θ`-width `φ − φ*`, `log`-width `|Δ| < (1−2β)/T²`, fraction `(φ − φ*)/π < (1−2β)/(πT)` of the cell, located at the **top** of the cell `j` of `z`. Equivalently `V ⇔ C_{j+1}(z)·e^{Δ} < p < C_{j+1}(z)`: `p` lies within the factor `e^{|Δ|} < e^{1/T²}` below the last ray `C_{j+1}(z)`.
* **`N* ≥ j + 2`**: `φ* + N*π > φ + (N*−1)π ≥ φ + (j+1)π > L` ⇒ **V false**.

(2.4)

### 2.4 `R₁` in terms of `j`

`R₁ ⇔ L ≤ φ + Nπ`. With (0.1): `N ≥ j + 1 ⇒ R₁`; `N ≤ j − 1 ⇒ ¬R₁`; `N = j ⇒ (R₁ ⇔ L = φ + jπ ⇔ p = C_j(z))`, a boundary coincidence (`T log p = φ + jπ` exactly). Away from that coincidence: `R₁ ⇔ N ≥ j + 1`.  (2.5)

### 2.5 Specialization to the E075 reading (`k = j`, `m = 1`, hence `N = j + 1`)

Substituting `N = j + 1` in (2.4):

`V ⇔ N* ≤ N − 1  ∨  (N* = N ∧ L ∈ (φ* + Nπ, φ + Nπ])`,   and `N* ≥ N + 1 ⇒ ¬V`.  (2.6)

This is the statement requested in Item 1: `V` holds either by a **full half-turn** (`k* + m* < k + m`) or by the **sliver** (`k* + m* = k + m` and `log p` in `((φ* + (k+m)π)/T, (φ + (k+m)π)/T]`, `log`-width `|Δ| = (φ − φ*)/T`).

Remark on general `m`. (2.4) is already general in `m, m*` (only `N*` and `j` appear). The reduction of "`N* ≤ N − 1`" to "V true regardless of `L`" uses `N = j + 1`, i.e. that `p` lies in the **last** cell `[C_{N−1}(z), C_N(z))` of the first Tower. If `m ≥ 2` and `p` lies in an earlier cell of the Tower (`j ≤ N − 2`), then `N* = N − 1 = j + 1` is again the sliver case, and only `N* ≤ N − 2 = j` gives `V` unconditionally. In every case the rule is (2.4) with `j` the cell of `p`.

### 2.6 The same trichotomy for `β > 1/2` (first Tower on the side `β > 1/2`)

Now `φ* > φ`, `0 < φ* − φ < π`, so `φ + N*π < φ* + N*π < φ + (N*+1)π`: `C_{N*}(z*)` lies inside the cell `(C_{N*}(z), C_{N*+1}(z))`, at `log`-distance `Δ > 0` **above** `C_{N*}(z)`. With `p ∈ [C_j(z), C_{j+1}(z))`:

* `N* ≤ j − 1`: `V` true for every position of `p`.
* `N* = j`: `V ⇔ L > φ* + jπ`, i.e. `V` holds **except** when `L ∈ [φ + jπ, φ* + jπ]` — a sliver of the same width `φ* − φ = TΔ` at the **bottom** of the cell `j`.
* `N* ≥ j + 1`: `V` false.

(2.7)

With `N = j + 1`: `V ⇔ N* ≤ N − 2 ∨ (N* = N − 1 ∧ L ∉ bottom sliver)`; `N* = N ⇒ ¬V`. The mirror Tower must now be a full half-turn behind merely to reach the "generic minus a sliver" situation, and two half-turns behind to have `V` for every `p`.

---

## 3. Item 2 — any continuous geometric `A(β, T)` fed to the same constructor

### 3.1 Setup

Hypothesis of the author: `k = k_after(z, A(β,T))`, `k* = k_after(z*, A(1−β,T))`, and `m = m* = 1` (read; `m = 1` on all published pairs). Write `A := A(β,T)`, `A* := A(1−β,T)`,

`r := (T log A − φ)/π = Θ_z(A)/π`,   `r* := (T log A* − φ*)/π = Θ_{z*}(A*)/π`.

Then `k = ⌊r⌋ + 1`, `N = ⌊r⌋ + 2`, `k* = ⌊r*⌋ + 1`, `N* = ⌊r*⌋ + 2`, and

`ε := r* − r = [T(log A* − log A) − (φ* − φ)]/π = [T(log A* − log A) − TΔ]/π`.  (3.1)

(For general `m, m*`: `N* − N = (⌊r*⌋ − ⌊r⌋) + (m* − m)`; all statements below carry over with that shift.)

### 3.2 When the two Towers read the same integer

`N* = N ⇔ ⌊r*⌋ = ⌊r⌋ ⇔ ⌊r + ε⌋ = ⌊r⌋ ⇔ −frac(r) ≤ ε < 1 − frac(r)`.  (3.2)

A sufficient condition is `|ε| < dist(r, ℤ)` (strictly, with the convention that when `frac(r) = 0` one needs `ε ≥ 0`), i.e.

`|T(log A(1−β,T) − log A(β,T)) − (φ* − φ)| < π·dist((T log A(β,T) − φ)/π, ℤ)`,  (3.3)

the left side being the `Θ`-displacement of the reference point corrected for the phase shift, the right side the `Θ`-distance of `A` to the nearest ray of `z`. Under (3.3) the two Towers read the same last-ray index, and by (2.6) `V` can hold **only in the sliver** (and only if moreover `N = j + 1`, see §3.4).

### 3.3 Exact condition for `V` by a full half-turn

`N* ≤ N − 1 ⇔ ⌊r*⌋ ≤ ⌊r⌋ − 1 ⇔ r* < ⌊r⌋ = r − frac(r) ⇔ ε < −frac(r)`.  (3.4)

In terms of `A`:

`T(log A(1−β,T) − log A(β,T)) < (φ* − φ) − π·frac(r)`
`⇔ log A(1−β,T) − log A(β,T) < Δ − (π/T)·frac((T log A(β,T) − φ)/π)`.  (3.5)

For `β < 1/2`, `Δ = −|Δ|`, so (3.5) reads

`log A(1−β,T) < log A(β,T) − (π/T)·frac(r) − (φ − φ*)/T`.  (3.5′)

The reference point of the mirror must drop below the reference point of `z` by `frac(r)` of a cell **plus** the phase term `|Δ|`. Two consequences of (3.5):

* necessary (since `frac(r) ≥ 0`): `log A* − log A < Δ = −|Δ|`, so `A* < A·e^{−|Δ|}`; in particular any `A` with `A* ≥ A` (e.g. `A* = A`) never gives a full half-turn;
* sufficient (since `frac(r) < 1`): `log A* − log A < Δ − π/T`, so `A* ≤ A·e^{Δ − π/T}` gives `N* ≤ N − 1` for every `r`.

Two half-turns: `N* ≤ N − 2 ⇔ ε < −1 − frac(r) ⇔ log A* − log A < Δ − (π/T)(1 + frac(r))`.
One half-turn up (`V` false by (2.6)): `N* ≥ N + 1 ⇔ ε ≥ 1 − frac(r) ⇔ log A* − log A ≥ Δ + (π/T)(1 − frac(r))`.

### 3.4 Fidelity of `A` on the first Tower

`R₁` with `m = 1` and the E075 reading require `N = j + 1`, i.e. `⌊r⌋ = j − 1`, i.e.

`C_{j−1}(z) ≤ A(β,T) < C_j(z)`:  (F)

the reference `A` must sit in the cell **immediately below** the cell of `p` on the grid of `z` (E075 reads `k = j`, and `k_after(z, A) = ⌊r⌋ + 1 = j` forces (F)). Under (F), (2.6) and (3.4) combine into

`V ⇔ ε < −frac(r)  ∨  (−frac(r) ≤ ε < 1 − frac(r) ∧ L ∈ (φ* + (j+1)π, φ + (j+1)π))`.  (3.6)

### 3.5 Symmetric references (`A(1−β,T) = A(β,T)`)

This covers every `A` that is a function of `T` alone or of `β(1−β)` — all fifteen intrinsic candidates of E075 (`T`, `T/2π`, `T/π`, `T log T`, `N_RvM(T)`, `θ_RS(T)`, …) are of this form. Then `ε = −TΔ/π = (φ − φ*)/π ∈ (0, (1−2β)/(πT))` for `β < 1/2`, so by (3.2)

`N* = N` if `frac(r) < 1 − (φ − φ*)/π`,   `N* = N + 1` if `frac(r) ≥ 1 − (φ − φ*)/π`.  (3.7)

`N* ≤ N − 1` never occurs. Hence for a symmetric `A`: `V` is false whenever `A` itself lies in the top sliver of its own cell on the grid of `z`; otherwise `V ⇔ p` in the top sliver of cell `j` (`log`-width `|Δ|`). Sliver-only in all cases.

---

## 4. Item 3 — rank-based reference with the mirror's own rank

**Lemma (¬V for own-rank references).** Let `A* := p_{n(z*)+1}` with `n(z*) ≥ n(z)` (from `z ≺ z*`), and let the mirror Tower be built by either convention, `k* = k_after(z*, A*)` or `k* = ⌊(T log A* − φ*)/π⌋`, with `m* ≥ 1`. Then `¬V`.

*Proof.* (i) By (0.2), `A* < C_{k*}(z*) ≤ C_{k*+m*}(z*) = C⁺(z*)` (`k_after` convention), resp. `A* < C_{k*+1}(z*) ≤ C⁺(z*)` (floor convention); in both cases `C⁺(z*) > A*`.
(ii) `n(z*) ≥ n(z)` and the primes increase, so `A* = p_{n(z*)+1} ≥ p_{n(z)+1} = p_min(z)`. Hence `C⁺(z*) > p_min(z)`, which is `¬V`. ∎

The same two lines give `¬V` for **any** reference with `A(1−β,T) ≥ p_min(z)` fed to either constructor.

---

## 5. Item 4 — common reference `A = p_min(z)` for both Towers, and generic common `A`

### 5.1 `A = p` for both (the E075 identity applied to both Towers)

`k_after` convention: `k = ⌊(L − φ)/π⌋ + 1 = j + 1`, `k* = ⌊(L − φ*)/π⌋ + 1`. Since `φ* < φ`, `(L − φ*)/π = (L − φ)/π + (φ − φ*)/π` with `0 < (φ − φ*)/π < 1/2`, so

`k* = j + 1 = k` if `frac((L − φ)/π) < 1 − (φ − φ*)/π`,   `k* = j + 2 = k + 1` otherwise (`p` in the top sliver of its cell).  (5.1)

So `k* ≥ k` and `N* ∈ {N, N + 1}`. Now `C⁺(z*) = C_{k*+1}(z*)` and `log C⁺(z*) ≥ (φ* + (j+2)π)/T > (φ + (j+1)π)/T > log p` (using `φ* + π > φ`). Therefore **V is false for every `p`**. In the language of (2.6): `N* = N + 1` is the false branch, and `N* = N = j + 2` puts the sliver `(φ* + (j+2)π, φ + (j+2)π]` entirely above `L < φ + (j+1)π`, so the sliver branch is empty.

Floor (E075) convention: `k = j`, `k* = ⌊(L − φ*)/π⌋ ∈ {j, j+1}`, `C⁺(z*) = C_{k*+1}(z*)`. If `k* = j`, then by definition of the floor `L < φ* + (j+1)π = T log C⁺(z*)`: `¬V`. If `k* = j + 1`, then `L < φ + (j+1)π < φ* + (j+2)π = T log C⁺(z*)`: `¬V`. Again **V false for every `p`**.

Both conventions are instances of §4's last sentence (`A* = p ≥ p_min(z)`).

### 5.2 Generic common reference `A* = A` (not equal to `p`)

This is §3.5 with `ε = (φ − φ*)/π`: `N* ∈ {N, N + 1}`, never `N − 1`. Under fidelity (F): `V ⇔ frac(r) < 1 − (φ − φ*)/π ∧ L ∈ (φ* + (j+1)π, φ + (j+1)π)`. Sliver-only, width `|Δ|` (`log`), fraction `< (1−2β)/(πT)` of the cell.

---

## 6. Item 5 — summary table and the exact property required of a geometric `A`

Conventions of the table: `β < 1/2` for `z` (RHV6 order `z ≺ z*`), `m = m* = 1`, first Tower faithful (`N = j + 1`, condition (F)); `r = (T log A(β,T) − φ)/π`; "sliver" = `p ∈ (C_{j+1}(z)e^{Δ}, C_{j+1}(z))`, `log`-width `|Δ| < (1−2β)/T²`.

| Definition of the mirror reference `A(1−β,T)` | `N* − N` | `V` |
|---|---|---|
| own rank: `A* = p_{n(z*)+1}` (any convention, any `m*`) | `≥ 0` (forced by `A* ≥ p`) | **FALSE** (§4) |
| common rank reference: `A* = A = p_{n(z)+1}` (either convention) | `∈ {0, +1}` | **FALSE** (§5.1) |
| any `A*` with `A* ≥ p_min(z)` | — | **FALSE** (§4) |
| symmetric geometric `A* = A` (function of `T`, of `β(1−β)`; all E075 intrinsic candidates) | `0` if `frac(r) < 1 − (φ−φ*)/π`, else `+1` | **sliver-only** (§3.5), FALSE if `A` in its own top sliver |
| any `A` with `\|log A* − log A\| < π/T` (so `−1 + (φ−φ*)/π < ε < 1 + (φ−φ*)/π`) | `≥ −1`: `−1` iff `ε < −frac(r)`; `0` iff `−frac(r) ≤ ε < 1 − frac(r)`; `≥ +1` iff `ε ≥ 1 − frac(r)` (`+2` only in the window `ε ≥ 2 − frac(r)`), with `ε = [T(log A* − log A) − (φ*−φ)]/π` | TRUE iff `ε < −frac(r)`; sliver-only iff `N* = N`; FALSE iff `N* ≥ N+1` (§3.2–3.4) |
| any `A` with `A* ≤ A·e^{Δ − π/T}` (`β<1/2`: `A* ≤ A·e^{−\|Δ\| − π/T}`) | `≤ −1` for every `r` | **TRUE** for every position of `p` (§3.3) |

Same table for `β > 1/2` on the first Tower (from (2.7)): shift every row one half-turn further down — `N* = N − 1` gives "V except the bottom sliver", `N* ≤ N − 2` gives V for every `p`, and `N* = N` gives FALSE; the own-rank / common-rank / `A* ≥ p` rows remain FALSE.

**Exact property a geometric `A` must have for `V` to hold generically off the line** (every position of `p` in its cell, first Tower faithful, `m = m* = 1`):

`log A(1−β, T) < log A(β, T) + (φ* − φ)/T − (π/T)·frac( (T log A(β,T) − φ)/π )`,  (6.1)

equivalently `⌊(T log A(1−β,T) − φ*)/π⌋ ≤ ⌊(T log A(β,T) − φ)/π⌋ − 1`, equivalently `A(1−β,T) < C_{⌊r⌋}(z*)` (the mirror reference lies below the ray of `z*` carrying the index of the ray of `z` just below `A(β,T)`). The fractional term is `frac(r)`, not `1 − frac(r)`: going **down** one index from `⌊r⌋` costs the distance `frac(r)·π` from `A(β,T)` to the ray below it; `1 − frac(r)` is the cost of going **up** one index and appears in the `N* = N + 1` (FALSE) threshold `ε ≥ 1 − frac(r)`. For `β < 1/2` the phase term is `−(φ − φ*)/T = −|Δ|`, with `0 < |Δ| < (1−2β)/T²`. The term `(π/T)·frac(r)` is the distance from `A(β,T)` down to the ray of `z` below it; it ranges over `[0, π/T)` and is fixed by `(β, T)` and `A` alone. Two uniform consequences: (6.1) fails for every `A` with `A(1−β,T) ≥ A(β,T)·e^{Δ}` (in particular every symmetric `A`), and holds for every `A` with `A(1−β,T) ≤ A(β,T)·e^{Δ − π/T}`. If `V` is only required outside a sliver of `p`-positions, the requirement weakens to `N* = N`, i.e. `−frac(r) ≤ ε < 1 − frac(r)` (3.2), and the remaining `V` region is the sliver `(C_{j+1}(z)e^{Δ}, C_{j+1}(z))` of relative width `(φ − φ*)/π < (1−2β)/(πT)` (1.4).

For `β > 1/2` the generic requirement is the two-half-turn version: `log A(1−β,T) < log A(β,T) + (φ* − φ)/T − (π/T)(1 + frac(r))`, and the "except a bottom sliver" version is (6.1) itself.

---

## 7. Identities used (collected)

1. `log C_k(z*) − log C_k(z) = Δ = (φ* − φ)/T`, all `k` (compiled).
2. `φ − φ* = atan(T(1−2β)/(β(1−β) + T²))`, valid for all `0 < β < 1`, `T > 0` (product of arguments positive, difference in `(−π/2, π/2)`).
3. `0 < |Δ| < |1−2β|/T² ≤ 1/T²`; `|Δ|/(π/T) < |1−2β|/(πT)`; `Δ = −(1−2β)/T² + O(T⁻⁴)`.
4. `E ∧ V ⇔ False` (compiled `two_towers_false`); `R₁ ∧ V ⇔ φ* + N*π < L ≤ φ + Nπ ⇒ N* ≤ N` (`β < 1/2`).
5. `V ⇔ N* ≤ j ∨ (N* = j+1 ∧ φ* + (j+1)π < L)`, `j = ⌊(T log p − φ)/π⌋` (`β < 1/2`); `V ⇔ N* ≤ j−1 ∨ (N* = j ∧ φ* + jπ < L)` (`β > 1/2`).
6. With `k = k_after(z, A)`, `k* = k_after(z*, A*)`, `m = m* = 1`: `N* − N = ⌊r + ε⌋ − ⌊r⌋`, `ε = [T(log A* − log A) − (φ* − φ)]/π`; `N* ≤ N − 1 ⇔ ε < −frac(r)`.
7. Any mirror reference `A* ≥ p_min(z)` gives `C⁺(z*) > A* ≥ p_min(z)`, hence `¬V`, under either entry convention and any `m* ≥ 1`.

Nothing above evaluates an off-line zero, computes a retreat, or uses the direction RH ⇒ V.
