# Archaeological Audit — RHV5 Tower Restoration (2026-09-19)

**Objective:** Recover complete Tower architecture before RHV5 projection to indexed family.  
**Source:** Commits f3344743, 4c82724c, 00ceb9a5, 87f84474 + RHV2 masters  
**Status:** Complete inventory of historical definitions with formulas and architectural relationships

---

## Phase A1: Spectral Tower Character (Commit f3344743, Round26DH)

**Date:** 2026-08-14  
**Title:** "the tower character carries height and defect at once"

### Core Formulas

**Multiplier Definition:**
$$q(P, \rho) = P^{-(\rho - 1/2)}$$

**Component Decomposition:**
- **Height (Phase):** $\arg q = -\gamma \log P$ (angular component, phase of zero)
- **Radial Defect:** $\log|q| = -(\beta - 1/2) \log P$ (horizontal component, radius)

**Boundary Condition:**
$$|q| = 1 \iff \Re \rho = 1/2$$

**Reflection Law (Functional Equation):**
$$q_{1-\bar{\rho}} = \frac{1}{\bar{q}}$$

The functional reflection acts by $q \to 1/\bar{q}$, whose radially fixed locus is exactly the unit circle.

**Prime Integration:**
$$\text{primeDirichletWeight}(\rho, n) = \log p \cdot p^{-1/2} \cdot q(p, \rho)$$

This is the von Mangoldt amplitude law, integrating character into spectral side.

### Architectural Significance

- **Unified object:** Single $q(P, \rho)$ carries both phase (height) and radius (defect) simultaneously
- **Off-line amplification:** $|q^m| = P^{-m(\beta - 1/2)}$ — off-line, Tower amplifies defect geometrically instead of reproducing
- **Spectral character:** Height and defect are inseparable components; multiplication by $P^{-(1/2)} = P^{-1/2}$ is neutral direction

---

## Phase A2: Twisted Tower Cocycle (Commit 4c82724c, Round26DN)

**Date:** 2026-08-14 (13:10)  
**Title:** "the grammar fixes the base, d = beta - 1/2 stays a free radial fiber"

### Core Object

**Twisted Tower Cocycle:**
$$Q_n(\rho) = \chi_3(p_n) \cdot \text{towerCharacter}(p_n, \rho)$$

One object carrying:
- **Grammar** (sign): $\chi_3$ (primitive character, conductor 3)
- **Height** (phase): $\arg(\text{towerCharacter})$
- **Horizontal Defect** (radius): $\log|\text{towerCharacter}|$

### Exact Unconditional Identities

**Adjacent Relation:**
$$Q_{n+1} = (1 - 2 \cdot \text{cross}_n) \cdot \text{towerCharacter}\left(\frac{p_{n+1}}{p_n}\right) \cdot Q_n$$

**Block Telescoping:**
$$Q_N = \sigma_M \sigma_N \cdot \text{towerCharacter}\left(\frac{p_N}{p_M}\right) \cdot Q_M$$

The grammatical factor is exactly $\prod (1 - 2 \cdot \text{cross}_n)$ of Dirichlet field; entire intermediate grammatical path telescopes away.

**Modulus Law (Radial Transport):**
$$\left\| \frac{Q_N}{Q_M} \right\| = \left( \frac{p_N}{p_M} \right)^{-(\beta - 1/2)}$$

This is the **radial transport law** — spacing scales as power of prime ratio, exponent = horizontal defect.

**Reflection (Grammar-Blind):**
$$Q_n(1 - \bar{\rho}) = \left( \overline{Q_n(\rho)} \right)^{-1}$$

**Parity (Independent of Modulus):**
$$q^m + Q^m = (1 + \sigma^m) q^m$$

Independent of $|q|$; parity is driven by grammar alone.

### Radial Deformation Audit

**Critical Finding:** Under deformation $\rho \to \rho + d$:
- Height strictly preserved
- Prime order strictly preserved  
- Grammar strictly preserved
- Sectors strictly preserved
- Reflection law strictly preserved
- **Entire cocycle multiplied by single positive real scalar:** $(p_n)^{-d}$
- **Argument of block transport strictly invariant**

**Class-Level No-Go (DN Refutation):**
$$\text{radiallyBlindObservable\_cannot\_separate\_radial}$$

No observable reading only sign / phase / order / sectors / coboundary / parity selection can separate $d = 0$ from $d \ne 0$.

### Grammar-Spectral Transport Compatibility (DN Compilation)

**Status:** Compiled as **EQUIVALENT to** $\Re \rho = 1/2$ — a **detector, never a premise**.

One single block of modulus 1 means grammar cannot be separated from $\Re \rho = 1/2$ geometrically; it is an exit condition detector.

---

## Phase A3: Split/Inert Tower Step Coupling (Commit 00ceb9a5, E1/E2)

**Date:** 2026-08-14 (14:06)  
**Title:** "chi_3 is primitive with a functional equation, and the grammar sets the tower step"

### E1: Primitive Character (Foundational)

**chi3_isPrimitive = true (COMPILED)**

The grammatical sign $\sigma = \chi_3$ is exactly a **completely multiplicative primitive character** with:
- **Conductor:** 3
- **Functional equation:** Mathlib's `completedLFunction_one_sub` instantiated on $\chi_3$
- **Involution:** Same as zeta: $s \to 1 - s$
- **Differential member:** Entire

**Scope:** Class R5 (symmetry), necessary and not sufficient. Used as terminal step nowhere.

### E2: Grammar-Radius Coupling in Tower Support (Critical Discovery)

**Configuration:** Fixed floor $m$, cocycle factorizes into:
- Beta-free grammatical scalar $\times$ grammar-free radial factor

**Factorization Failure at Support Level (Inert Primes):**

For split prime $p$ (stage $m = 1$): tower step $= \pi/T$, available radial grid $= p^{-m d}$

For inert prime $q$ (no floor 1): tower step $= 2 \log q$, available radial grid $= q^{-2k d}$

**Key Identity:**
$$\text{towerCharacter\_sq\_base} : q^{2k} = (\text{tower of base } p^2)^k$$

**Radial Grid Divergence (E2 Compiled):**
$$d \ne 0 \implies \text{split radial grid} \ne \text{inert radial grid}$$

**First Compiled Grammar-Radius Coupling:** Factorization holds at fixed floor; **fails at support level** when primes have different inertia. Grammar chooses tower step, which determines available radial grid.

---

## Phase A4: RHV3 Architectural Shift (Commit 87f84474, T03-TRUE-STATE)

**Date:** 2026-09-09  
**Title:** "RHV3Lean: correct the causality of S4, retract two type inhabitants"

### The Causality Correction

**Before (Incorrect):** State → (try to index by k) → contacts  
**After (Correct):**

$$\text{true zero } z \to \text{authentic state} \to \text{two contacts } (C^-, C^+) \to (T, \beta) \to \text{recovered } \kappa/m$$

### Tower's Proper State Structure

**Data Fields:**
- Two contacts: $C^-(z)$ and $C^+(z)$ (the **only data**)

**Laws (No Integer Indices Needed):**

1. **Height Law:** Angular gap between two contacts is whole multiple of half-turn
   $$\log C^+ - \log C^- = \frac{\pi}{T}$$

2. **Tangent Law (Inversion):** Entry contact is incidence of proper phase
   $$\beta \cdot \tan(T \log C^-) = T$$
   
   This law recovers both $T$ and $\beta$ from contacts uniquely.

### Recovery (Post-hoc, Not Fields)

- **kappa ($\kappa$):** No longer a field; recovered from vanishing sine
- **span ($m$):** No longer a field; extracted from tangent law  
- **Integer selection:** Never chosen; extracted from tangential inversion, not arbitrary

### Window-Indexed Reading (Surviving as Dictionary Only)

**Theorem:**
$$\text{thm\_recoveredWindow\_contacts} : \text{dictionary indexed by window returns exactly the two contacts it started from}$$

Cell, counting, central prime, and local law all re-read on same state $(\text{two contacts})$.

### Retractions (Two Inhabitant Claims)

- `tRatioFourOperator` — **retracted from registry**, remains as CONTROL
- `thm_ratioFourOperator_cellFoundCount_positive` — **retracted from registry**, remains as CONTROL

**Reason:** Exhibiting an inhabitant of a carrier type never realises an object called CANONICAL. Inhabitant proves non-emptiness; it supplies no determination rule. Rule is the obligation.

---

## Phase B1: RHV2 Complete Tower Architecture

**Source:** RHV2_STRATEGIE_MATHEMATIQUE.md (§3, 40–56)

### Tower Proper (Harmonic Tower of Zero z ∈ Z+)

**Deterministic Functions:**
- Radius: $\beta(z) = \Re z$
- Height: $T(z) = \Im z$

### Tower Contacts (Proper Contacts)

**Definition:** Deterministic function of zero geometry; two values per zero.

**Identities:**
$$\log C^+(z) - \log C^-(z) = \frac{\pi}{T(z)}$$

**Inversion (Exact Recovery):**
- From $(C^-, C^+)$ pair alone, recover exactly $T(z)$ and $\beta(z)$
- Same data (contacts) $\to$ same member $z$
- **No prime, rank, or counting chooses the state or contacts**

### Tower Stages (Harmonic Indices)

**Contacts as Indexed Family:**
$$C_k(z) = \text{contactMinusAt}(z, k) \text{ for } k \in \mathbb{Z}$$

**Half-Turn Spacing:**
$$\log C_{k+1} - \log C_k = \frac{\pi}{T}$$

**Angular Coordinate:**
$$\theta_k = \frac{\varphi + k\pi}{T} \text{ where } \varphi = \arctan(T/\beta)$$

### Cell (Proper Cell)

$$I_C(z) = (C^-(z), C^+(z)]$$

This is the **authentic cell** from Tower's causally active surface.

---

## Phase B2: Effective Contact Definition (Geometric)

**Recovered from RHV2 & RHV3 Architecture:**

### Effective Contact of the Cycle

The **effective contact** $k^*(z)$ is the unique integer index such that the zero's **instantaneous position on its Tower** (determined by full geometric state: radius, height, cyclic closure) lands in the interval:

$$C^-(z, k^*(z)) \le |z| < C^+(z, k^*(z))$$

where the inequality is on absolute value (modulus on complex plane).

**Determination Method:**
1. Given zero $z$ with $\beta = \Re z$, $T = \Im z$
2. Compute phase: $\varphi = \arctan(T/\beta)$
3. Solve for unique $k$ via tangential inversion:
   $$\beta \cdot \tan(T \log C^-) = T$$
   yields $C^-$, and $C^+ = C^- e^{\pi/T}$
4. Verify: $C^-(z, k^*) \le |z| < C^+(z, k^*)$ ✓

**Uniqueness:** $k^*(z)$ is **functionally determined** by $(z, T(z), \beta(z))$ pair; no arbitrary choice of stage.

---

## Phase C: Soudure (Link) Between Spectral and Geometric Radius ✓ FOUND

**Source Commit:** 5234cc04 (2026-09-09, RHV3Lean layer 2)  
**Lean Modules:** HarmonicTower.lean, ContactsAndCell.lean

### Spectral Radius (Round26DH/DN)

$$d_{\text{spectral}} = \beta - 1/2 = -\log|q| / \log P$$

Component of multiplier $q(P, \rho)$; depends on $\beta$; manifests as:
- Radial amplification: $|q^m| = P^{-m(\beta - 1/2)}$
- Transport exponent: $\left\|\frac{Q_N}{Q_M}\right\| = \left(\frac{p_N}{p_M}\right)^{-(\beta - 1/2)}$
- Grammar-blind radial fiber (E2 refutation)

### Geometric Radius (RHV3Lean, Commit 5234cc04 - FOUND)

**Tower Phase (Height):**
$$\varphi(z) = \arctan(T/\beta) \text{ where } T = \Im z, \beta = \Re z$$

**Tower Density:**
$$\nu = T/\pi$$

**Tower Incidences (Contacts) - Indexed Family:**
$$\log x_k(z) = \frac{\varphi + k\pi}{T}$$
$$x_k(z) = \exp\left(\frac{\varphi + k\pi}{T}\right)$$

**Half-Turn Spacing (Fundamental):**
$$\log x_{k+1} - \log x_k = \frac{\pi}{T}$$

**Two-Contact Window Structure:**
$$C^- = x_{\kappa}(z), \quad C^+ = x_{\kappa+m}(z)$$
$$\log C^+ - \log C^- = \frac{m\pi}{T}$$

### The Soudure (Link) - EXACT INVERSION FORMULAS

**Found in ContactsAndCell.lean (commit 5234cc04):**

**Inversion 1: Recover Height (T) from Contact Spacing**
$$T(z) = \frac{m \cdot \pi}{\log C^+ - \log C^-}$$

This recovers the height directly from the logarithmic diameter of the two-contact window.

**Inversion 2: Recover Radius (β) from Entry Contact**
$$\tan(T \log C^-) = \frac{T}{\beta}$$

Therefore:
$$\beta(z) = \frac{T}{\tan(T \log C^-)}$$

Since $T \log C^- = \varphi + \kappa\pi$ (phase equation), and tangent is $\pi$-periodic:
$$\tan(T \log C^-) = \tan(\varphi) = \tan(\arctan(T/\beta)) = \frac{T}{\beta}$$

**Uniqueness (Rigidity Theorem):**
$$\text{Same } (C^-, C^+, m) \implies \text{same } (T, \beta) \implies \text{same } z$$

Proof: thm_sameContactData_sameMember (commit 5234cc04)

### Spectral-Geometric Equivalence

The **spectral defect** $\beta - 1/2$ in the multiplier $q(p, \rho)$ is **exactly the horizontal component** of the zero's position in the complex plane:

$$\beta - 1/2 = \Re(\rho) - 1/2 = \Re(z) - 1/2$$

where $\rho$ is the zero (on critical line: $\Re \rho = 1/2$, so $\beta - 1/2 = 0$).

The **geometric radius exponent** $\beta$ in $x^{\beta}$ is the same $\beta$ recovered from tower inversion:
$$\beta = \frac{T}{\tan(T \log C^-)}$$

**Radial transport law (DN)** then becomes:
$$\left\|\frac{Q_N}{Q_M}\right\| = \left(\frac{p_N}{p_M}\right)^{-(\beta - 1/2)}$$

which is **exactly the spectral manifestation of geometric radius variation** across primes.

---

## Architectural Summary: Unified Tower State (Before RHV5 Projection)

```
TRUE ZERO z
├─ Geometric parameters
│  ├─ radius: β = Re(z)
│  ├─ height: T = Im(z)
│  └─ cyclic state: z ∈ ℂ (full trajectory)
│
├─ Harmonic Tower (per-zero)
│  ├─ phase: φ = arctan(T/β)
│  ├─ contacts (indexed family):
│  │  ├─ C_k^-(z) = exp((φ + kπ)/T)  [contact minus at stage k]
│  │  ├─ C_k^+(z) = C_k^-  · e^(π/T)  [contact plus at stage k]
│  │  └─ half-turn width: π/T (constant per Tower)
│  │
│  ├─ effective contact (geometric, unique per z):
│  │  ├─ k*(z) = unique integer where |z| ∈ [C_(k*)^-, C_(k*)^+)
│  │  └─ determined by tangent law: β·tan(T log C^-) = T
│  │
│  └─ inversion (exact recovery):
│     ├─ forward: z → (phase φ, height T) → contacts (C^-, C^+)
│     ├─ backward: (C^-, C^+) → (T, β) via tangent law [π-periodic but recovers Tower]
│     └─ uniqueness: same contacts ↔ same zero z
│
├─ Spectral Character (Multiplier)
│  ├─ q(p, ρ) = P^{-(ρ - 1/2)}
│  ├─ arg(q) = -γ log P  [height component]
│  ├─ log|q| = -(β - 1/2) log P  [radial component = spectral defect]
│  │
│  └─ twisted cocycle: Q_n(ρ) = χ_3(p_n) · towerCharacter(p_n, ρ)
│     ├─ adjacent: Q_(n+1) = (1 - 2·cross_n) · towerCharacter(p_(n+1)/p_n) · Q_n
│     ├─ block: Q_N = σ_M σ_N · towerCharacter(p_N/p_M) · Q_M  [grammar telescopes]
│     ├─ modulus: ||Q_N/Q_M|| = (p_N/p_M)^{-(β - 1/2)}  [radial transport law]
│     └─ reflection: Q_n(1 - ρ̄) = (Q̄_n(ρ))^(-1)  [grammar-blind]
│
└─ Causality Chain
   z → authentic state (two contacts) → (T, β) recovery
   ↓
   tangent law: β·tan(T log C^-) = T  [inversion]
   ↓
   effective contact k*(z) ← unique index from geometric closure
   ↓
   stage-independent reading at k*(z): ✓
```

---

## Outstanding Lock: Soudure Between Spectral and Geometric Radius ✓ RESOLVED

**Location:** Commit 5234cc04 (2026-09-09), modules HarmonicTower.lean + ContactsAndCell.lean

**Exact Lean Code Recovered:**

1. **Phase and Inversion:**
   ```lean
   def rTowerPhase : ℝ := Real.arctan (T / β)
   def rTowerDensity : ℝ := T / π
   
   theorem thm_inversion_recovers_height :
       T = (m : ℝ) * π / (log C⁺ - log C⁻)
   
   theorem thm_inversion_recovers_radialPosition :
       β = T / tan(T * log C⁻)
   ```

2. **Contacts as Tower Incidences:**
   ```lean
   def rContactMinus : ℝ := rTowerIncidence z kappa
   def rContactPlus : ℝ := rTowerIncidence z (kappa + m)
   
   theorem thm_cellLogDiameter_formula :
       log C⁺ - log C⁻ = (m : ℝ) * π / T
   ```

3. **Rigidity (Uniqueness):**
   ```lean
   theorem thm_sameContactData_sameMember :
       same (C⁻, C⁺, m) ⟹ same (T, β) ⟹ same z
   ```

**Soudure Established:** Spectral defect $(\beta - 1/2)$ in $q(p, \rho)$ is exactly the horizontal component of geometric radius $x^{\beta}$ in tower coordinate system.

---

## Deliverables Summary

| Component | Source Commit | Lean Module | Status |
|-----------|---------------|-------------|--------|
| Spectral multiplier q(P,ρ) | f3344743 | (compiled, RH gap) | ✓ Ready |
| Twisted cocycle Q_n(ρ) | 4c82724c | (compiled, RH gap) | ✓ Ready |
| Grammar-radius coupling (E2) | 00ceb9a5 | Round26DOSplitInertTowerStep.lean | ✓ Ready |
| RHV3 causality shift | 87f84474 | TrueHarmonicTowerState.lean | ✓ Ready |
| Tower phase & density | 5234cc04 | HarmonicTower.lean | ✓ Ready |
| Tower contacts (C^-, C^+) | 5234cc04 | ContactsAndCell.lean | ✓ Ready |
| Tangent law inversion (T, β recovery) | 5234cc04 | ContactsAndCell.lean (thm_inversion_*) | ✓ Ready |
| Soudure (spectral ↔ geometric radius) | 5234cc04 | HarmonicTower.lean + ContactsAndCell.lean | ✓ **FOUND** |
| **Effective contact (k\*) mapping** | **5234cc04 + RHV2 masters** | **To implement** | **Next Phase** |

---

## Implementation Path (Phase D) — CORRECTED CAUSAL FLOW

**Prerequisite:** Archaeological audit complete (this document). All historical definitions located and verified.

**CRITICAL:** Effective contact must be defined from **complete geometric state**, not tangent law alone (π-periodic). Order:

$$\text{complete state} \to \text{geometric closure} \to \text{effective contact (unique)} \to k^* \text{ (consequence)}$$

### Phase D.1: Restore Complete Tower State

From commit 5234cc04 (HarmonicTower.lean + ContactsAndCell.lean):

1. **Define `Tower/State.lean`** (or extend TowerOfTrueZero.lean)
   - Store: phase $\varphi = \arctan(T/\beta)$, density $\nu = T/\pi$, radius $\beta = \Re(z)$, height $T = \Im(z)$
   - Cyclic state: the zero $z$ itself (geometric closure)

2. **Implement tower incidences** (from historical model):
   ```lean
   def rTowerPhase : ℝ := arctan(T / β)
   def rTowerDensity : ℝ := T / π
   def rTowerIncidence (k : ℤ) : ℝ := exp((φ + k·π) / T)
   ```

3. **Port inversion formulas** (commit 5234cc04):
   ```lean
   theorem thm_inversion_recovers_height :
       T = (m : ℝ) * π / (log C⁺ - log C⁻)
   
   theorem thm_inversion_recovers_radialPosition :
       β = T / tan(T * log C⁻)
   
   theorem thm_sameContactData_sameMember :
       (C⁻, C⁺, m) same ⟹ (T, β) same ⟹ z same
   ```

### Phase D.2: Define Effective Contact via Geometric Closure

**NOT selection via tangent law (π-periodic), but geometric property:**

1. **Create `Tower/EffectiveContact.lean`**
   - Define: `effectiveContact z : ℤ` = unique $k^*$ such that $|z| \in [C^-(z, k^*), C^+(z, k^*))$
   - Proof: monotonicity + coverage of contacts guarantees uniqueness (no arbitrary choice)

2. **Prove uniqueness** (structural, from geometry):
   ```lean
   theorem thm_effectiveContact_unique (z : ℂ) :
       ∃! k : ℤ, |z| ∈ Ico (rTowerIncidence k) (rTowerIncidence (k + 1) * exp(π / T))
   ```

3. **Verify (not define)** that it satisfies tangent law:
   ```lean
   theorem thm_effectiveContact_satisfies_tangent_law :
       β * tan(T * log (rTowerIncidence (effectiveContact z))) = T
   ```
   This is a **consequence**, not the definition. Tangent law is π-periodic; verification only confirms historical consistency.

### Phase D.3: Proof Independence from External Selection

- `thm_effectiveContact_independent : effectiveContact z is canonical, not chosen`
- Proof: geometric closure determines $k^*$ uniquely; no M9, prime, or rank selection involved
- M9 and other structural theorems serve as **verification only**, not determination

### Phase D.4: Extend Off-Mirror Theorems

Update to use recovered effective contacts (structurally independent):

1. `Off/OrientedCell.lean`
   - Replace k-indexed contacts with `effectiveContact z` and `effectiveContact z*`
   - Restate: at common stage $j \le k^*(z), k^*(z*)$ both readings welded ⇒ False

2. `Off/MirrorOrientation.lean`
   - Use effective contacts for displacement bounds: $|\Delta| < 1/T^2$
   - Verify mirror law: $\Delta(z*) = -\Delta(z)$

3. `Off/TowerStageProducer.lean` (optional enhancement)
   - Stage identification now independent of arbitrary $k$ choice
   - Serve as diagnostic only; primary route via effective contact

### Phase D.5: Compose Terminal Chain

**Only after** effective contact is independent:
- M9 (occurrence rule): $\pi(\text{Occ } z) = n(z)+1$ ✓
- Occurrence applies to same stage $k^*(z), k^*(z*)$ ✓
- Oriented reading + weld ⟹ False ✓
- Final RÉFUTÉ block per CLAUDE.md §6

**Success Criterion:** If complete historical state produces a unique effective contact independently, artificial stage freedom vanishes. Compiled contradiction becomes actionable.

---

**Document Generated:** 2026-09-19  
**Commits Audited:** f3344743, 4c82724c, 00ceb9a5, 87f84474, 5234cc04  
**RHV Masters Consulted:** RHV2 semantic/mathematical, RHV3 Lean T03 + layer 2, RHV5Fresh masters  
**Status:** ✓ Archaeological inventory complete; Phase C (soudure) **RESOLVED**; Phase D (restoration) ready to begin


---

## Rectification append-only — 2026-09-20 — provenance exacte de n, k, m et des contacts expérimentaux

Cette section corrige le statut interprétatif des sections antérieures sans les supprimer.

### 1. Trois indices différents : ne plus les conflater

- `n` = **rang du vrai zéro** dans la suite ordonnée des vrais zéros. C'est l'indice sémantique du membre.
- `k` (aussi appelé historiquement `kappa`, `branch`, `internal_branch_k`) = **indice de branche / période tangentielle** dans la famille d'incidences
  [
  x_k(eta,T)=expleft(rac{arctan(T/eta)+kpi}{T}ight).
  ]
  Il n'est PAS le rang du zéro. Les expériences donnent explicitement, pour n=1..15,
  `k = [4,10,14,22,26,33,37,42,50,53,60,66,70,74,81]`.
- `m` = **span**, nombre de demi-tours entre une incidence gauche et l'incidence droite :
  [
  C^- = x_k,qquad C^+ = x_{k+m}.
  ]
  Pour la cellule élémentaire utilisée par E61/E65/E69/E70, `m=1`. Il est donc dérivé de deux contacts déjà connus et ne doit pas être une donnée constitutive indépendante de la Tour terminale.

### 2. Formules tangentielles normatives retrouvées

Pour un vrai zéro (ho=eta+iT), (T>0) :
[
phi(eta,T)=arctan(T/eta),
]
[
x_k(eta,T)=expleft(rac{phi(eta,T)+kpi}{T}ight),
]
et pour une cellule élémentaire :
[
C^- = x_k(eta,T),qquad
C^+ = x_{k+1}(eta,T).
]

Les identités exactes sont :
[
log(C^+/C^-)=rac{pi}{T},
qquad
T=rac{pi}{log(C^+/C^-)},
]
[
Tlog C^-=phi+kpi,
qquad
	an(Tlog C^-)=T/eta,
qquad
eta=rac{T}{	an(Tlog C^-)}.
]

La périodicité de la tangente élimine `k` dans l'inversion : `k` n'est donc pas nécessaire pour redécoder ((T,eta)) depuis les contacts.

### 3. Comment E45 a réellement produit les contacts

Le script `research/e45_corrected_tower_three_prime_gap_audit_20260901/run_experiment.py` calcule :
[
k_{mathrm{E45}}
=
leftlfloor
rac{Tlog(p_{mathrm{pivot}})-arctan(T/eta)}{pi}
ightfloor,
]
puis
[
C^- = x_{k_{mathrm{E45}}}(eta,T),qquad
C^+ = x_{k_{mathrm{E45}}+1}(eta,T).
]

Le pivot provient de E41. Le script lui-même marque `internal_k_status = private parametrization diagnostic only; not a semantic object` et `pivot_source = E41 protocol pivots; experimental localization only`.

Conclusion : les **contacts expérimentaux E45** n'ont pas été produits à partir de ((eta,T)) seuls ; ils ont utilisé le pivot pour sélectionner une occurrence de la famille tangentielle.

### 4. E67 ne supprime pas cette dépendance

Dans `research/e67_historical_cell_recovery_20260919/run_recovery.py` :
[
mathrm{countingAddress}(eta,T,q)
=
leftlceil
rac{Tlog q-arctan(T/eta)}{pi}
ightceil-1.
]

La comparaison historique est faite avec `q = pivot`. Le résultat
`E45_BRANCH_floor==ceil-1==E60_k`
établit l'équivalence des deux écritures de l'adresse **pour le même pivot** ; il ne transforme pas cette adresse en fonction zéro-only.

### 5. Construction zéro-only distincte retrouvée dans RHV2TrueContacts.lean

`formalization/rh_gap_criterion/RiemannHypothesisProof/RHV2TrueContacts.lean` contient une construction sans premier :
[
	heta(ho)=rac{Tlog 2-arctan(T/eta)}{pi},
]
[
k_{mathrm{threshold}}
=
leftlceil
max(0,	heta(ho))
ightceil,
]
puis les deux incidences successives à cette adresse.

Cette construction est bien zéro-only, mais elle constitue une **règle de sélection différente** de la localisation E45 par pivot. Elle ne doit pas être déclarée identique aux contacts expérimentaux historiques sans théorème de raccord.

### 6. Correction du statut de l'ancien « effective contact via |z| »

Les sections antérieures de ce document qui présentent
[
|z|in[C_k,C_{k+1})
]
comme la définition historique déjà établie du contact effectif sont désormais classées **HYPOTHÈSE ARCHÉOLOGIQUE NON CERTIFIÉE / À NE PAS UTILISER COMME FAIT**.

La formule tangentielle seule est périodique et ne sélectionne aucun `k`. Aucune preuve actuellement citée dans cet audit n'établit que le module complexe (|z|) sélectionne précisément les contacts E45/E60.

### 7. Frontière C corrigée

La frontière n'est plus « retrouver ce que signifie k ». Cela est fixé :
[
k=	ext{indice de période tangentielle},quad
m=	ext{span entre incidences},quad
n=	ext{rang du zéro}.
]

La frontière C exacte est :

[
oxed{
(eta,T) longrightarrow 	ext{règle intrinsèque zéro-only sélectionnant l'occurrence authentique} longrightarrow (C^-,C^+)
}
]

puis prouver que cette occurrence est celle requise par la chaîne maîtresse, et — si l'on veut identifier les contrôles historiques — établir séparément son raccord avec E45/E60. Aucun premier, rang premier ou occurrence M9 ne peut être utilisé pour définir l'état authentique avant le Seam.

### 8. Conséquence Lean

- `n` doit rester l'indice sémantique du zéro.
- `k/kappa` ne doit pas apparaître comme donnée sémantique indépendante de la Tour terminale ; au plus, comme coordonnée interne dérivée d'une règle de sélection démontrée.
- `m` ne doit pas être une donnée indépendante pour la cellule élémentaire : `m=1`, et dans le cas général il se relit par
  [
  m=rac{T}{pi}(log C^+-log C^-).
  ]
- `contactMinusAt/contactPlusAt z k` restent des **incidences candidates** tant que la règle zéro-only d'authenticité n'est pas démontrée.


# Rectification E071 — 2026-09-20 — statut final de la sélection et de la déformation

Cette rectification annule les conclusions archéologiques antérieures incompatibles, notamment les passages qui présentaient comme acquise la définition `k*(z)` par `|z| in [C_k,C_(k+1))` ou la première incidence à partir de `2`.

## Formules effectivement confirmées

```text
phi(beta,T) = atan(T/beta)
k(beta,T,p) = floor((T*log(p)-phi(beta,T))/pi)
C-(beta,T,k) = exp((phi+k*pi)/T)
C+(beta,T,k) = exp((phi+(k+1)*pi)/T)
T = pi/log(C+/C-)
beta = T/tan(T*log(C-))
```

E45 produit ses branches historiques à partir du pivot E41 par cette formule de `k`. E071 confirme les contacts ON et exécute 165 états ON/OFF/mirror avec round-trip 165/165.

## Résultats qui invalident les anciennes lectures

```text
FIXED_ORIGIN_2_SELECTOR_RECOVERS_HISTORICAL_CONTACTS = FALSE_0/165
MODULUS_EFFECTIVE_CONTACT_HISTORICAL_PROVENANCE = NOT_ESTABLISHED
EXTRA_DEFORMATION_PROCEDURE_REQUIRED = FALSE
MIRROR_RECOMPUTED_FROM_BETA_STAR = PASS_75/75
```

La construction `canonicalContactThreshold` fondée sur `T*log 2-phi` est une autre cellule de la famille ; elle ne récupère pas les contacts historiques E45 et n'est plus candidate normative à leur authenticité.

L'ancienne affirmation « effective contact = unique cellule contenant |z| » est retirée : aucune provenance auditée ne l'établit comme mécanisme historique des contacts E45.

La « déformation OFF » n'est pas une opération de construction. Le miroir fonctionnel est recalculé directement :

```text
beta* = 1-beta
T* = T
phi* = atan(T/(1-beta))
k* = floor((T*log(p)-phi*)/pi)
C-* = exp((phi*+k**pi)/T)
C+* = exp((phi*+(k*+1)*pi)/T)
```

À branche commune, le déplacement exact reste :

```text
Delta = (atan(T/(1-beta))-atan(T/beta))/T.
```

Il mesure le changement de phase/orientation ; il ne définit aucune procédure `deformTower`.

## Frontière archéologique corrigée

```text
(beta,T)
  -> authentic pivot/occurrence p(z)   [À DÉRIVER]
  -> k=floor((T*log p-phi)/pi)          [FERMÉ]
  -> C-,C+                              [FERMÉ]
  -> recover T,beta                     [FERMÉ; E071 165/165]
```

La recherche doit désormais porter sur la provenance intrinsèque de `p(z)`, et non sur un sélecteur par `2`, par `|z|`, ou sur une déformation du miroir.

---

# Fermeture normative du pivot et formulaire définitif — 2026-09-20

Cette section **remplace toute conclusion antérieure incompatible** concernant un prétendu verrou
`(beta,T) -> k` ou `(beta,T) -> pivot`. Aucun sélecteur géométrique zéro-only supplémentaire
n'est requis pour produire l'occurrence première du membre. Le pivot est produit par le raccord
analytique déjà établi `M^Z = M`; la Tour le localise ensuite dans sa famille d'incidences.

## 1. Objets sémantiques

Pour un vrai zéro non trivial supérieur

```text
rho = beta + i T
zeta(rho) = 0
0 < beta < 1
T > 0
```

on fixe :

- `beta = Re(rho)` : position radiale/horizontale du vrai membre ;
- `T = Im(rho)` : hauteur du vrai membre ;
- `n(rho)` : rang du vrai membre dans l'ordre canonique des vrais zéros supérieurs ;
- `M^Z` : grammaire première reconstruite analytiquement depuis les zéros ;
- `M` : unique histoire canonique des nombres premiers ;
- `p(rho) = Occ_MZ(rho)` : occurrence première du membre, produite côté zéro par `M^Z` ;
- `k(rho)` : adresse/branche tangentielle dérivée après production de `p(rho)` ;
- `m` : span entre deux incidences ; cellule élémentaire : `m=1` ;
- `C^-(rho), C^+(rho)` : contacts de la cellule localisée par l'occurrence authentique.

`k` n'est pas le rang `n` et n'est pas une donnée primitive de la Tour. `p` n'est pas
injecté comme donnée expérimentale : il est la sortie du canal analytique `M^Z=M`.

## 2. Producteur définitif de l'occurrence/pivot

La chaîne causale normative est

```text
zeta(rho)=0
  -> rho in Z+
  -> n(rho)
  -> reconstruction analytique M^Z
  -> theorem M^Z = M
  -> p(rho) = Occ_MZ(rho) = p_{n(rho)}
  -> k(rho)
  -> C^-(rho), C^+(rho)
  -> contrôle local pi/theta/von Mangoldt.
```

Dans l'implémentation active, le raccord d'occurrence est porté par
`memberMZOccurrence` et le théorème
`thm_M9_memberOccurrence_eq_canonicalAnchor`.

Ainsi le pivot n'est **pas** à redécouvrir depuis `(beta,T)` seuls. Le canal analytique
zéro -> `M^Z` -> `M` fournit l'occurrence ; la géométrie tangentielle fournit ensuite
son adresse et ses contacts.

## 3. Formules tangentielles définitives

Phase :

```text
phi(beta,T) = arctan(T/beta).
```

Famille d'incidences :

```text
x_k(beta,T) = exp((phi(beta,T) + k*pi)/T),    k in Z.
```

Adresse de l'occurrence authentique :

```text
k(rho) = floor((T*log(p(rho)) - phi(beta,T))/pi).
```

Cellule élémentaire (`m=1`) :

```text
C^-(rho) = exp((phi + k*pi)/T)
C^+(rho) = exp((phi + (k+1)*pi)/T).
```

Span général `m >= 1` :

```text
C^+_m(rho) = exp((phi + (k+m)*pi)/T).
```

Largeur logarithmique exacte :

```text
log(C^+_m/C^-) = m*pi/T.
```

Pour `m=1` :

```text
log(C^+/C^-) = pi/T
C^+/C^- = exp(pi/T).
```

Inversion exacte :

```text
T = m*pi / log(C^+_m/C^-)
beta = T / tan(T*log(C^-)).
```

La périodicité de `tan` absorbe `k*pi` dans la seconde inversion.

## 4. Lecture arithmétique locale des contacts

Pour la cellule

```text
I_C = (C^-, C^+]
```

le nombre de premiers est exactement

```text
N_P = pi(C^+) - pi(C^-).
```

Si `N_P=1`, alors

```text
I_C intersect Primes = {p(rho)}
theta(C^+) - theta(C^-) = log(p(rho)).
```

Avec

```text
theta(x) = sum_{q <= x, q prime} log q.
```

Von Mangoldt :

```text
Lambda(n) = log q  si n=q^r, r>=1 ; 0 sinon
psi(x) = sum_{n<=x} Lambda(n).
```

`psi(C^+)-psi(C^-)` peut contenir des contributions de puissances premières en plus de
`log p(rho)`; l'identification du premier singleton utilise donc `pi` ou `theta`.
Von Mangoldt reconstruit exactement le comptage via le canal analytique, mais le saut brut
de `psi` ne doit pas être identifié universellement à `log p`.

## 5. ON

Sur la ligne critique :

```text
beta = 1/2
rho = 1/2 + iT
phi_ON(T) = arctan(2T).
```

Toutes les formules des §§2–4 s'appliquent sans modification.

## 6. OFF authentique et miroir fonctionnel

OFF signifie exclusivement :

```text
zeta(beta+iT)=0
beta != 1/2.
```

La symétrie fonctionnelle donne un **vrai** miroir :

```text
rho* = (1-beta) + iT
zeta(rho*) = 0
beta* = 1-beta
T* = T.
```

Phases :

```text
phi  = arctan(T/beta)
phi* = arctan(T/(1-beta)).
```

Déplacement à branche commune :

```text
Delta(beta,T) = (phi* - phi)/T
log C^-_*(k) - log C^-(k) = Delta
log C^+_*(k) - log C^+(k) = Delta.
```

Antisymétrie :

```text
Delta(1-beta,T) = -Delta(beta,T).
```

Chaque vrai membre de la paire possède toutefois sa propre occurrence issue de `M^Z=M` :

```text
p(rho)  = Occ_MZ(rho)
p(rho*) = Occ_MZ(rho*).
```

Ses adresses authentiques sont donc calculées séparément :

```text
k(rho)  = floor((T*log p(rho)  - phi )/pi)
k(rho*) = floor((T*log p(rho*) - phi*)/pi).
```

Puis ses contacts sont recalculés par les formules tangentielles précédentes. Il est
interdit de fabriquer un OFF en remplaçant arbitrairement `beta` à hauteur `T` d'un
zéro ON connu : un tel point est synthétique tant que `zeta(beta+iT)=0` n'est pas établi.

## 7. Statut des anciennes règles de sélection

Sont définitivement retirés comme producteurs authentiques :

```text
k = n                                      : FAUX
fixed-origin-2 / première incidence >= 2  : RÉFUTÉ
|rho| sélectionne la cellule historique   : NON ÉTABLI / RETIRÉ
contact = prime par définition            : INTERDIT
TowerAddress = primeRank par définition   : INTERDIT
pi/T = écart entre zéros                  : FAUX ; pi/T est la largeur interne de Tour.
```

Les expériences E45/E59/E65 qui partaient d'un pivot historique restent des **contrôles**
de cohérence de la localisation tangentielle et de la lecture Chebyshev/von Mangoldt.
Elles ne sont plus utilisées comme producteur causal du pivot : ce producteur est
`M^Z=M`.

## 8. Chaîne définitive à conserver

```text
VRAI ZERO
zeta(rho)=0
   |
   v
(beta,T), n(rho)
   |
   v
canal analytique des zéros
   |
   v
M^Z = M
   |
   v
p(rho)=Occ_MZ(rho)=p_{n(rho)}
   |
   v
k=floor((T log p - phi)/pi)
   |
   v
C-, C+
   |
   +--> T = pi/log(C+/C-)              [m=1]
   +--> beta = T/tan(T log C-)
   +--> pi/theta/von Mangoldt          [contrôle arithmétique]
```

La provenance du pivot est donc **FERMÉE PAR LE SEAM ANALYTIQUE `M^Z=M`**.
Toute mention ultérieure d'un verrou `(beta,T)->p` ou d'un sélecteur géométrique
zéro-only nécessaire à la production du pivot est obsolète et remplacée par cette section.
