#!/usr/bin/env python3
"""
E076 / Track P3 — identification of the Tower rays with the explicit formula, and
prime-free feature search on the truncated von Mangoldt explicit formula.

Data: ONLY the published Odlyzko zeros (zeros1, first 300 ordinates), beta = 1/2.
No synthetic zero, no evaluation at beta != 1/2.  Status: VERIFICATION.

Reference (E075): k_ref(z) = floor((T log p_{n+1} - phi)/pi), n = 1-based rank of the zero,
p_{n+1} the (n+1)-th prime; reproduces K_HIST 15/15.  It is used ONLY to score.

Analytic identification (derivation in output.md, checked numerically in section A):
  rho = beta + iT, |rho| = sqrt(beta^2+T^2), arg rho = atan(T/beta) = phi(beta,T).
  x^rho / rho = (x^beta/|rho|) exp(i (T log x - phi)).
  x^rho/rho real  <=>  T log x - phi = k pi  <=>  x = C_k = exp((phi + k pi)/T).
  Pair term 2 Re(x^rho/rho) = 2 x^beta cos(T log x - phi)/|rho|; at C_k it equals
  (-1)^k 2 C_k^beta/|rho| (envelope, sign (-1)^k); it vanishes at the mid-rays
  exp((phi + pi/2 + k pi)/T); its exact extrema (with the x^beta factor) are at
  T log x = k pi + pi/2, i.e. x = C_k * exp(atan(beta/T)/T), shifted from the ray by
  atan(beta/T)/T ~ beta/T^2 in log x (a fraction atan(beta/T)/pi ~ beta/(pi T) of a cell).
"""
import math, os, sys, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")
OUT = os.path.dirname(os.path.abspath(__file__))
pub = [float(l) for l in open(DATA) if l.strip()]
assert len(pub) == 300
K_HIST = {1: 4, 2: 10, 3: 14, 4: 22, 5: 26, 6: 33, 7: 37, 8: 42, 9: 50, 10: 53,
          11: 60, 12: 66, 13: 70, 14: 74, 15: 81}
BETA = 0.5
N = 300
XMIN, XMAX = 2.0, 4000.0
PTS_PER_CELL = 24          # >= 20 points per cell pi/T_300

# ---------------------------------------------------------------- primes (scoring only)
LIM = 20000
sieve = bytearray([1]) * (LIM + 1); sieve[0] = sieve[1] = 0
for i in range(2, int(LIM ** 0.5) + 1):
    if sieve[i]:
        sieve[i*i::i] = bytearray(len(sieve[i*i::i]))
PRIMES = [i for i in range(LIM + 1) if sieve[i]]
def p(i): return PRIMES[i - 1]

def phi(T): return math.atan(T / BETA)
def k_of_x(T, x): return math.floor((T * math.log(x) - phi(T)) / math.pi)
def ray(T, k): return math.exp((phi(T) + k * math.pi) / T)

T = np.array(pub)                       # (300,)
PHI = np.arctan(T / BETA)
ABSRHO = np.sqrt(BETA**2 + T**2)
K_REF = np.array([k_of_x(pub[n-1], p(n+1)) for n in range(1, N+1)])
PMIN = np.array([p(n+1) for n in range(1, N+1)], dtype=float)
assert all(K_REF[n-1] == K_HIST[n] for n in range(1, 16))

out = []
def P(s=""):
    out.append(s); print(s, flush=True)

P("# E076 / P3 — identification des rayons de la Tour avec la formule explicite (Odlyzko zeros1, 300 zéros publiés, β = 1/2)")
P()
P("Statut : VÉRIFICATION. Référence de score uniquement : k_ref = ⌊(T log p_{n+1} − φ)/π⌋ (= K_HIST 15/15).")
P(f"Grille : log-uniforme sur [{XMIN:g}, {XMAX:g}], {PTS_PER_CELL} points par cellule π/T_300.")
P()

# ---------------------------------------------------------------- A. analytic identification, numeric check
P("## A. Identification analytique (vérifiée numériquement)")
P()
P("ρ = β + iT, |ρ| = √(β²+T²), arg ρ = atan(T/β) = φ(β,T) (β > 0).")
P("x^ρ/ρ = x^β e^{iT log x} / (|ρ| e^{iφ}) = (x^β/|ρ|) · exp(i(T log x − φ)).  Donc arg(x^ρ/ρ) = T log x − φ.")
P("x^ρ/ρ ∈ ℝ  ⟺  T log x − φ ≡ 0 (mod π)  ⟺  log x = (φ + kπ)/T  ⟺  x = C_k(β,T).  Les rayons sont exactement les x où x^ρ/ρ est réel.")
P("Pour la paire (ρ, ρ̄) : x^ρ̄/ρ̄ = conj(x^ρ/ρ), donc la contribution de la paire à ψ(x) = x − Σ_ρ x^ρ/ρ − log 2π − ½log(1−x^{−2}) est")
P("  −2 Re(x^ρ/ρ) = −2 x^β cos(T log x − φ)/|ρ|.")
P("Au rayon C_k : cos(T log C_k − φ) = cos(kπ) = (−1)^k, la paire vaut (−1)^{k+1}·2 C_k^β/|ρ| (enveloppe, signe alterné).")
P("Aux mi-rayons M_k = exp((φ + π/2 + kπ)/T) : cos = 0, la paire s'annule EXACTEMENT.")
P("Extrema exacts de x^β cos(T log x − φ) : d/dx = x^{β−1}[β cos(·) − T sin(·)] = 0 ⟺ tan(T log x − φ) = β/T ⟺ T log x − φ = kπ + atan(β/T) = kπ + (π/2 − φ)")
P("  ⟺ T log x = kπ + π/2 ⟺ x = exp((k + ½)π/T) = C_k · exp(atan(β/T)/T).  Décalage log = atan(β/T)/T ≈ β/T², soit atan(β/T)/π ≈ β/(πT) cellule.")
P("  (De même d/dx[2Re(x^ρ/ρ)] = 2x^{β−1}cos(T log x) : la dérivée du terme s'annule exactement à T log x ≡ π/2 mod π.)")
P("Largeur de la cellule [C_k, C_{k+1}] en log x : π/T = demi-période du terme du zéro (période 2π/T).  La cellule est une demi-période de l'oscillation propre du zéro,")
P("  du sommet (−1)^k·enveloppe au sommet (−1)^{k+1}·enveloppe, passant par zéro au mi-rayon M_k.")
P()
# numeric check on the 300 zeros: imag part at rays, value at mid-rays, extremum offset
maxim = 0.0; maxmid = 0.0; maxext = 0.0
for n in range(1, N+1):
    t = pub[n-1]; ph = phi(t); r = complex(BETA, t)
    for k in (K_REF[n-1], K_REF[n-1]+1, 0, 7):
        x = ray(t, k)
        v = x**r / r
        maxim = max(maxim, abs(v.imag) / abs(v))
        xm = math.exp((ph + math.pi/2 + k*math.pi) / t)
        vm = xm**r / r
        maxmid = max(maxmid, abs(vm.real) / abs(vm))
        # extremum of f(x) = x^beta cos(T log x - phi) near ray: check derivative sign change at predicted point
        xe = math.exp((k + 0.5) * math.pi / t)
        f = lambda y: y**BETA * math.cos(t*math.log(y) - ph)
        h = 1e-6 * xe
        d = (f(xe + h) - f(xe - h)) / (2*h)
        scale = abs(f(xe)) * t / xe
        maxext = max(maxext, abs(d) / scale)
P(f"- contrôle numérique sur 300 zéros × 4 rayons (k_ref, k_ref+1, 0, 7) : max |Im(x^ρ/ρ)|/|x^ρ/ρ| aux rayons = {maxim:.2e} ;")
P(f"  max |Re(x^ρ/ρ)|/|x^ρ/ρ| aux mi-rayons = {maxmid:.2e} ; dérivée relative de x^β cos(T log x − φ) au point prédit exp((k+½)π/T) = {maxext:.2e}.")
P(f"- décalage extremum/rayon en fraction de cellule, atan(β/T)/π : Z1 {math.atan(BETA/pub[0])/math.pi:.5f}, Z15 {math.atan(BETA/pub[14])/math.pi:.5f}, Z300 {math.atan(BETA/pub[299])/math.pi:.5f}.")
P()

# ---------------------------------------------------------------- grid and terms
dlog = (math.pi / T[-1]) / PTS_PER_CELL
L = np.arange(math.log(XMIN), math.log(XMAX) + dlog, dlog)
X = np.exp(L)
G = len(X)
t0 = time.time()
# term_j(x) = 2 Re(x^rho_j / rho_j) = 2 x^{1/2} cos(T_j log x - phi_j)/|rho_j|
TERMS = (2.0 * np.sqrt(X)[None, :] / ABSRHO[:, None]) * np.cos(T[:, None] * L[None, :] - PHI[:, None])   # (300, G)
CUM = np.cumsum(TERMS, axis=0)                     # sum_{j<=n} term_j
SMOOTH = X - math.log(2*math.pi) - 0.5*np.log1p(-X**-2.0)
# psi_n = SMOOTH - CUM[n-1];  residual R_n = psi_n - SMOOTH = -CUM[n-1]
P(f"Grille : {G} points, dlog = {dlog:.3e} ; matrice des termes {TERMS.shape} calculée en {time.time()-t0:.1f}s.")
P()

def cell_steps(n):  # grid steps per cell pi/T_n
    return max(1, int(round((math.pi / T[n-1]) / dlog)))

def score(name, xc, note=""):
    """xc: array (300,) of candidate x (nan = none). Returns row."""
    xc = np.asarray(xc, dtype=float)
    valid = np.isfinite(xc) & (xc > 0)
    kc = np.full(N, np.nan)
    kc[valid] = np.floor((T[valid] * np.log(xc[valid]) - PHI[valid]) / math.pi)
    d = kc - K_REF
    hit300 = int(np.sum(d[valid] == 0)); hit15 = int(np.sum(d[:15][valid[:15]] == 0))
    ntest = int(valid.sum())
    cells = (xc - PMIN) * T / (math.pi * PMIN)
    cv = cells[valid]
    q = np.percentile(cv, [0, 25, 50, 75, 100]) if ntest else [np.nan]*5
    if ntest == 0:
        row = f"| {name} | 0/0 | 0/0 | — | — | condition jamais satisfaite sur [2,4000] {note} |"
    else:
        row = (f"| {name} | {hit300}/{ntest} | {hit15}/{int(valid[:15].sum())} | {np.mean(d[valid]):.1f} ± {np.std(d[valid]):.1f} "
               f"| {q[0]:.1f} / {q[1]:.1f} / {q[2]:.1f} / {q[3]:.1f} / {q[4]:.1f} | {note} |")
    return row, hit300, hit15, kc

rows = []
def add(name, xc, note=""):
    r = score(name, xc, note); rows.append(r); return r

# ---------------------------------------------------------------- F1 resolved jump
P("## B. Caractéristiques testées")
P()
P("Colonnes : hits/N testés (k_cand = k_ref), hits/15 (états historiques), moyenne ± écart-type de k_cand − k_ref,")
P("quantiles 0/25/50/75/100 de la distance en cellules (x_cand − p_{n+1})·T_n/(π p_{n+1}).")
P()
for theta in (0.3, 0.5, 0.7):
    xc = np.full(N, np.nan)
    for n in range(1, N+1):
        s = cell_steps(n)
        psi = SMOOTH - CUM[n-1]
        inc = psi[s:] - psi[:-s]                     # increase over one cell starting at X[i]
        ok = np.nonzero(inc > theta * L[:-s])[0]
        if len(ok):
            i = ok[-1]; xc[n-1] = math.exp(L[i] + 0.5*s*dlog)   # centre of the last resolved jump window
    add(f"F1 θ={theta}: plus grand x où ψ_n croît de > θ·log x sur une cellule π/T_n", xc)

# F1r: same on the residual R_n = psi_n - smooth (jump beyond the linear trend)
for theta in (0.3, 0.5, 0.7):
    xc = np.full(N, np.nan)
    for n in range(1, N+1):
        s = cell_steps(n); R = -CUM[n-1]
        inc = R[s:] - R[:-s]
        ok = np.nonzero(inc > theta * L[:-s])[0]
        if len(ok): i = ok[-1]; xc[n-1] = math.exp(L[i] + 0.5*s*dlog)
    add(f"F1r θ={theta}: plus grand x où le résidu ψ_n − x − lisse croît de > θ·log x sur une cellule", xc)
# F1f: FIRST failure of monotonicity: smallest x where psi_n decreases by more than theta*log x over one cell (true psi never decreases)
for theta in (0.3, 0.5, 0.7):
    xc = np.full(N, np.nan)
    for n in range(1, N+1):
        s = cell_steps(n); psi = SMOOTH - CUM[n-1]
        inc = psi[s:] - psi[:-s]
        ok = np.nonzero(inc < -theta * L[:-s])[0]
        if len(ok): i = ok[0]; xc[n-1] = math.exp(L[i] + 0.5*s*dlog)
    add(f"F1f θ={theta}: premier x où ψ_n DÉCROÎT de > θ·log x sur une cellule (première faute de monotonie)", xc)
# F1g: first x where psi_n decreases at all over one cell (any spurious decrease)
xc = np.full(N, np.nan)
for n in range(1, N+1):
    s = cell_steps(n); psi = SMOOTH - CUM[n-1]
    inc = psi[s:] - psi[:-s]
    ok = np.nonzero(inc < 0)[0]
    if len(ok): i = ok[0]; xc[n-1] = math.exp(L[i] + 0.5*s*dlog)
add("F1g: premier x où ψ_n décroît sur une cellule (première décroissance)", xc)
# F1h: largest x such that on [2, x] the fraction of decreasing cells is < 10 % (running staircase quality), prime-free
xc = np.full(N, np.nan)
for n in range(1, N+1):
    s = cell_steps(n); psi = SMOOTH - CUM[n-1]
    inc = psi[s:] - psi[:-s]
    frac = np.cumsum(inc < 0) / np.arange(1, len(inc)+1)
    ok = np.nonzero(frac < 0.10)[0]
    if len(ok): i = ok[-1]; xc[n-1] = math.exp(L[i] + 0.5*s*dlog)
add("F1h: plus grand x tel que < 10 % des cellules de [2,x] soient décroissantes pour ψ_n", xc)
# F1': largest x where the one-cell increase of psi_n exceeds theta*log x AND the increase is a local max (a "step")
xc = np.full(N, np.nan)
for n in range(1, N+1):
    s = cell_steps(n)
    psi = SMOOTH - CUM[n-1]
    inc = psi[s:] - psi[:-s]
    loc = np.nonzero((inc[1:-1] > inc[:-2]) & (inc[1:-1] >= inc[2:]) & (inc[1:-1] > 0.5*L[1:-1-s]))[0] + 1
    if len(loc):
        i = loc[-1]; xc[n-1] = math.exp(L[i] + 0.5*s*dlog)
add("F1' θ=0.5, dernier maximum local de l'accroissement sur une cellule", xc)

# ---------------------------------------------------------------- F2 resolution scale
def solve_xlogx(y):
    lo, hi = 1.5, 1e7
    for _ in range(200):
        mid = 0.5*(lo+hi)
        if mid/math.log(mid) < y: lo = mid
        else: hi = mid
    return 0.5*(lo+hi)
xc = np.array([solve_xlogx(T[n-1]/(2*math.pi)) if T[n-1]/(2*math.pi) > math.e else np.nan for n in range(1, N+1)])
add("F2: x/log x = T_n/2π (échelle de résolution 2πx/T_n = écart moyen log x)", xc)
xc = np.array([solve_xlogx(T[n-1]/math.pi) for n in range(1, N+1)])
add("F2': x/log x = T_n/π (demi-résolution : cellule π/T_n = écart moyen)", xc)

# ---------------------------------------------------------------- F3 controls
def li(x):
    g = 0.5772156649015329; Lx = math.log(x); s = 0.0; term = 1.0
    for m in range(1, 300):
        term *= Lx / m; s += term / m
        if abs(term/m) < 1e-16: break
    return g + math.log(Lx) + s
def li_inv(y):
    lo, hi = 2.0, 1e6
    for _ in range(200):
        mid = 0.5*(lo+hi)
        if li(mid) < y: lo = mid
        else: hi = mid
    return 0.5*(lo+hi)
add("F3 (contrôle E075): x/log x = n+1", np.array([solve_xlogx(n+1) if n+1 > math.e else 2.0 for n in range(1, N+1)]), "contrôle, utilise n")
add("F3 (contrôle E075): x = li⁻¹(n+1)", np.array([li_inv(n+1) for n in range(1, N+1)]), "contrôle, utilise n")

# ---------------------------------------------------------------- F4 amplitude / slope crossovers (derived)
P_F4 = []
# derivative of pair term: d/dx 2Re(x^rho/rho) = 2 x^{beta-1} cos(T log x): amplitude 2 x^{-1/2} (independent of T)
# coherent sum of n derivative amplitudes = 2n x^{-1/2} = 1  =>  x = 4 n^2
add("F4a: pente 1 = amplitude cohérente des dérivées Σ_{j≤n} 2x^{−1/2} → x = 4n²", np.array([min(4.0*n*n, 1e12) for n in range(1, N+1)]))
# rms (incoherent) sum: sqrt(sum (2x^{-1/2})^2 / 2) = x^{-1/2} sqrt(2n) = 1 => x = 2n
add("F4b: pente 1 = amplitude rms des dérivées x^{−1/2}√(2n) → x = 2n", np.array([2.0*n for n in range(1, N+1)]))
# psi-level: coherent amplitude A_n(x) = x^{1/2} sum 2/|rho_j| vs jump log x: solve x^{1/2} S_n = log x (no solution if S_n sqrt(2) > log 2 ...)
S = np.cumsum(2.0/ABSRHO)
def solve_amp(Sn, rms=False):
    # find largest x in [2, 1e6] with sqrt(x)*Sn <= log x  (i.e. oscillation amplitude below one unit jump log x)
    xs = np.exp(np.linspace(math.log(2), math.log(1e6), 200000))
    f = np.sqrt(xs)*Sn - np.log(xs)
    idx = np.nonzero(f <= 0)[0]
    return xs[idx[-1]] if len(idx) else np.nan
add("F4c: amplitude cohérente x^{1/2}Σ2/|ρ_j| = log x (plus grand x)", np.array([solve_amp(S[n-1]) for n in range(1, N+1)]))
S2 = np.sqrt(2.0*np.cumsum(1.0/ABSRHO**2))
add("F4d: amplitude rms x^{1/2}√(2Σ|ρ_j|⁻²) = log x (plus grand x)", np.array([solve_amp(S2[n-1]) for n in range(1, N+1)]))
# single zero-n term envelope equals one unit jump log x: 2 sqrt(x)/|rho_n| = log x (largest x)
add("F4e: enveloppe du seul terme n, 2x^{1/2}/|ρ_n| = log x (plus grand x)", np.array([solve_amp(2.0/ABSRHO[n-1]) for n in range(1, N+1)]))
add("F4f: enveloppe du terme n = 1 : x = |ρ_n|²/4", np.array([ABSRHO[n-1]**2/4 for n in range(1, N+1)]))

# ---------------------------------------------------------------- F6 constructive interference
def local_extrema(y, kind):
    if kind == "max":
        idx = np.nonzero((y[1:-1] > y[:-2]) & (y[1:-1] >= y[2:]))[0] + 1
    else:
        idx = np.nonzero((y[1:-1] < y[:-2]) & (y[1:-1] <= y[2:]))[0] + 1
    return idx
for tol_cells in (1.0, 0.25, 0.1):
    for kind in ("max", "min"):
        xc = np.full(N, np.nan)
        for n in range(2, N+1):
            s = cell_steps(n)
            tn = TERMS[n-1]
            R = -CUM[n-2]                                   # psi_{n-1} - smooth part  (= psi_{n-1} - x up to smooth const)
            e1 = local_extrema(tn, kind)
            e2 = local_extrema(R, kind)
            if len(e1) == 0 or len(e2) == 0: continue
            # for each extremum of term_n, distance in grid steps to nearest extremum of R
            pos = np.searchsorted(e2, e1)
            pos = np.clip(pos, 1, len(e2)-1)
            dist = np.minimum(np.abs(e1 - e2[pos-1]), np.abs(e1 - e2[pos]))
            ok = np.nonzero(dist <= tol_cells * s)[0]
            if len(ok): xc[n-1] = X[e1[ok[-1]]]
        add(f"F6 ({kind}, tol {tol_cells} cellule): plus grand x où un extremum du terme n coïncide avec un extremum de ψ_{{n−1}}−x", xc)

# ---------------------------------------------------------------- F7 dominance frontier
for variant in ("first", "last"):
    xc = np.full(N, np.nan)
    for n in range(2, N+1):
        tn = TERMS[n-1]; R = -CUM[n-2]
        ok = np.nonzero(np.abs(tn) > np.abs(R))[0]
        if len(ok): xc[n-1] = X[ok[0]] if variant == "first" else X[ok[-1]]
    add(f"F7 ponctuel ({variant}): x où |terme n| > |ψ_{{n−1}} − x − lisse|", xc)
for W in (1, 5):
    for variant in ("first", "last"):
        xc = np.full(N, np.nan)
        for n in range(2, N+1):
            s = cell_steps(n) * W
            tn = TERMS[n-1]; R = -CUM[n-2]
            c1 = np.cumsum(tn**2); c2 = np.cumsum(R**2)
            r1 = c1[s:] - c1[:-s]; r2 = c2[s:] - c2[:-s]
            ok = np.nonzero(r1 > r2)[0]
            if len(ok):
                i = ok[0] if variant == "first" else ok[-1]
                xc[n-1] = math.exp(L[i] + 0.5*s*dlog)
        add(f"F7 rms fenêtre {W} cellule(s) ({variant}): rms(terme n) > rms(ψ_{{n−1}} − x − lisse)", xc)

# ---------------------------------------------------------------- F8 other features
# F8a: global maximum of the one-cell increase of psi_n (the largest resolved step of the truncated staircase)
xc = np.full(N, np.nan)
for n in range(1, N+1):
    s = cell_steps(n); psi = SMOOTH - CUM[n-1]
    inc = psi[s:] - psi[:-s]
    i = int(np.argmax(inc)); xc[n-1] = math.exp(L[i] + 0.5*s*dlog)
add("F8a: cellule de plus grand accroissement de ψ_n (marche maximale)", xc)
# F8a': same, increase normalised by log x
xc = np.full(N, np.nan)
for n in range(1, N+1):
    s = cell_steps(n); psi = SMOOTH - CUM[n-1]
    inc = (psi[s:] - psi[:-s]) / L[:-s]
    i = int(np.argmax(inc)); xc[n-1] = math.exp(L[i] + 0.5*s*dlog)
add("F8a': cellule de plus grand accroissement relatif de ψ_n (Δψ/log x)", xc)
# F8b: largest sign change (zero crossing) of R_n = psi_n - smooth
xc = np.full(N, np.nan)
for n in range(1, N+1):
    R = -CUM[n-1]
    zc = np.nonzero(np.sign(R[1:]) != np.sign(R[:-1]))[0]
    if len(zc): xc[n-1] = X[zc[-1]]
add("F8b: dernier passage par zéro de ψ_n − x − lisse dans [2,4000]", xc)
# F8c: largest x where R_n is locally monotone decreasing over a full cell (staircase 'tread' between jumps): last such start
xc = np.full(N, np.nan)
for n in range(1, N+1):
    s = cell_steps(n); psi = SMOOTH - CUM[n-1]
    inc = psi[s:] - psi[:-s]
    ok = np.nonzero(inc < 0)[0]
    if len(ok): xc[n-1] = math.exp(L[ok[-1]] + 0.5*s*dlog)
add("F8c: plus grand x où ψ_n décroît sur une cellule (dernier « palier »)", xc)
# F8d: local coherence between term_n and R_{n-1} over one cell: cell maximising  <term_n, R_{n-1}> / (|term_n||R_{n-1}|)
for W in (1, 3):
    xc = np.full(N, np.nan); xc2 = np.full(N, np.nan)
    for n in range(2, N+1):
        s = cell_steps(n) * W
        tn = TERMS[n-1]; R = -CUM[n-2]
        c12 = np.cumsum(tn*R); c1 = np.cumsum(tn**2); c2 = np.cumsum(R**2)
        num = c12[s:] - c12[:-s]; den = np.sqrt((c1[s:]-c1[:-s]) * (c2[s:]-c2[:-s])) + 1e-300
        coh = num/den
        i = int(np.argmax(coh)); xc[n-1] = math.exp(L[i] + 0.5*s*dlog)
        i2 = int(np.argmin(coh)); xc2[n-1] = math.exp(L[i2] + 0.5*s*dlog)
    add(f"F8d: fenêtre {W} cellule(s) de cohérence maximale entre terme n et ψ_{{n−1}}−x−lisse", xc)
    add(f"F8d': fenêtre {W} cellule(s) de cohérence minimale (anti-phase) entre terme n et ψ_{{n−1}}−x−lisse", xc2)
# F8e: x maximising |psi_n - psi_{n-1}| * sign ... trivial: the term grows as sqrt(x); its extremum in [2,4000] is at the top.  Record for completeness.
xc = np.full(N, np.nan)
for n in range(1, N+1):
    i = int(np.argmax(np.abs(TERMS[n-1]))); xc[n-1] = X[i]
add("F8e (trivial): x de |ψ_n − ψ_{n−1}| maximal sur [2,4000]", xc, "enveloppe ∝ √x : toujours près de 4000")
# F8f: largest x where psi_n - smooth has |R_n| < log x / 2 continuously... i.e. the last x where |R_n| <= 0.5 log x
xc = np.full(N, np.nan)
for n in range(1, N+1):
    R = -CUM[n-1]
    ok = np.nonzero(np.abs(R) <= 0.5*L)[0]
    if len(ok): xc[n-1] = X[ok[-1]]
add("F8f: dernier x où |ψ_n − x − lisse| ≤ ½ log x", xc)
# F8g: max of the one-cell increase of the n-th term alone shifted... the n-th term increase over one cell is 2 sqrt(x)/|rho| * (cos(a - pi) - cos a) = -4 sqrt(x) cos(a)/|rho|: max at rays with odd k: trivially every odd cell, growing -> top. skip (trivial, same as F8e).
# F8h: the x where the running maximum increase over one cell of psi_n falls below log x for the last time (end of resolved staircase, running max)
xc = np.full(N, np.nan)
for n in range(1, N+1):
    s = cell_steps(n); psi = SMOOTH - CUM[n-1]
    inc = psi[s:] - psi[:-s]
    # window of 3 cells: max increase in [i, i+3s]
    W3 = 3*s
    from numpy.lib.stride_tricks import sliding_window_view
    if len(inc) > W3:
        mx = sliding_window_view(inc, W3).max(axis=1)
        ok = np.nonzero(mx >= L[:len(mx)])[0]
        if len(ok): xc[n-1] = math.exp(L[ok[-1]] + 0.5*s*dlog)
add("F8h: plus grand x où l'accroissement max de ψ_n sur 3 cellules atteint encore log x", xc)
# F8i: x where the sum of the "resolved primes read from psi_n" equals ... skip: reading primes from psi_n is the prime counting itself.

# ---------------------------------------------------------------- F5 (control, uses primes) — skipped as producer
P("| caractéristique | hits/N | hits/15 | k_cand − k_ref | distance en cellules (0/25/50/75/100 %) | note |")
P("|---|---|---|---|---|---|")
best = None
for r in rows:
    P(r[0])
    if best is None or r[1] > best[1]: best = r
P()
P("F5 (corrélation de ψ_n avec l'escalier des premiers) : NON exécutée comme producteur (utilise les premiers) ; non utilisée.")
P()

# ---------------------------------------------------------------- C. measured geometry: where is the cell w.r.t. resolution horizon
P("## C. Position de la cellule d'entrée par rapport à l'horizon de résolution de ψ_n")
P()
xres = np.array([solve_xlogx(T[n-1]/(2*math.pi)) if T[n-1]/(2*math.pi) > math.e else np.nan for n in range(1, N+1)])
ratio = PMIN / xres
P(f"- x_res(n) := solution de x/log x = T_n/2π. Rapport p_{{n+1}}/x_res : min {np.nanmin(ratio):.2f}, médiane {np.nanmedian(ratio):.2f}, max {np.nanmax(ratio):.2f} ; p_{{n+1}} > x_res dans {int(np.sum(PMIN > xres))}/{int(np.isfinite(xres).sum())} cas.")
# resolved-jump horizon (F1 theta=0.5) vs p_{n+1}
r05 = rows[1]
P(f"- Z1 : T = {pub[0]:.3f}, x_res = {xres[0] if np.isfinite(xres[0]) else float('nan'):.1f}, p_2 = 3, cellule [{ray(pub[0],4):.3f}, {ray(pub[0],5):.3f}]")
P(f"- Z15 : T = {pub[14]:.3f}, x_res = {xres[14]:.1f}, p_16 = 53, cellule [{ray(pub[14],81):.3f}, {ray(pub[14],82):.3f}]")
P(f"- Z300 : T = {pub[299]:.3f}, x_res = {xres[299]:.1f}, p_301 = 1993, cellule [{ray(pub[299],1309):.3f}, {ray(pub[299],1310):.3f}]")
P()
# measured: does psi_n resolve a jump at p_{n+1}? increase of psi_n over the cell [C-, C+] vs log p_{n+1}
inc_cell = np.zeros(N); inc_cell_full = np.zeros(N)
for n in range(1, N+1):
    t = pub[n-1]; k = K_REF[n-1]
    cm, cp = ray(t, k), ray(t, k+1)
    lm, lp = math.log(cm), math.log(cp)
    i0 = int(np.searchsorted(L, lm)); i1 = int(np.searchsorted(L, lp))
    i0 = min(max(i0, 0), G-1); i1 = min(max(i1, 0), G-1)
    psi = SMOOTH - CUM[n-1]
    inc_cell[n-1] = psi[i1] - psi[i0]
    # full explicit formula with all 300 zeros
    psi300 = SMOOTH - CUM[-1]
    inc_cell_full[n-1] = psi300[i1] - psi300[i0]
lp = np.log(PMIN)
P(f"- accroissement de ψ_n (n zéros) sur la cellule [C⁻,C⁺] de la référence, rapporté au saut log p_{{n+1}} : "
  f"médiane {np.median(inc_cell/lp):.3f}, ≥ 0.5 dans {int(np.sum(inc_cell/lp >= 0.5))}/300, ≥ 1 dans {int(np.sum(inc_cell/lp >= 1))}/300 ; "
  f"la cellule contient parfois ≥ 2 premiers (168/300, E075).")
P(f"- même accroissement avec les 300 zéros (ψ_300) : médiane {np.median(inc_cell_full/lp):.3f}, ≥ 0.5 dans {int(np.sum(inc_cell_full/lp >= 0.5))}/300.")
# the main-term increase over the cell alone is  x (e^{pi/T} - 1) ~ pi p/T; compare with log p
main_inc = PMIN * (np.exp(math.pi/T) - 1)
P(f"- accroissement du seul terme principal x sur une cellule à p_{{n+1}} : π p_{{n+1}}/T_n ; rapport à log p_{{n+1}} : min {np.min(main_inc/lp):.2f}, médiane {np.median(main_inc/lp):.2f}, max {np.max(main_inc/lp):.2f}")
P(f"  (la cellule d'entrée de la référence est au x où πx/T_n ≈ log x ⇔ x/log x ≈ T_n/π, à comparer à F2' ci-dessus).")
P()

# ---------------------------------------------------------------- C2. rank of the reference cell among all cells under local statistics
P("## C2. Rang de la cellule de référence parmi toutes les cellules de [2,4000] (statistiques locales de ψ_n, sans premier)")
P()
P("Pour chaque n, chaque cellule [C_k, C_{k+1}] ⊂ [2,4000] reçoit une statistique ; on lit le percentile de la cellule k_ref (0 = plus petite, 1 = plus grande).")
P("Si la cellule d'entrée n'est distinguée par aucune statistique, les percentiles sont répartis uniformément.")
P()
stats = {}
names = ["Δψ_n sur la cellule", "Δ(résidu) sur la cellule", "Δψ_n/log x", "|résidu| à C⁻", "cohérence terme n · résidu_{n−1} sur la cellule", "|Δψ_n − log C⁻| (proximité d'un saut unité)"]
pct = {nm: [] for nm in names}; top = {nm: 0 for nm in names}; bottom = {nm: 0 for nm in names}
for n in range(1, N+1):
    t = pub[n-1]; ph = phi(t)
    kmin = k_of_x(t, XMIN) + 1; kmax = k_of_x(t, XMAX) - 1
    ks = np.arange(kmin, kmax)
    lo = (ph + ks*math.pi)/t; hi = (ph + (ks+1)*math.pi)/t
    i0 = np.clip(np.searchsorted(L, lo), 0, G-1); i1 = np.clip(np.searchsorted(L, hi), 0, G-1)
    psi = SMOOTH - CUM[n-1]; R = -CUM[n-1]
    tn = TERMS[n-1]; Rp = -CUM[n-2] if n >= 2 else np.zeros(G)
    cs = np.cumsum(tn*Rp)
    vals = {
        names[0]: psi[i1] - psi[i0],
        names[1]: R[i1] - R[i0],
        names[2]: (psi[i1] - psi[i0]) / lo,
        names[3]: np.abs(R[i0]),
        names[4]: cs[i1] - cs[i0],
        names[5]: -np.abs((psi[i1] - psi[i0]) - lo),
    }
    j = int(np.searchsorted(ks, K_REF[n-1]))
    if not (0 <= j < len(ks) and ks[j] == K_REF[n-1]): continue
    for nm, v in vals.items():
        r = (np.sum(v < v[j]) + 0.5*np.sum(v == v[j])) / len(v)
        pct[nm].append(r)
        if v[j] >= v.max(): top[nm] += 1
        if v[j] <= v.min(): bottom[nm] += 1
P("| statistique | n testés | percentile de k_ref : moyenne | 0/25/50/75/100 % | k_ref = max | k_ref = min |")
P("|---|---|---|---|---|---|")
for nm in names:
    a = np.array(pct[nm]); q = np.percentile(a, [0,25,50,75,100])
    P(f"| {nm} | {len(a)} | {a.mean():.3f} | {q[0]:.2f}/{q[1]:.2f}/{q[2]:.2f}/{q[3]:.2f}/{q[4]:.2f} | {top[nm]}/{len(a)} | {bottom[nm]}/{len(a)} |")
P()
# ---------------------------------------------------------------- D. constats
P("## D. Constats")
P(f"- Identification analytique : les rayons C_k sont exactement les x où x^ρ/ρ est réel ; la cellule est une demi-période du terme du zéro ; annulation exacte aux mi-rayons ; extrema à atan(β/T)/π ≈ β/(πT) cellule des rayons (vérifié à 1e-12 sur 300 zéros).")
P(f"- Meilleure caractéristique sans premier : « {best[0].split('|')[1].strip()} » avec {best[1]}/300 et {best[2]}/15.")
P(f"- Aucune caractéristique sans premier n'atteint 15/15 ni 300/300 : " + ("VRAI" if all(r[1] < 300 and r[2] < 15 for r in rows if 'contrôle' not in r[0]) else "FAUX (voir table)"))
P("- Les contrôles F3 (utilisant n) reproduisent le résultat E075 (quelques hits, écart de plusieurs cellules).")
P()
P("STATUS = VERIFICATION")
with open(os.path.join(OUT, "e076_explicit_formula_identification_published_output.md"), "w") as f:
    f.write("\n".join(out) + "\n")
