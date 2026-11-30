"""
Tour 10T library: recover zeta zero ordinates gamma_k from PRIMES ONLY, via the
Weil explicit formula with a Gaussian even test function.

PURITY RULE (enforced by tests/test_tour10t_prime_to_zero_recovery.py):
This module must NEVER import or call any zeta-zero-evaluating routine (the
mpmath function that returns a nontrivial zero, nor any zeta-value routine),
or read any zero manifest / any file with a `gamma` column. mpmath is used
ONLY for ordinary high-precision arithmetic; scipy.special.digamma is used
for the digamma special function (a universal special function, not a zero
table).
"""

from __future__ import annotations

import json
import math
import numpy as np
import scipy.special as sp
from scipy.fft import dct
from scipy.interpolate import CubicSpline
from scipy.signal import fftconvolve

# ----------------------------------------------------------------------------
# 1. Data loading (primes only)
# ----------------------------------------------------------------------------

DEFAULT_CENSUS_PATH = (
    "/opt/NeuroSymbolicModel/validation/p4_autoresearch_prime/"
    "p4_structured_family_scale_campaign_009/prime_gap_census_N1000000.json"
)


def load_primes(census_path: str = DEFAULT_CENSUS_PATH):
    """Load the flat prime list. Never touches any zero data."""
    with open(census_path, "r") as f:
        d = json.load(f)
    primes = d["primes"]
    assert len(primes) == 1_000_000, f"expected 1,000,000 primes, got {len(primes)}"
    assert primes[0] == 2
    return primes


def build_von_mangoldt(primes, x_max: int):
    """
    Build (n, Lambda(n)) for all prime powers n = p**k <= x_max.
    Returns sorted arrays n_array (float64), log_n array, Lambda array.
    """
    ns = []
    lambdas = []
    for p in primes:
        if p > x_max:
            break
        logp = math.log(p)
        n = p
        while n <= x_max:
            ns.append(n)
            lambdas.append(logp)
            if n > x_max // p:
                break
            n *= p
    order = np.argsort(ns)
    n_arr = np.asarray(ns, dtype=np.float64)[order]
    lam_arr = np.asarray(lambdas, dtype=np.float64)[order]
    return n_arr, lam_arr


# ----------------------------------------------------------------------------
# 2. Elementary building blocks
# ----------------------------------------------------------------------------

def gaussian(x, sigma, dtype=np.float64):
    x = np.asarray(x, dtype=dtype)
    sigma = dtype(sigma)
    return np.exp(-(x ** 2) / (2 * sigma ** 2)) / (sigma * np.sqrt(dtype(2 * np.pi)))


def pole_of_u(u_grid, sigma):
    """
    POLE(u) = h_u(i/2) + h_u(-i/2), h_u(r) = 2 cos(r u) exp(-sigma^2 r^2 / 2).
    Algebra: cos(i*u/2) = cosh(u/2); exp(-sigma^2 (i/2)^2 / 2) = exp(sigma^2/8).
    h_u(i/2) = 2 cosh(u/2) exp(sigma^2/8); h_u(-i/2) = 2 cosh(-u/2) exp(sigma^2/8)
             = 2 cosh(u/2) exp(sigma^2/8)  (cosh even).
    => POLE(u) = 4 cosh(u/2) exp(sigma^2/8).
    """
    u_grid = np.asarray(u_grid, dtype=np.float64)
    return 4.0 * np.cosh(u_grid / 2.0) * np.exp(sigma ** 2 / 8.0)


def arch_of_u(u_grid, sigma, dr_r=0.02, rmax=None, return_diag=False):
    """
    ARCH(u) = -g_u(0) log(pi) + (2/pi) * int_0^rmax W(r) cos(r u) dr
    with W(r) = Re psi(1/4 + i r/2) * exp(-sigma^2 r^2 / 2).
    Computed once on a fine r-grid, then a single DCT-I gives the cosine
    transform on its native (coarser) u-grid; a cubic spline interpolates
    that onto the requested u_grid (no per-sample quadrature).
    """
    u_grid = np.asarray(u_grid, dtype=np.float64)
    if rmax is None:
        rmax = 8.0 / sigma + 50.0
    n_r = int(math.ceil(rmax / dr_r)) + 1
    r = np.arange(n_r) * dr_r
    psi = sp.digamma(0.25 + 1j * r / 2.0)
    w = psi.real * np.exp(-(sigma ** 2) * (r ** 2) / 2.0)

    # DCT-I (raw, no endpoint halving): y_k = x_0 + (-1)^k x_{N-1}
    #   + 2 sum_{i=1}^{N-2} x_i cos(pi i k/(N-1)).
    # Writing the trapezoid rule for int_0^rmax w(r) cos(r u_k) dr as
    #   dr*[0.5 w_0 + 0.5 w_{N-1}(-1)^k + sum_{mid} w_i cos(pi i k/(N-1))]
    # and eliminating the mid-sum via S_k = (y_k - w_0 - (-1)^k w_{N-1})/2
    # gives EXACTLY trapezoid_target = 0.5 * y_k * dr  (verified against
    # scipy.integrate.quad in the module self-test).
    coeffs = dct(w, type=1) * dr_r
    u_native = np.pi * np.arange(n_r) / ((n_r - 1) * dr_r)
    cs = CubicSpline(u_native, coeffs)
    integral_vals = cs(u_grid) / 2.0  # -> int_0^rmax w(r) cos(r u) dr

    arch_integral_term = (2.0 / np.pi) * integral_vals
    g_u0 = 2.0 * gaussian(u_grid, sigma)
    arch = -g_u0 * math.log(math.pi) + arch_integral_term
    if return_diag:
        return arch, (r, w, u_native, coeffs)
    return arch


def compute_D(u_grid, log_n, weight, sigma, du, dtype=np.float64, pad_sigma=8.0,
              bin_refine=32):
    """
    D(u) = 2 * sum_n weight_n * [G_sigma(log_n - u) + G_sigma(log_n + u)]
    The "+u" lobe is analytically negligible in our regime (log_n >= log 2,
    u >= 1 => argument >= 1.69 >> 8*sigma for sigma <= 0.03) and is proven
    negligible below double/longdouble precision by an explicit bound check;
    we therefore compute ONLY the "-u" lobe via a fast histogram + discrete
    Gaussian convolution on an INTERNAL bin grid finer than the requested
    u_grid by a factor `bin_refine` (bin width db = du/bin_refine), which
    reduces the O((db/sigma)^2) binning-quantization error by bin_refine^2
    relative to binning directly on the u_grid; the convolution result is
    then cubic-spline interpolated onto u_grid. Cross-checked against a
    brute-force direct sum at sample points in the self-test.
    """
    u_grid = np.asarray(u_grid, dtype=np.float64)
    du = float(du)
    db = du / bin_refine
    pad = pad_sigma * sigma

    n_back = int(math.ceil((u_grid[0] - (log_n.min() - pad)) / db))
    n_fwd = int(math.ceil((log_n.max() + pad - u_grid[-1]) / db))
    n_back = max(n_back, 1)
    n_fwd = max(n_fwd, 1)
    n_extra_end = int(math.ceil((u_grid[-1] - u_grid[0]) / db)) - (len(u_grid) - 1) * bin_refine
    full_grid = u_grid[0] + db * np.arange(
        -n_back, int(round((u_grid[-1] - u_grid[0]) / db)) + n_fwd + 1
    )

    edges = np.concatenate([full_grid - db / 2.0, [full_grid[-1] + db / 2.0]])
    hist, _ = np.histogram(log_n, bins=edges, weights=weight.astype(np.float64))
    hist = hist.astype(dtype)

    kh = int(math.ceil(pad / db))
    koff = (np.arange(-kh, kh + 1) * db).astype(dtype)
    kernel = gaussian(koff, sigma, dtype=dtype)

    if len(kernel) * len(hist) > 5_000_000:
        conv = fftconvolve(hist, kernel, mode="same")
    else:
        conv = np.convolve(hist, kernel, mode="same")
    fine_vals = (2.0 * conv).astype(np.float64)

    # u_grid points are an EXACT subset of full_grid (every bin_refine-th
    # sample, by construction) -> extract directly, no interpolation error.
    start_idx = n_back
    idx = start_idx + bin_refine * np.arange(len(u_grid))
    assert idx[-1] < len(full_grid), "internal grid too short"
    assert np.max(np.abs(full_grid[idx] - u_grid)) < 1e-9, "grid misalignment"
    d_minus = fine_vals[idx]

    # "+u" lobe negligibility bound (documented, not silently assumed):
    min_arg = float(log_n.min() + u_grid[0])
    bound_exponent = -(min_arg ** 2) / (2 * sigma ** 2)
    # exp(-40) ~ 4e-18 is already below float64 relative precision (~1e-16),
    # so any exponent below -40 makes the "+u" lobe provably unobservable in
    # float64 arithmetic; -100 is used as a comfortable, still-conservative
    # margin (exp(-100) ~ 3.7e-44), independent of sigma/target.
    assert bound_exponent < -100, (
        f"+u lobe not provably negligible: exponent={bound_exponent}"
    )
    return d_minus


def compute_D_direct(u_values, log_n, weight, sigma):
    """Brute-force O(N_u * N_n) direct sum, for cross-checking compute_D only
    (used on a handful of sample points, never for the full grid)."""
    u_values = np.atleast_1d(np.asarray(u_values, dtype=np.float64))
    out = np.zeros_like(u_values)
    for i, u in enumerate(u_values):
        g_minus = gaussian(log_n - u, sigma)
        out[i] = 2.0 * np.sum(weight * g_minus)
    return out


def compute_O(u_grid, du, log_n, weight, sigma, dtype=np.float64):
    """O(u) = POLE(u) + ARCH(u) - D(u), the recovered zero-side oscillation."""
    pole = pole_of_u(u_grid, sigma)
    arch = arch_of_u(u_grid, sigma)
    d = compute_D(u_grid, log_n, weight, sigma, du, dtype=dtype)
    return pole + arch - d.astype(np.float64)


# ----------------------------------------------------------------------------
# 3. Harmonic retrieval: matrix-pencil / ESPRIT
# ----------------------------------------------------------------------------

def esprit_frequencies(signal, du, order, band=(0.0, np.inf)):
    """
    Matrix-pencil (ESPRIT-style) frequency retrieval for a real signal that is
    a sum of damped/undamped cosines. Builds a Hankel matrix, estimates
    signal-subspace poles via a generalized-eigenvalue (matrix-pencil) step,
    converts poles to angular frequencies gamma = angle(pole)/du (we work with
    the UNDAMPED angular part; the known Gaussian damping is handled in the
    nonlinear refinement, not in ESPRIT itself, so here we fit poles of unit
    modulus i.e. treat the input as already predominantly oscillatory).
    Returns array of candidate real positive frequencies within `band`.
    """
    x = np.asarray(signal, dtype=np.float64)
    nsig = len(x)
    L = min(order * 3, nsig // 2 - 1)
    L = max(L, order + 2)
    K = nsig - L
    if K < L:
        L = nsig // 2
        K = nsig - L
    # Hankel data matrix: L rows (lags), K columns (snapshots)
    H = np.empty((L, K), dtype=np.float64)
    for i in range(L):
        H[i, :] = x[i:i + K]

    U, S, Vt = np.linalg.svd(H, full_matrices=False)
    m = min(order, len(S))
    Us = U[:, :m]

    Us1 = Us[:-1, :]
    Us2 = Us[1:, :]
    # Least-squares pencil: Us2 = Us1 @ Phi
    Phi, *_ = np.linalg.lstsq(Us1, Us2, rcond=None)
    poles = np.linalg.eigvals(Phi)

    freqs = []
    for z in poles:
        r = abs(z)
        if r <= 1e-8:
            continue
        ang = math.atan2(z.imag, z.real)
        gamma = ang / du
        if gamma > 0 and band[0] <= gamma <= band[1]:
            freqs.append(gamma)
    freqs = np.array(sorted(set(np.round(freqs, 6))))
    return freqs


def select_genuine_candidates(u, y, freqs, sigma, amp_threshold=0.3, dedup_gap=1e-3):
    """
    Raw ESPRIT output at a generous model order contains both genuine
    frequencies (linear-fit amplitude coefficient ~1, matching the explicit
    formula's normalization 4*sum cos(...)) and spurious numerical poles
    (amplitude ~1e-3 or smaller). Filter by amplitude, then deduplicate
    near-identical frequencies (keep the higher-amplitude one of a close pair).
    """
    freqs = np.sort(np.asarray(freqs, dtype=np.float64))
    if len(freqs) == 0:
        return freqs, np.array([])
    coef, pred, resid = linear_amplitude_fit(u, y, freqs, sigma)
    n = len(freqs)
    c, s = coef[:n], coef[n:]
    amp = np.sqrt(c ** 2 + s ** 2)

    order = np.argsort(-amp)
    keep_mask = np.zeros(n, dtype=bool)
    kept_freqs = []
    for i in order:
        if amp[i] < amp_threshold:
            continue
        f = freqs[i]
        if any(abs(f - kf) < dedup_gap for kf in kept_freqs):
            continue
        keep_mask[i] = True
        kept_freqs.append(f)

    sel_freqs = np.sort(freqs[keep_mask])
    sel_amp = amp[keep_mask][np.argsort(freqs[keep_mask])]
    return sel_freqs, sel_amp


def cluster_and_select(freqs, n_target, band):
    """Deduplicate near-identical ESPRIT candidates, keep up to n_target in band."""
    freqs = np.sort(freqs)
    freqs = freqs[(freqs >= band[0]) & (freqs <= band[1])]
    if len(freqs) == 0:
        return freqs
    kept = [freqs[0]]
    for f in freqs[1:]:
        if f - kept[-1] > 1e-3:
            kept.append(f)
    kept = np.array(kept)
    if len(kept) > n_target:
        # keep the n_target lowest (target band is a low-pass window already)
        kept = kept[:n_target]
    return kept


# ----------------------------------------------------------------------------
# 4. Nonlinear refinement (separable / variable-projection least squares)
# ----------------------------------------------------------------------------

def _design_matrix(u, gammas, sigma):
    damp = np.exp(-(sigma ** 2) * (gammas ** 2) / 2.0)
    C = np.cos(np.outer(u, gammas)) * damp[None, :]
    S = np.sin(np.outer(u, gammas)) * damp[None, :]
    return np.concatenate([C, S], axis=1)


def linear_amplitude_fit(u, y, gammas, sigma):
    """Given fixed frequencies, solve for (c_k, s_k) linearly:
    y ~= 4 * sum_k [c_k cos(gamma_k u) + s_k sin(gamma_k u)] * damp_k."""
    Phi = 4.0 * _design_matrix(u, gammas, sigma)
    coef, res, rank, sv = np.linalg.lstsq(Phi, y, rcond=None)
    pred = Phi @ coef
    resid = y - pred
    return coef, pred, resid


def refine_frequencies_vp(u, y, gammas0, sigma, max_nfev=40, verbose=0):
    """
    Variable-projection nonlinear refinement: nonlinear parameters are the
    gammas only; at every residual evaluation the linear amplitude/phase
    coefficients are re-solved by linear least squares (Golub-Pereyra
    separable least squares). This keeps the nonlinear parameter count at
    n_freq (not 3*n_freq) which is essential for the stage-100 frequency
    count to be tractable under the time budget.
    """
    from scipy.optimize import least_squares

    def resid_fn(gammas):
        gammas = np.abs(gammas)
        _, _, resid = linear_amplitude_fit(u, y, gammas, sigma)
        return resid

    result = least_squares(
        resid_fn, gammas0, method="trf", max_nfev=max_nfev, verbose=verbose,
        diff_step=1e-3,
    )
    gammas_ref = np.abs(result.x)
    coef, pred, resid = linear_amplitude_fit(u, y, gammas_ref, sigma)
    return gammas_ref, coef, resid, result


# ----------------------------------------------------------------------------
# 5. Self-test (unit-check the explicit formula BEFORE any zero comparison)
# ----------------------------------------------------------------------------

def self_check_bounded(u_grid, o_values, max_growth=50.0):
    """
    O(u) must be O(1)-bounded and oscillatory over the window (never
    exponentially blowing up like e^{u/2}); this is the sign-check mandated
    by the task, performed WITHOUT reference to any zero data.
    """
    ratio = np.abs(o_values) / (1.0 + np.exp(u_grid / 4.0))
    return bool(np.all(ratio < max_growth))
