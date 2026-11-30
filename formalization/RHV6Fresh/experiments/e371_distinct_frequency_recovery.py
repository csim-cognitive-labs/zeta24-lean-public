#!/usr/bin/env python3
"""E371: calibrated, distinct-frequency recovery.

This is an estimator, not a zero detector.  The arithmetic input is the exact
finite von-Mangoldt sieve.  A finite logarithmic interval gives a finite
resolution; nearby grid maxima are clustered before any refinement.
"""
import json, math
from pathlib import Path
import numpy as np
from scipy.signal import find_peaks
from scipy.optimize import least_squares
from e364_fixed_spectral_windows import ROOT, TS, load_windows

def arithmetic_signal():
    p, _ = load_windows(); maxp = int(p[-1]); lp = np.zeros(maxp + 1, dtype=np.int64)
    sieve = bytearray(b'\1') * (maxp + 1); sieve[:2] = b'\0\0'
    for q in range(2, int(maxp ** .5) + 1):
        if sieve[q]: sieve[q*q:maxp+1:q] = b'\0' * (((maxp-q*q)//q)+1)
    for q in range(2, maxp + 1):
        if sieve[q]:
            m = q
            while m <= maxp: lp[m] = q; m *= q
    psi = np.cumsum(np.log(np.maximum(lp, 1.0)))
    # A fixed subsample keeps the nonlinear audit reproducible and bounded.
    ix = np.unique(np.linspace(2, len(p)-1, 700, dtype=int)); x = p[ix]
    return np.log(x), (psi[x] - x) / np.sqrt(x)

def design(u, ts):
    return np.column_stack([f(t*u) for t in ts for f in (lambda z: np.cos(z), lambda z: np.sin(z))])

def recover(u, y, n):
    grid = np.linspace(8., 125., 1800)
    score = np.array([np.linalg.norm(design(u, [t]).T @ y) for t in grid])
    peaks, _ = find_peaks(score, distance=max(3, len(grid)//400), prominence=np.std(score)*.03)
    peaks = peaks[np.argsort(score[peaks])[::-1]]
    chosen = []
    for i in peaks:
        t = grid[i]
        if all(abs(t-z) > max(.20, 2*np.pi/(u[-1]-u[0])) for z in chosen): chosen.append(t)
        if len(chosen) == n: break
    chosen += [grid[i] for i in np.argsort(score)[::-1] if all(abs(grid[i]-z)>.20 for z in chosen)][:n-len(chosen)]
    chosen = np.array(sorted(chosen[:n])); A = design(u, chosen); coef = np.linalg.lstsq(A, y, rcond=None)[0]
    # Joint refinement of frequencies and coefficients.  The coefficients are
    # not interpreted as zeta residues; they are nuisance fit parameters.
    def residual(z): return design(u, z[:n]) @ z[n:] - y
    z0=np.concatenate([chosen,coef])
    lo=np.concatenate([np.maximum(1., chosen-2.), np.full(2*n,-np.inf)])
    hi=np.concatenate([np.minimum(150., chosen+2.), np.full(2*n,np.inf)])
    fit = least_squares(residual, z0, bounds=(lo,hi), max_nfev=18)
    ts = np.sort(fit.x[:n]); rr = residual(fit.x)
    return {'frequencies': ts.tolist(), 'residual_rms': float(np.sqrt(np.mean(rr*rr))),
            'grid_resolution': float(2*np.pi/(u[-1]-u[0])), 'log_span': float(u[-1]-u[0]),
            'peak_count': int(len(peaks)), 'method':'clustered local peaks + joint variable-projection least squares'}

def run():
    u, y = arithmetic_signal(); out={'experiment':'E371','input':'exact finite von-Mangoldt arithmetic remainder including prime powers','reference_heights':TS.tolist(),'results':{}}
    for n in (12,24,36): out['results'][str(n)] = recover(u,y,n)
    out['interpretation']='The finite log span limits resolution. Estimates are not zeros and beta is not identified by this ON-normalized fit.'
    (ROOT/'e371_results.json').write_text(json.dumps(out, indent=2)+'\n'); return out
if __name__ == '__main__': print(json.dumps({'status': 'written', 'experiment':'E371'} if run() else {}))
