"""E327 - suites synthétiques de comparaison (PAS des suites de premiers alternatives)."""
import numpy as np
from e327_common import Seq

def positions_from_gaps(g):
    p = np.empty(len(g) + 1, np.int64); p[0] = 2; np.cumsum(g, out=p[1:]); p[1:] += 2
    return p

def ctrl_a(S, rng, kmax=9):
    """(a) permutation des résidus r_n au sein de chaque classe ET de chaque décade ; positions NON recalculées."""
    r2 = S.r.copy()
    for k, (a, b) in S.decade_slices(3).items():
        cl = S.cls[a:b]
        for c in np.unique(cl):
            idx = np.flatnonzero(cl == c) + a
            r2[idx] = S.r[idx[rng.permutation(len(idx))]]
    T = Seq.__new__(Seq); T.__dict__.update(S.__dict__); T.r = r2
    return T

def _perm_within_class(g, rng, chunk=None):
    g2 = g.copy(); cl = g % 6
    n = len(g)
    starts = [0] if chunk is None else list(range(0, n, chunk))
    for s in starts:
        e = n if chunk is None else min(n, s + chunk)
        for c in np.unique(cl[s:e]):
            idx = np.flatnonzero(cl[s:e] == c) + s
            g2[idx] = g[idx[rng.permutation(len(idx))]]
    return g2

def ctrl_b(S, rng, chunk=None):
    """(b) permutation des gaps par classe (g_0=1 fixé), positions p'_n = 2 + gaps cumulés, r' recalculé.
    chunk=None : globale ; chunk=int : au sein de tranches d'indices (préserve l'échelle)."""
    g = S.g.copy(); g[1:] = _perm_within_class(g[1:], rng, chunk)
    return Seq(positions_from_gaps(g))

def ctrl_c(S, rng, block, chunk_gaps=2_000_000):
    """(c) permutation de blocs consécutifs de `block` gaps, au sein de tranches de ~chunk_gaps gaps ; positions recalculées."""
    g = S.g.copy(); body = g[1:]
    rows_per_chunk = max(2, chunk_gaps // block)
    nb = len(body) // block
    M = body[:nb * block].reshape(nb, block)
    out = M.copy()
    for s in range(0, nb, rows_per_chunk):
        e = min(nb, s + rows_per_chunk)
        out[s:e] = M[s:e][rng.permutation(e - s)]
    body[:nb * block] = out.reshape(-1)
    g[1:] = body
    return Seq(positions_from_gaps(g))

def ctrl_cramer(N, rng, mod6=False, chunk=1 << 24, odd_factor=2.0):
    """(d) modèle de Cramér. Non contraint : n impair >2, prob odd_factor/log n (odd_factor=1 = énoncé littéral de la mission, densité moitié ; odd_factor=2 = densité correcte). Contraint mod 6 : n ≡ ±1 (6), n>=5, prob 3/log n, 2 et 3 inclus."""
    out = [np.array([2, 3] if mod6 else [2], np.int64)]
    lo = 5 if mod6 else 3
    if mod6:
        # candidats 6k±1
        K = N // 6 + 1
        for s in range(1, K + 1, chunk):
            k = np.arange(s, min(K + 1, s + chunk), dtype=np.int64)
            c = np.stack([6 * k - 1, 6 * k + 1], 1).reshape(-1); c = c[c <= N]
            keep = rng.random(len(c)) < 3.0 / np.log(c)
            out.append(c[keep])
    else:
        for s in range(3, N + 1, 2 * chunk):
            c = np.arange(s, min(N + 1, s + 2 * chunk), 2, dtype=np.int64)
            keep = rng.random(len(c)) < odd_factor / np.log(c)
            out.append(c[keep])
    return Seq(np.concatenate(out))
