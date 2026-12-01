"""E327 - socle commun : crible segmenté numpy, définitions (premiers seuls)."""
import numpy as np, os, time, json, sys

SCR = os.environ.get("E327_CACHE", "/tmp/claude-1002/-opt-NeuroSymbolicModel/b5f699dd-fbad-4d2f-9f51-b317b988efe4/scratchpad")
HERE = os.path.dirname(os.path.abspath(__file__))


def sieve_primes(N, seg=1 << 24):
    """Crible d'Ératosthène segmenté, impairs seulement. Retourne les premiers <= N (int64)."""
    r = int(N ** 0.5) + 1
    small = np.ones(r + 1, bool); small[:2] = False
    for i in range(2, int(r ** 0.5) + 1):
        if small[i]:
            small[i * i::i] = False
    base = np.flatnonzero(small)[1:]  # impairs
    out = [np.array([2], dtype=np.int64)]
    # index k <-> nombre 2k+1 ; k >= 1
    K = (N - 1) // 2  # k max
    lo = 1
    while lo <= K:
        hi = min(lo + seg, K + 1)  # [lo,hi)
        s = np.ones(hi - lo, bool)
        for q in base:
            q = int(q)
            if q * q > 2 * (hi - 1) + 1:
                break
            # premier k >= lo avec 2k+1 multiple de q et >= q^2
            start = max(q * q, ((2 * lo + 1 + q - 1) // q) * q)
            if start % 2 == 0:
                start += q
            k0 = (start - 1) // 2
            if k0 < hi:
                s[k0 - lo::q] = False
        idx = np.flatnonzero(s) + lo
        out.append((2 * idx + 1).astype(np.int64))
        lo = hi
    return np.concatenate(out)


def get_primes(N):
    f = os.path.join(SCR, f"e327_primes_{N}.npy")
    if os.path.exists(f):
        return np.load(f)
    t = time.time(); p = sieve_primes(N)
    os.makedirs(SCR, exist_ok=True); np.save(f, p)
    print(f"[crible] N={N:.0e} #p={len(p)} {time.time()-t:.1f}s", flush=True)
    return p


class Seq:
    """Suite de premiers (ou suite synthétique) : p, g, logp, r, cls, préfixes."""
    def __init__(self, p):
        p = np.asarray(p, dtype=np.int64)
        self.p = p
        self.g = np.diff(p)                 # g_n = p_{n+1}-p_n, n=0..M-2
        self.logp = np.log(p.astype(np.float64))
        self.Delta = np.log(p[1:] / p[:-1].astype(np.float64))
        self.r = self.g - self.logp[:-1]    # r_n = g_n - log p_n
        self.cls = (self.g % 6).astype(np.int8)  # 0,2,4 pour n>=1 ; g_0=1 -> 1
        self.n = len(self.r)

    def prefix_r(self):
        pr = np.zeros(self.n + 1); np.cumsum(self.r, out=pr[1:]); return pr

    def decade_slices(self, kmin=3):
        """index [a,b) de n tels que p_n dans [10^k,10^{k+1})."""
        out = {}
        k = kmin
        while 10 ** k < self.p[self.n - 1]:
            a = int(np.searchsorted(self.p[:self.n], 10 ** k, 'left'))
            b = int(np.searchsorted(self.p[:self.n], 10 ** (k + 1), 'left'))
            if b > a:
                out[k] = (a, b)
            k += 1
        return out


def cls_index(cls):
    """0,2,4 -> 0,1,2 ; autre (g_0=1) -> 3"""
    m = np.full(7, 3, np.int8); m[0] = 0; m[2] = 1; m[4] = 2
    return m[cls]


def rnd(x, nd=4):
    """arrondi de précision explicite pour toute comparaison/affichage."""
    if isinstance(x, (list, tuple)):
        return [rnd(v, nd) for v in x]
    if isinstance(x, np.ndarray):
        return rnd(x.tolist(), nd)
    if isinstance(x, (np.floating, float)):
        if not np.isfinite(x):
            return None
        return float(np.round(x, nd))
    if isinstance(x, (np.integer,)):
        return int(x)
    if isinstance(x, dict):
        return {k: rnd(v, nd) for k, v in x.items()}
    return x
