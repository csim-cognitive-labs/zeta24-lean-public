#!/usr/bin/env python3
"""E371 - Anatomie de l'Archetype B : sejours internes N11/N55 de la grammaire mod 6.
Premiers seuls (numpy). Identite exacte verifiee : D = O - (N15 - N51) (GrammarDwellDecomposition.lean).
"""
import json, csv, sys, time
import numpy as np

SEED = 20261025
HORIZONS = [10**6, 10**7]
CHECK = [10**5, 10**6, 10**7]
HZERO = 1132490.66
REF = dict(N11=18415, N15=25572, N51=25571, N55=18497)
OUT = sys.argv[1] if len(sys.argv) > 1 else "."

def sieve(n):
    s = np.ones(n + 1, dtype=bool); s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = False
    return np.nonzero(s)[0].astype(np.int64)

def classes(st):
    """st: bool array (True = etat 1) de longueur m+1. Retourne code de transition 0=11,1=15,2=51,3=55."""
    a, b = st[:-1], st[1:]
    return np.where(a & b, 0, np.where(a & ~b, 1, np.where(~a & b, 2, 3)))

def counts(c):
    return [int((c == k).sum()) for k in range(4)]

def blocks(st):
    ch = np.nonzero(st[1:] != st[:-1])[0] + 1
    starts = np.concatenate(([0], ch)); ends = np.concatenate((ch, [len(st)]))
    return st[starts], ends - starts

def sign_changes(D):
    nz = D[D != 0]
    return int((np.sign(nz[1:]) != np.sign(nz[:-1])).sum())

def longest_excursion(D):
    z = np.concatenate(([-1], np.nonzero(D == 0)[0], [len(D)]))
    return int(np.diff(z).max() - 1)

def prefix_series(c, st):
    d11 = np.cumsum(c == 0) - np.cumsum(c == 3)
    o = np.cumsum(np.where(st[:-1], 1, -1))              # N1. - N5. sur indices de depart
    ori = np.cumsum(c == 1) - np.cumsum(c == 2)
    assert np.array_equal(d11, o - ori), "identite (A2) violee"
    assert np.all(np.abs(ori) <= 1)
    return d11, o, ori

def main():
    t0 = time.time()
    res = {"seed": SEED, "horizons": {}}
    rng = np.random.default_rng(SEED)
    dwell_rows = []
    for X in HORIZONS:
        P = sieve(X); P = P[P > 3]
        st = (P % 6 == 1)
        c = classes(st); g = np.diff(P)
        D, O, ORI = prefix_series(c, st)
        n = len(c)
        r = {"n_primes_gt3": int(len(P)), "n_transitions": int(n)}
        r["final"] = dict(zip(["N11", "N15", "N51", "N55"], counts(c)))
        r["final"].update(D=int(D[-1]), O=int(O[-1]), N15_minus_N51=int(ORI[-1]))
        r["checkpoints"] = {}
        for h in CHECK:
            if h <= X:
                m = int(np.searchsorted(P, h, side="right")) - 1   # transitions dont l'extremite droite <= h
                cc = c[:m]
                r["checkpoints"][str(h)] = dict(zip(["N11", "N15", "N51", "N55"], counts(cc)),
                                                D=int(D[m - 1]), O=int(O[m - 1]), n_transitions=m)
        r["max_abs_D"] = int(np.abs(D).max()); r["argmax_abs_D_transition"] = int(np.abs(D).argmax() + 1)
        r["sign_changes_D"] = sign_changes(D)
        r["longest_excursion_without_zero"] = longest_excursion(D)
        r["zero_returns_D"] = int((D == 0).sum())
        r["max_abs_O"] = int(np.abs(O).max())
        # blocs
        bs, bl = blocks(st)
        for state, name in [(True, "1"), (False, "5")]:
            L = bl[bs == state]; vals, cnt = np.unique(L, return_counts=True)
            for v, k in zip(vals, cnt): dwell_rows.append((X, name, int(v), int(k)))
            r[f"blocks_state{name}"] = dict(n=int(len(L)), mean=float(L.mean()), max=int(L.max()),
                                            internal_sum=int((L - 1).sum()))
        assert r[f"blocks_state1"]["internal_sum"] == r["final"]["N11"]   # (A3) numerique
        assert r[f"blocks_state5"]["internal_sum"] == r["final"]["N55"]
        # sommes ponderees par type
        lg = np.log(P[1:].astype(float)) - np.log(P[:-1].astype(float))
        names = ["11", "15", "51", "55"]
        r["sum_gap_by_type"] = {names[k]: int(g[c == k].sum()) for k in range(4)}
        r["sum_dlog_by_type"] = {names[k]: float(lg[c == k].sum()) for k in range(4)}
        # prefixe : D_g(prefix) = sum_g(11) - sum_g(55)
        Dg = np.cumsum(np.where(c == 0, g, 0)) - np.cumsum(np.where(c == 3, g, 0))
        r["max_abs_Dg_prefix"] = int(np.abs(Dg).max())
        r["Dg_final"] = int(Dg[-1])
        # temoin : permutation des g a transition fixee
        stats = {"max_abs_Dg_prefix": [], "dlog11": [], "dlog15": [], "dlog51": [], "dlog55": [], "dlog_D": []}
        idx = [np.nonzero(c == k)[0] for k in range(4)]
        for _ in range(100):
            g2 = g.copy()
            for k in range(4): g2[idx[k]] = rng.permutation(g[idx[k]])
            assert counts(c) == [r["final"][k] for k in ("N11","N15","N51","N55")] and all(int(g2[idx[k]].sum()) == int(g[idx[k]].sum()) for k in range(4))
            Q = P[0] + np.concatenate(([0], np.cumsum(g2)))
            l2 = np.log(Q[1:].astype(float)) - np.log(Q[:-1].astype(float))
            s = [float(l2[c == k].sum()) for k in range(4)]
            stats["dlog11"].append(s[0]); stats["dlog15"].append(s[1]); stats["dlog51"].append(s[2]); stats["dlog55"].append(s[3])
            stats["dlog_D"].append(s[0] - s[3])
            Dg2 = np.cumsum(np.where(c == 0, g2, 0)) - np.cumsum(np.where(c == 3, g2, 0))
            stats["max_abs_Dg_prefix"].append(int(np.abs(Dg2).max()))
        real = {"max_abs_Dg_prefix": r["max_abs_Dg_prefix"], "dlog11": r["sum_dlog_by_type"]["11"],
                "dlog15": r["sum_dlog_by_type"]["15"], "dlog51": r["sum_dlog_by_type"]["51"],
                "dlog55": r["sum_dlog_by_type"]["55"],
                "dlog_D": r["sum_dlog_by_type"]["11"] - r["sum_dlog_by_type"]["55"]}
        r["permutation_control"] = {
            "n_perm": 100,
            "preserved_exactly": "N11,N15,N51,N55,D, O, serie des classes, sommes de g par type (asserts)",
            "not_preserved": "positions des premiers, sommes de dlog par type, extremum prefixe de D_g",
            "stats": {k: dict(real=real[k], perm_mean=float(np.mean(v)), perm_std=float(np.std(v)),
                              perm_q05=float(np.quantile(v, .05)), perm_q50=float(np.quantile(v, .5)),
                              perm_q95=float(np.quantile(v, .95)),
                              frac_perm_le_real=float(np.mean(np.array(v) <= real[k])))
                      for k, v in stats.items()}}
        if X == HORIZONS[0] or True:
            with open(f"{OUT}/e371_prefix_D_X{X}.csv", "w", newline="") as f:
                w = csv.writer(f); w.writerow(["X", "transition", "N11_minus_N55", "O", "N15_minus_N51"])
                for i in range(1000, n + 1, 1000): w.writerow([X, i, int(D[i - 1]), int(O[i - 1]), int(ORI[i - 1])])
        res["horizons"][str(X)] = r
    # reference de la mission : extremite droite <= HZERO
    P = sieve(int(HZERO)); P = P[P > 3]
    P = P[P <= HZERO]
    c = classes(P % 6 == 1)
    got = dict(zip(["N11", "N15", "N51", "N55"], counts(c)))
    P23 = np.concatenate(([2, 3], P)); st23 = P23 % 6
    # variante : inclure 2,3 avec etat = p mod 6 (2 et 3 hors {1,5}) -> transitions 3->5 et 2->3 non classifiees
    res["reference"] = dict(expected=REF, obtained=got, n_transitions=int(len(c)),
                            diff={k: got[k] - REF[k] for k in REF}, last_prime=int(P[-1]),
                            n_transitions_expected=sum(REF.values()))
    # pas de 1000 transitions: fichier D unifie (X=10^7) + dwell
    import shutil
    shutil.copy(f"{OUT}/e371_prefix_D_X{HORIZONS[-1]}.csv", f"{OUT}/e371_prefix_D.csv")
    with open(f"{OUT}/e371_dwell_lengths.csv", "w", newline="") as f:
        w = csv.writer(f); w.writerow(["X", "state", "block_length", "count"]); w.writerows(dwell_rows)
    res["duration_s"] = round(time.time() - t0, 2)
    json.dump(res, open(f"{OUT}/e371_results.json", "w"), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != "horizons"}, indent=1))
    for X, r in res["horizons"].items():
        print(X, r["final"], "maxD", r["max_abs_D"], "sc", r["sign_changes_D"], "exc", r["longest_excursion_without_zero"])
    print("ALL ASSERTIONS PASSED")

main()
