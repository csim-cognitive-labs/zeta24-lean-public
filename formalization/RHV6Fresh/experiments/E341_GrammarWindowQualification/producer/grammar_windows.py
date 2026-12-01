#!/usr/bin/env python3
"""E341 PRODUCTEUR (partie II) — événements premiers exacts et fenêtres grammaticales.

Entrées : AUCUNE donnée sur les zéros. Seuls les entiers (crible), les puissances premières,
leurs poids (1/k pour le comptage J0, log p pour psi) et la grammaire mod 6.

Définitions canoniques reprises (rh_gap_criterion, ZeroPrimeCompleteGrammarBridge.lean ;
RHV6Fresh Grammar/Mod6Rigidity.lean) :
  état s_n = p_n mod 6 (n >= 2, p_n > 3), transformation tau = transformOf(s_n, s_{n+1}),
  classe c_n = g_n mod 6, magnitude a_n = g_n div 6, pattern de largeur 1 = (g_n, tau_n),
  famille de pattern = signature des classes, méta-pattern = vue ordonnée
  (transitions, patterns, familles, entrée, sortie) d'un bloc (n, k).
Dans ces sources, `completeGrammarBlockOf count pos gap n k` est défini pour TOUT (n, k) :
« complet » y signifie « tous les champs présents », pas « fermé ». Aucune fenêtre finie
fermée n'est canonique. Définition PROPOSÉE ici (non théorème du dépôt) :
  fenêtre fermée (n, k), n >= 2 : (F1) entrée = sortie (retour d'état), (F2) les quatre
  transformations tau11, tau15, tau51, tau55 présentes ; fenêtre fermée minimale (FFM) :
  aucun préfixe propre n'est fermé. Pavage canonique : FFM successives depuis n = 2 (p = 5).
"""
import csv
import hashlib
import json
import sys
from pathlib import Path

OUT = Path(__file__).resolve().parent.parent / "producer_out"
XMAX = 1_100_000


def sieve(n):
    b = bytearray([1]) * (n + 1)
    b[0] = b[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if b[i]:
            b[i * i::i] = bytearray(len(b[i * i::i]))
    return [i for i in range(n + 1) if b[i]]


def tau(s, t):
    return {(1, 1): "t11", (1, 5): "t15", (5, 1): "t51", (5, 5): "t55"}[(s, t)]


def main():
    OUT.mkdir(exist_ok=True)
    primes = sieve(XMAX)
    pset = set(primes)
    # puissances premières p^k, k >= 2 (événements internes aux écarts)
    powers = []
    for p in primes:
        q, k = p * p, 2
        while q <= XMAX:
            powers.append((q, p, k))
            q *= p
            k += 1
    powers.sort()
    pw_iter = 0
    gaps = []
    for n in range(len(primes) - 1):
        a, b = primes[n], primes[n + 1]
        internal = []
        while pw_iter < len(powers) and powers[pw_iter][0] < b:
            if powers[pw_iter][0] > a:
                internal.append(powers[pw_iter])
            pw_iter += 1
        g = b - a
        row = dict(n=n, p=a, q=b, g=g, internal_powers=";".join(f"{x}={p}^{k}" for x, p, k in internal),
                   n_internal=len(internal), dJ0=1 + sum(1 / k for _, _, k in internal))
        if n >= 2:
            row.update(s_in=a % 6, s_out=b % 6, tau=tau(a % 6, b % 6), cls=g % 6, mag=g // 6)
        else:
            row.update(s_in="", s_out="", tau="initial", cls="", mag="")
        gaps.append(row)
    # contrôle : grammaire (classes ↔ transitions), compilé côté Lean (class_projection_complete)
    viol = 0
    for r in gaps[2:]:
        exp = {"t11": 0, "t55": 0, "t51": 2, "t15": 4}[r["tau"]]
        viol += r["cls"] != exp
    # pavage canonique en fenêtres fermées minimales
    windows = []
    start = 2
    while start < len(gaps) - 1:
        seen = set()
        k = 0
        closed = None
        while start + k < len(gaps):
            seen.add(gaps[start + k]["tau"])
            k += 1
            if gaps[start]["s_in"] == gaps[start + k - 1]["s_out"] and len(seen) == 4:
                closed = k
                break
        if closed is None:
            break
        blk = gaps[start:start + closed]
        cnt = {t: sum(r["tau"] == t for r in blk) for t in ("t11", "t15", "t51", "t55")}
        windows.append(dict(index=len(windows) + 1, n_start=start, k=closed, p_start=blk[0]["p"],
                            p_end=blk[-1]["q"], entry=blk[0]["s_in"], exit=blk[-1]["s_out"], **cnt,
                            balanced=cnt["t15"] == cnt["t51"],
                            advance_mod6=(blk[-1]["q"] - blk[0]["p"]) % 6,
                            n_powers=sum(r["n_internal"] for r in blk),
                            classes="".join(str(r["cls"]) for r in blk)))
        start += closed
    with (OUT / "gaps.csv").open("w", newline="") as h:
        w = csv.DictWriter(h, fieldnames=list(gaps[2].keys()))
        w.writeheader()
        for r in gaps:
            if r["q"] <= 20_000:
                w.writerow(r)
    with (OUT / "minimal_closed_windows.csv").open("w", newline="") as h:
        w = csv.DictWriter(h, fieldnames=list(windows[0].keys()))
        w.writeheader()
        w.writerows(windows)
    # contrôles de fermeture
    checks = dict(
        grammar_class_transition_violations=viol,
        all_windows_balanced=all(x["balanced"] for x in windows),
        all_windows_advance_0_mod6=all(x["advance_mod6"] == 0 for x in windows),
        tiling_contiguous=all(windows[i]["p_end"] == windows[i + 1]["p_start"] for i in range(len(windows) - 1)),
        n_windows_to_XMAX=len(windows),
        first_windows=[(x["p_start"], x["p_end"], x["k"]) for x in windows[:12]],
        k_distribution=sorted({x["k"] for x in windows})[:40],
        k_max=max(x["k"] for x in windows),
    )
    # fenêtres candidates (Livrable A)
    def window_props(n0, n1):
        blk = gaps[n0:n1]
        gram = [r for r in blk if r["n"] >= 2]
        taus = {r["tau"] for r in gram}
        entry = gram[0]["s_in"] if gram else None
        exit_ = gram[-1]["s_out"] if gram else None
        ends = {x["p_end"] for x in windows}
        starts = {x["p_start"] for x in windows}
        return dict(p_first=blk[0]["p"], p_last=blk[-1]["q"], n_gaps=len(blk),
                    n_initial_gaps=sum(r["n"] < 2 for r in blk), n_grammar_gaps=len(gram),
                    entry=entry, exit=exit_, closed=(entry == exit_ and len(taus) == 4),
                    all_four_tau=len(taus) == 4,
                    t15_minus_t51=sum(r["tau"] == "t15" for r in gram) - sum(r["tau"] == "t51" for r in gram),
                    boundaries_on_tiling=(gram[0]["p"] in starts or gram[0]["p"] == 5) and gram[-1]["q"] in ends if gram else False,
                    n_tiling_windows=sum(1 for x in windows if x["p_start"] >= (gram[0]["p"] if gram else 0) and x["p_end"] <= blk[-1]["q"]),
                    n_powers=sum(r["n_internal"] for r in blk),
                    powers=";".join(r["internal_powers"] for r in blk if r["internal_powers"]))
    idx = {r["p"]: r["n"] for r in gaps}
    cands = {}
    cands["E340_12 [2,41]"] = window_props(0, idx[41])
    cands["E340_24 [2,97]"] = window_props(0, idx[97])
    cands["E340_36 [2,157]"] = window_props(0, idx[157])
    for m in (1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48):
        if m <= len(windows):
            e = windows[m - 1]["p_end"]
            cands[f"FFM_1..{m} [5,{e}]"] = window_props(2, idx[e])
            cands[f"init+FFM_1..{m} [2,{e}]"] = window_props(0, idx[e])
    with (OUT / "candidate_windows.csv").open("w", newline="") as h:
        keys = ["name"] + list(next(iter(cands.values())).keys())
        w = csv.DictWriter(h, fieldnames=keys)
        w.writeheader()
        for k, v in cands.items():
            w.writerow(dict(name=k, **v))
    (OUT / "grammar_checks.json").write_text(json.dumps(checks, indent=1))
    src = Path(__file__).read_bytes()
    (OUT / "grammar_manifest.json").write_text(json.dumps(dict(
        script_sha256=hashlib.sha256(src).hexdigest(), python=sys.version.split()[0], XMAX=XMAX,
        inputs="crible des entiers seulement"), indent=1))
    print(json.dumps(checks, indent=1))
    for k, v in cands.items():
        print(k, {kk: v[kk] for kk in ("n_gaps", "entry", "exit", "closed", "t15_minus_t51", "boundaries_on_tiling", "n_powers")})


if __name__ == "__main__":
    main()
