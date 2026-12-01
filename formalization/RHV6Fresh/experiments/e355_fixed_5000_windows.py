#!/usr/bin/env python3
"""E355--E357 : fenêtres successives de exactement 5000 écarts premiers.

La classification est celle de RHV6Fresh/Grammar/Mod6Rigidity et de E350 :
état mod 6, classe d'écart 0/2/4, transition d'états, mot de classes et
retour du mot.  Les sorties numériques sont des mesures, jamais des règles
universelles.  Le module est importable par E356 et E357.
"""
from __future__ import annotations

import json
import math
import os
import random
from collections import Counter
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
N_GAPS = int(os.environ.get("E355_GAPS", "500000"))
WINDOW = 5000
N_WINDOWS = min(int(os.environ.get("E355_WINDOWS", "100")), N_GAPS // WINDOW)


def primes_for_gaps(n: int) -> list[int]:
    limit = max(100, int(n * (math.log(n + 10) + math.log(math.log(n + 10))) + 100))
    while True:
        sieve = bytearray(b"\x01") * (limit + 1)
        sieve[:2] = b"\x00\x00"
        for p in range(2, int(limit**0.5) + 1):
            if sieve[p]:
                sieve[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
        ps = [i for i, ok in enumerate(sieve) if ok]
        if len(ps) >= n + 2:
            return ps[: n + 2]
        limit *= 2


def classify(primes: list[int]) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    p = np.asarray(primes, dtype=np.int64)
    gaps = np.diff(p)
    states = (p % 6 == 1).astype(np.int8)
    classes = gaps % 6
    transitions = states[:-1] * 2 + states[1:]
    return p, gaps, states, transitions


def words(seq: np.ndarray, length: int) -> Counter[str]:
    return Counter(",".join(map(str, seq[i : i + length])) for i in range(len(seq) - length + 1))


def top_words(seq: np.ndarray, lengths=range(2, 13), k=32) -> dict[str, list[list[object]]]:
    return {str(l): [[w, int(c)] for w, c in words(seq, l).most_common(k)] for l in lengths}


def meta_words(seq: np.ndarray, k=32) -> Counter[str]:
    out: Counter[str] = Counter()
    for l in range(2, 7):
        for i in range(0, len(seq) - 2 * l + 1):
            a = tuple(int(x) for x in seq[i : i + l])
            b = tuple(int(x) for x in seq[i + l : i + 2 * l])
            if a == b:
                out[f"{','.join(map(str,a))}|{','.join(map(str,b))}"] += 1
    return out


def run_lengths(seq: np.ndarray) -> dict[str, int]:
    out: Counter[str] = Counter()
    if not len(seq):
        return {}
    start = 0
    for i in range(1, len(seq) + 1):
        if i == len(seq) or seq[i] != seq[start]:
            out[str(int(seq[start]))] = max(out[str(int(seq[start]))], i - start)
            start = i
    return dict(out)


def window_stats(classes: np.ndarray, states: np.ndarray, trans: np.ndarray, i: int) -> dict:
    a, b = i * WINDOW, (i + 1) * WINDOW
    c = classes[a:b]
    t = trans[a:b]
    fam = {str(x): int(np.sum(c == x)) for x in (0, 2, 4)}
    tr = {str(x): int(np.sum(t == x)) for x in range(4)}
    top = top_words(c)
    meta = meta_words(c)
    return {
        "window": i + 1, "gap_start": a, "gap_end": b, "families": fam,
        "transitions": tr, "top_patterns": top,
        "top_meta_patterns": [[x, int(n)] for x, n in meta.most_common(32)],
        "run_maxima": run_lengths(c),
        "return_state": bool(states[a] == states[b]),
        "nonzero_transition_difference": int(abs(tr["1"] - tr["2"])),
        "gap_sum_mod6": int(np.sum(c) % 6),
    }


def jaccard(a: set[str], b: set[str]) -> float:
    return 1.0 if not (a | b) else len(a & b) / len(a | b)


def pattern_set(row: dict) -> set[str]:
    return {w for vals in row["top_patterns"].values() for w, _ in vals}


def compare(rows: list[dict]) -> dict:
    sim = []
    f1 = pattern_set(rows[0])
    for i, row in enumerate(rows):
        prev = pattern_set(rows[i - 1]) if i else f1
        cur = pattern_set(row)
        sim.append({"window": i + 1, "to_previous": jaccard(cur, prev), "to_F1": jaccard(cur, f1)})
    fam_matrix = [{"window": r["window"], **r["families"]} for r in rows]
    trans_matrix = [{"window": r["window"], **r["transitions"]} for r in rows]
    meta_matrix = [{"window": r["window"], **{w: n for w, n in r["top_meta_patterns"]}} for r in rows]
    return {"window_family": fam_matrix, "window_transition": trans_matrix,
            "window_metapattern": meta_matrix, "similarity": sim}


def boundary_stats(classes: np.ndarray, rows: list[dict]) -> list[dict]:
    out = []
    for j in range(len(rows) - 1):
        b = (j + 1) * WINDOW
        crossing = {}
        for l in range(2, 13):
            if b - l + 1 < 0 or b + l - 1 > len(classes):
                continue
            crossing[str(l)] = ",".join(map(str, classes[b - l + 1 : b + l - 1]))
        left = classes[j * WINDOW : (j + 1) * WINDOW]
        right = classes[(j + 1) * WINDOW : (j + 2) * WINDOW]
        # A composition witness: order-preserving boundary versus block-shuffled controls.
        rng = random.Random(357 + j)
        controls = []
        for _ in range(8):
            x, y = left.copy(), right.copy()
            rng.shuffle(x); rng.shuffle(y)
            z = np.concatenate([x, y])
            controls.append({"transition": int(z[WINDOW - 1] != z[WINDOW]),
                             "sum_mod6": int(np.sum(z) % 6)})
        out.append({"boundary": j + 1, "crossing_patterns": crossing,
                    "observed_boundary_classes": [int(left[-1]), int(right[0])],
                    "shuffled_controls": controls})
    return out


def render(report: dict) -> str:
    rows = report["windows"]
    lines = ["# E355 — fenêtres successives de 5 000 écarts", "",
             f"Fenêtres calculées : {len(rows)}; longueur exacte : {WINDOW} écarts.",
             "Classification réutilisée : états mod 6, classes 0/2/4, transitions et mots de classes.", "",
             "## Fréquences par fenêtre", "",
             "| fenêtre | classe 0 | classe 2 | classe 4 | τ00 | τ01 | τ10 | τ11 | retour |", "|---:|---:|---:|---:|---:|---:|---:|---:|:---:|"]
    for r in rows:
        f, t = r["families"], r["transitions"]
        lines.append(f"| {r['window']} | {f['0']} | {f['2']} | {f['4']} | {t['0']} | {t['1']} | {t['2']} | {t['3']} | {r['return_state']} |")
    lines += ["", "## Statut", "",
              "Les matrices et similarités sont des mesures finies. Les seules règles exactes utilisées sont celles de la grammaire modulo six; aucune fréquence, absence ou stabilité mesurée n'est promue en interdiction universelle.",
              "", "Les détails des patterns de longueur 2 à 12, méta-patterns, répétitions et frontières sont dans `e355_results.json`.", ""]
    return "\n".join(lines)


def run() -> dict:
    primes = primes_for_gaps(N_GAPS + 2)
    p, gaps, states, trans = classify(primes[2:])
    classes = gaps % 6
    rows = [window_stats(classes, states, trans, i) for i in range(N_WINDOWS)]
    report = {"experiment": "E355", "window_length_gaps": WINDOW, "requested_windows": N_WINDOWS,
              "actual_gaps": int(N_WINDOWS * WINDOW), "prime_start": int(p[0]), "prime_end": int(p[N_WINDOWS * WINDOW]),
              "grammar_definition": "RHV6Fresh Mod6Rigidity / E350: state, gap class, transition, class words, repeated words",
              "windows": rows, "comparisons": compare(rows), "boundaries": boundary_stats(classes[:N_WINDOWS * WINDOW + 1], rows),
              "status": "mesure finie; aucune interdiction universelle ni borne du reste"}
    (ROOT / "e355_results.json").write_text(json.dumps(report, indent=2) + "\n")
    (ROOT / "e355_window_comparison.md").write_text(render(report))
    try:
        import matplotlib.pyplot as plt
        x = np.arange(1, len(rows) + 1)
        fig, ax = plt.subplots(2, 1, figsize=(11, 7), sharex=True)
        for k, label in (("0", "classe 0"), ("2", "classe 2"), ("4", "classe 4")):
            ax[0].plot(x, [r["families"][k] / WINDOW for r in rows], label=label)
        for k, label in (("0", "τ55"), ("1", "τ51"), ("2", "τ15"), ("3", "τ11")):
            ax[1].plot(x, [r["transitions"][k] / WINDOW for r in rows], label=label)
        ax[0].set_ylabel("fréquence"); ax[1].set_ylabel("fréquence"); ax[1].set_xlabel("fenêtre de 5000 écarts")
        ax[0].legend(ncol=3); ax[1].legend(ncol=4); fig.suptitle("E355 — grammaire par fenêtre")
        fig.tight_layout(); fig.savefig(ROOT / "e355_window_frequencies.png", dpi=150); plt.close(fig)
        sim = report["comparisons"]["similarity"]
        fig, ax = plt.subplots(figsize=(11, 4)); ax.plot(x, [z["to_previous"] for z in sim], label="vers précédente")
        ax.plot(x, [z["to_F1"] for z in sim], label="vers F1"); ax.set(xlabel="fenêtre", ylabel="similarité Jaccard")
        ax.legend(); fig.tight_layout(); fig.savefig(ROOT / "e355_window_similarity.png", dpi=150); plt.close(fig)
    except ImportError:
        report["plots"] = "matplotlib indisponible"
    return report


if __name__ == "__main__":
    r = run()
    print(json.dumps({k: r[k] for k in ("actual_gaps", "prime_start", "prime_end", "status")}, indent=2))
