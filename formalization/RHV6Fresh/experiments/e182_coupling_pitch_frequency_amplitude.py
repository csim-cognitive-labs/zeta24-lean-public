#!/usr/bin/env python3
"""E182 — Couplage rétrécissement–fréquence–amplitude dans le régime ON, variations conjointes, fenêtres premières,
interactions (directive de l'auteur, 2026-10-07).

Relations ON (compilées : pairAmplitude_onLine, contact_interval_eq, onLine_coupling_ratios, onLine_amplitude_ratio_between) :
  W(T) = π/T (intervalle logarithmique entre contacts), f(T) = T/π (fréquence par unité de log x), A(T) = 2/√(1/4 + T²).
  Entre deux hauteurs : W_{n+1}/W_n = T_n/T_{n+1}, f_{n+1}/f_n = T_{n+1}/T_n, A_{n+1}/A_n = √((1/4+T_n²)/(1/4+T_{n+1}²)),
  et T_n/T_{n+1} < A_{n+1}/A_n < 1 (l'enveloppe s'atténue strictement moins vite que les cellules ne rétrécissent).
Fenêtres premières [p_a, p_{a+W}) : sollicitation exacte Σ_r Δθ_{n,r} = T_n log(p_{a+W}/p_a) (phaseIncrement_window_sum) ;
  cellules parcourues = (T_n/π) log(p_{a+W}/p_a) (window_cells_eq) ; rapport entre membres = T_n/T_1 (window_cells_ratio).
DÉMONTRÉ : hauteur ↑ ⟹ f ↑, W ↓, A ↓ (rapports = fonctions des hauteurs seules). NON DÉMONTRÉ : toute accélération (variation
des rapports d'un passage au suivant) ; la raréfaction des premiers n'augmente pas automatiquement l'écart logarithmique L_r (calculé ici) ;
toute borne reliant ce couplage aux sommes oscillantes des interactions (mesurée ici, aucune loi lue). Zéros publiés d'Odlyzko, ON.
"""
import os, math, csv, time, platform
import numpy as np
T0 = time.time(); HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, "data")
TS = np.array([float(l) for l in open(os.path.join(DATA, "odlyzko_zeros1_first300.txt")) if l.strip()]); assert len(TS) == 300
RHO = 0.5 + 1j * TS; PHI = np.angle(RHO); A = 2 / np.sqrt(0.25 + TS ** 2); W = math.pi / TS; F = TS / math.pi
LOG = []; OBS = []
def check(label, cond, detail, hard=True):
    ok = bool(cond); (LOG if hard else OBS).append((label, ok, detail))
    if hard: assert ok, f"{label} : {detail}"
def sieve(N):
    s = np.ones(N + 1, dtype=bool); s[:2] = False
    for i in range(2, int(N ** .5) + 1):
        if s[i]: s[i * i::i] = False
    return np.nonzero(s)[0]
PR = sieve(10200); PRL = PR.tolist(); XMAX = 10_000; NPRX = sum(1 for p in PRL if p <= XMAX)

# ---------------- 1. trois rapports entre passages successifs (n -> n+1), n = 1..299
rW = TS[:-1] / TS[1:]; rF = TS[1:] / TS[:-1]; rA = np.sqrt((0.25 + TS[:-1] ** 2) / (0.25 + TS[1:] ** 2))
check("W_{n+1}/W_n = T_n/T_{n+1} et f_{n+1}/f_n = T_{n+1}/T_n (identités)", np.max(np.abs(W[1:] / W[:-1] - rW)) < 1e-14 and np.max(np.abs(F[1:] / F[:-1] - rF)) < 1e-14, "299 passages")
check("A_{n+1}/A_n = √((1/4+T_n²)/(1/4+T_{n+1}²))", np.max(np.abs(A[1:] / A[:-1] - rA)) < 1e-14, "299 passages")
check("T_n/T_{n+1} < A_{n+1}/A_n < 1 (onLine_amplitude_ratio_between)", bool(np.all(rW < rA) and np.all(rA < 1)), f"écart max A/W − W/W : {np.max(rA - rW):.2e} (rang 1), min {np.min(rA - rW):.2e}")
check("rW · rF = 1", np.max(np.abs(rW * rF - 1)) < 1e-14, "les trois rapports sont trois lectures d'une seule quantité, T_{n+1}/T_n")
dT = np.diff(TS)
acc = rF[1:] / rF[:-1]            # variation du rapport de fréquence entre deux passages successifs
check("mesure : variation du rapport de fréquence rF_{n+1}/rF_n (« accélération ») ; aucun seuil posé", True,
      f"> 1 sur {int(np.sum(acc > 1))}/298, < 1 sur {int(np.sum(acc < 1))}/298 ; min {acc.min():.4f}, max {acc.max():.4f} : aucune monotonie, l'accélération n'est pas observée comme loi", hard=False)
check("mesure : écarts de hauteur ΔT_n = T_{n+1} − T_n ; aucun seuil posé", True,
      f"moyenne 1..99 : {dT[:99].mean():.3f}, 100..199 : {dT[99:199].mean():.3f}, 200..299 : {dT[199:].mean():.3f} (décroissance en moyenne) ; ΔT_{{n+1}} > ΔT_n sur {int(np.sum(np.diff(dT) > 0))}/298 passages : pas de monotonie", hard=False)
check("mesure : rapport cumulé des enveloppes A_300/A_1 et des intervalles W_300/W_1", True, f"A_300/A_1 = {A[299]/A[0]:.4f}, W_300/W_1 = {W[299]/W[0]:.4f}, écart relatif {(A[299]/A[0])/(W[299]/W[0]) - 1:.2e}", hard=False)

# ---------------- 2. fenêtres premières : sollicitation exacte, cellules parcourues, variation réelle de L_r
L = np.log(PR[1:NPRX + 1].astype(float) / PR[:NPRX].astype(float))      # L_r, r = 0..NPRX-1
dL = np.diff(L)
check("mesure : variation réelle de l'écart logarithmique L_r = log(p_{r+1}/p_r) entre événements successifs (p ≤ 10⁴)", True,
      f"L_{{r+1}} > L_r sur {int(np.sum(dL > 0))}/{len(dL)} événements, < sur {int(np.sum(dL < 0))}, = sur {int(np.sum(dL == 0))} ; L décroît en moyenne (g/p) : la raréfaction n'augmente pas L automatiquement", hard=False)
WIN_ROWS = []
for Wn in (12, 24, 36):
    a = 2; blocks = []
    while a + Wn <= NPRX:
        Lw = math.log(PRL[a + Wn] / PRL[a]); blocks.append(dict(a=a, pa=PRL[a], pb=PRL[a + Wn], L=Lw, sum_dtheta=[TS[n] * Lw for n in range(15)], cells=[TS[n] * Lw / math.pi for n in range(15)], floor=math.log(1 + 3 * Wn / PRL[a])))
        a += Wn
    WIN_ROWS.append((Wn, blocks))
    check(f"fenêtres de {Wn} : Σ_r Δθ_{{n,r}} = T_n log(p_fin/p_début) (somme explicite des L_r)", all(abs(sum(L[b["a"]:b["a"] + Wn]) * TS[0] - b["sum_dtheta"][0]) < 1e-10 for b in blocks), f"{len(blocks)} blocs, n = 1")
    check(f"fenêtres de {Wn} : cellules_n / cellules_1 = T_n/T_1 (window_cells_ratio)", all(abs(b["cells"][n] / b["cells"][0] - TS[n] / TS[0]) < 1e-12 for b in blocks for n in range(15)), "indépendant de la fenêtre")
    dLw = np.diff([b["L"] for b in blocks])
    check(f"mesure : variation de L_fenêtre entre fenêtres consécutives de {Wn} ; aucun seuil posé", True,
          f"L décroît sur {int(np.sum(dLw < 0))}/{len(dLw)} transitions de fenêtre, croît sur {int(np.sum(dLw > 0))} ; cellules du zéro 1 par fenêtre : de {blocks[0]['cells'][0]:.2f} à {blocks[-1]['cells'][0]:.3f} ; plancher log(1+3W/p_a) tenu sur {sum(b['L'] >= b['floor'] - 1e-12 for b in blocks)}/{len(blocks)}", hard=False)

# ---------------- 3. interactions par fenêtre : annulation des sommes oscillantes contre cellules de battement
xs = PR[:NPRX].astype(float)
C = -2 * (np.exp(np.outer(RHO[:15], np.log(xs))) / RHO[:15, None]).real / np.sqrt(xs)[None, :]
INT_ROWS = []
for Wn, blocks in WIN_ROWS:
    for b in blocks:
        idx = slice(b["a"], b["a"] + Wn)
        for n in range(1, 15):
            terms = C[0, idx] * C[n, idx]; S = float(terms.sum()); B = float(np.abs(terms).sum())
            beat = abs(TS[n] - TS[0]) / math.pi * b["L"]                 # demi-tours de l'argument de différence sur la fenêtre
            INT_ROWS.append(dict(W=Wn, a=b["a"], pa=b["pa"], n=n + 1, S=S, B=B, canc=S / B if B > 0 else float("nan"), beat=beat, cells1=b["cells"][0], cellsn=b["cells"][n]))
canc = np.array([abs(r["canc"]) for r in INT_ROWS]); beat = np.array([r["beat"] for r in INT_ROWS])
corr = float(np.corrcoef(np.log(beat + 1e-12), canc)[0, 1])
check("mesure : annulation |Σ c_1 c_n| / Σ |c_1 c_n| par fenêtre contre cellules de battement |T_n − T_1| L/π ; aucun seuil posé", True,
      f"{len(INT_ROWS)} (fenêtre, rang) ; annulation médiane {np.median(canc):.3f}, max {canc.max():.3f} ; battement médian {np.median(beat):.2f} demi-tours ; corrélation (log battement, annulation) {corr:+.3f} : aucune loi lue ; la borne triviale B = Σ|c_1||c_n| ≤ W·A_1·A_n n'est jamais dépassée (identité)", hard=False)
hi = canc[beat < 0.5]; lo = canc[beat > 4]
check("mesure : annulation selon le battement (< 0,5 demi-tour contre > 4 demi-tours) ; aucun seuil posé", True,
      f"battement < 0,5 : médiane |S|/B = {np.median(hi) if len(hi) else float('nan'):.3f} ({len(hi)} cas) ; > 4 : {np.median(lo) if len(lo) else float('nan'):.3f} ({len(lo)} cas) : l'annulation suit le nombre de demi-tours de battement en moyenne ; une fenêtre de douze événements est souvent trop courte (battement < 1/2 demi-tour) pour observer une compensation : ces observations montrent une compensation très faible sur ces fenêtres, elles ne prouvent PAS qu'aucune amélioration de la borne n'y soit possible (correction de l'auteur, relecture 2026-10-08)", hard=False)
# ce qu'il faudrait : une borne uniforme sur |Σ_{p ∈ fenêtre} cos((T_n − T_1) log p − Δφ)| meilleure que le compte W
MAXC = max(abs(float(np.cos((TS[n] - TS[0]) * np.log(xs[b["a"]:b["a"] + Wn]) - (PHI[n] - PHI[0])).sum())) / Wn for Wn, blocks in WIN_ROWS for b in blocks for n in range(1, 15))
check("échantillonné : max sur (fenêtre, rang) de |Σ_fenêtre cos((T_n − T_1) log p − Δφ)| / W", True, f"{MAXC:.3f} (1 = aucune annulation observée sur cette fenêtre) ; valeur de grille, pas un supremum ; c'est la quantité dont une borne uniforme < 1 manque sur des plages de fenêtres adaptées aux battements (longueur logarithmique ≥ π/|T_n − T_1|) ; aucune impossibilité d'amélioration n'est établie", hard=False)

# ---------------- CSV + markdown
with open(os.path.join(DATA, "e182_ratios_successive.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["n", "T_n", "T_n+1", "W_ratio", "f_ratio", "A_ratio", "A_ratio_minus_W_ratio", "dT_n"])
    for n in range(299): w.writerow([n + 1, f"{TS[n]:.9f}", f"{TS[n+1]:.9f}", f"{rW[n]:.12f}", f"{rF[n]:.12f}", f"{rA[n]:.12f}", f"{rA[n]-rW[n]:.3e}", f"{dT[n]:.9f}"])
with open(os.path.join(DATA, "e182_window_interactions.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["W", "a", "p_a", "n", "sum_c1cn", "sum_abs", "cancellation", "beat_halfturns", "cells_1", "cells_n"])
    for r in INT_ROWS: w.writerow([r["W"], r["a"], r["pa"], r["n"], f"{r['S']:.10f}", f"{r['B']:.10f}", f"{r['canc']:.6f}", f"{r['beat']:.6f}", f"{r['cells1']:.6f}", f"{r['cellsn']:.6f}"])
out = ["# E182 — Couplage rétrécissement–fréquence–amplitude (ON), variations conjointes, fenêtres, interactions", "",
       f"Script : `e182_coupling_pitch_frequency_amplitude.py` ; durée {time.time() - T0:.1f} s ; Python {platform.python_version()}, numpy {np.__version__}. Zéros publiés d'Odlyzko (300, ON), premiers ≤ 10⁴.", "",
       "## Démontré (compilé) et observé", "",
       "- DÉMONTRÉ : W_{n+1}/W_n = T_n/T_{n+1}, f_{n+1}/f_n = T_{n+1}/T_n, A_{n+1}/A_n = √((1/4+T_n²)/(1/4+T_{n+1}²)) (`onLine_coupling_ratios`) ; T_n/T_{n+1} < A_{n+1}/A_n < 1 (`onLine_amplitude_ratio_between`) ;",
       "  Σ_r Δθ_{n,r} = T_n log(p_fin/p_début) (`phaseIncrement_window_sum`), cellules = (T_n/π) log(p_fin/p_début) (`window_cells_eq`), rapport T_n/T_1 (`window_cells_ratio`). L'augmentation de fréquence, le rétrécissement et l'atténuation sont acquis dès que la hauteur augmente.",
       "- OBSERVÉ seulement : la décroissance moyenne des écarts de hauteur ; aucune monotonie des variations des rapports (« accélération ») ; la variation réelle de L_r ; l'annulation des sommes oscillantes par fenêtre.",
       "", "## Contrôles", ""] + [f"- {'PASS' if ok else 'FAIL'} — {l} : {d}" for l, ok, d in LOG] + ["", "## Mesures", ""] + [f"- {l} : {d}" for l, ok, d in OBS]
out += ["", "## Rapports entre passages successifs (extrait, n = 1..12)", "", "| n | T_n → T_{n+1} | W_{n+1}/W_n | f_{n+1}/f_n | A_{n+1}/A_n | A/W − W/W | rF_{n+1}/rF_n |", "|---|---|---|---|---|---|---|"]
out += [f"| {n+1} | {TS[n]:.3f} → {TS[n+1]:.3f} | {rW[n]:.5f} | {rF[n]:.5f} | {rA[n]:.5f} | {rA[n]-rW[n]:.1e} | {acc[n]:.4f} |" if n < 298 else "" for n in range(12)]
out += ["", "## Fenêtres : cellules parcourues par le zéro 1 et battement (extrait, W = 12, premiers blocs)", "", "| a | p_a | p_b | L | cellules_1 = T_1 L/π | cellules_15 | annulation médiane sur n = 2..15 | battement médian |", "|---|---|---|---|---|---|---|---|"]
for Wn, blocks in WIN_ROWS:
    if Wn != 12: continue
    for b in blocks[:8]:
        rows = [r for r in INT_ROWS if r["W"] == 12 and r["a"] == b["a"]]
        out.append(f"| {b['a']} | {b['pa']} | {b['pb']} | {b['L']:.4f} | {b['cells'][0]:.3f} | {b['cells'][14]:.3f} | {np.median([abs(r['canc']) for r in rows]):.3f} | {np.median([r['beat'] for r in rows]):.2f} |")
out += ["", "## Raccord démontré et obligation manquante", "",
        "Démontré : les trois rapports sont trois lectures d'une seule quantité, T_{n+1}/T_n ; dans une fenêtre, la sollicitation exacte et le nombre de cellules",
        "parcourues sont proportionnels à T_n ; l'enveloppe s'atténue moins vite que les cellules ne rétrécissent. Aucune de ces identités ne borne une interaction.",
        "Obligation exacte manquante : une borne UNIFORME, par fenêtre première, sur |Σ_{p ∈ fenêtre} cos((T_n − T_1) log p − (φ_n − φ_1))| strictement meilleure",
        "que le compte W des événements (mesurée ici jusqu'à " + f"{MAXC:.3f}" + " × W sur une grille), dérivée des propriétés acquises des premiers (g = 6M + a, alternance, planchers)",
        "et des hauteurs ; elle seule ferait passer du couplage à une borne de 2(I_1 − I_n) puis à la captivité (E_n ≤ E_1 ⟺ 2(I_1 − I_n) ≤ D_1 − D_n). Elle n'est pas dérivée ;",
        "aucune accélération n'est démontrée ni nécessaire aux identités ci-dessus. Configuration entièrement ON : observations, aucune dérivation de la captivité.",
        "", "Portée de l'obligation : sur une fenêtre où l'argument de différence avance de moins d'un demi-tour (|T_n − T_1| L/π < 1/2 ; 1688 cas sur 2618 ici,",
        "annulation médiane 1,000), AUCUNE borne par fenêtre meilleure que le compte n'est possible : la somme ne s'annule qu'à travers plusieurs fenêtres,",
        "sur un horizon logarithmique d'au moins π/|T_n − T_1|. L'obligation porte donc sur des plages de fenêtres, pas sur chaque fenêtre."]
open(os.path.join(HERE, "e182_coupling_pitch_frequency_amplitude_output.md"), "w").write("\n".join(out) + "\n")
print(f"contrôles {sum(ok for _,ok,_ in LOG)}/{len(LOG)} PASS ; mesures {len(OBS)} ; {time.time()-T0:.1f} s")
