#!/usr/bin/env python3
"""E151 — cellule de contact à k fixé (k = 4) contre k = rang du zéro (k = n), 300 zéros publiés (auteur, 2026-10-02).

Protocole (rien d'autre que β et T de chaque zéro) :
  Zéro z(n) = (β_n, T_n), n = 1..300, T_n = zéros publiés d'Odlyzko, β_n = 1/2.
  Phase φ_n = arctan(T_n/β_n) ; contacts tangentiels C_k(n) = exp((φ_n + kπ)/T_n) (rayons q^ρ/ρ réels).
  Cellule k du zéro n : (C_k(n), C_{k+1}(n)] sur l'axe algébrique (réel positif) ; on y liste les premiers.
  Démarche A : k = 4 pour tout n.  Démarche B : k = n.
  Repères comparés (étiquettes de rang, E147/E148) : Occ(z_n) = p_{n−1}, p_min(z_n) = p_n (p_0 = 2), n-ième premier.
  Contrôle hors protocole (formules évaluées aux mêmes hauteurs, jamais présentées comme zéros) : β = 0,4 et β = 0,2.
  Lecture asymptotique de B : nπ ≈ θ(T_n) + 3π/2 (E142 (1)) ⟹ C_n ≈ √(T_n/(2πe))·exp((φ_n + 11π/8)/T_n).
"""
import math, os, bisect, time
t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e151_fixed_k_vs_rank_k_cells_output.md")
T = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]
assert len(T) == 300


def sieve(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** .5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


PR = sieve(10000)


def contact(beta, h, k):
    return math.exp((math.atan(h / beta) + k * math.pi) / h)


def primes_in(a, b):  # (a, b]
    return PR[bisect.bisect_right(PR, a):bisect.bisect_right(PR, b)]


def cell(beta, h, k):
    lo, hi = contact(beta, h, k), contact(beta, h, k + 1)
    return lo, hi, primes_in(lo, hi)


def theta(t):  # Riemann–Siegel theta, développement asymptotique
    return t / 2 * math.log(t / (2 * math.pi)) - t / 2 - math.pi / 8 + 1 / (48 * t) + 7 / (5760 * t ** 3)


def run(strategy, beta):
    rows = []
    for n in range(1, 301):
        h = T[n - 1]
        k = 4 if strategy == "A" else n
        lo, hi, ps = cell(beta, h, k)
        rows.append(dict(n=n, T=h, k=k, lo=lo, hi=hi, ps=ps, occ=PR[n - 1], pmin=PR[n], nth=PR[n - 1]))
    return rows


def summary(rows):
    occ = [r for r in rows if r["ps"]]
    cnt = {}
    for r in rows:
        cnt[len(r["ps"])] = cnt.get(len(r["ps"]), 0) + 1
    hit_occ = sum(1 for r in rows if r["occ"] in r["ps"])
    hit_pmin = sum(1 for r in rows if r["pmin"] in r["ps"])
    primes_seen = sorted({p for r in rows for p in r["ps"]})
    return occ, cnt, hit_occ, hit_pmin, primes_seen


L = ["# E151 — cellule de contact à k fixé (k = 4) contre k = rang (k = n), 300 zéros publiés", "",
     "Contacts tangentiels C_k = exp((φ + kπ)/T), φ = arctan(T/β), β = 1/2 ; cellule k = (C_k, C_{k+1}] sur l'axe réel positif ;",
     "aucune autre donnée que (β_n, T_n). Repères : Occ = p_{n−1}, p_min = p_n (p_0 = 2).", ""]

res = {}
for strat in ("A", "B"):
    for beta in (0.5, 0.4, 0.2):
        res[(strat, beta)] = run(strat, beta)

for strat, title in (("A", "Démarche A : k = 4 fixé"), ("B", "Démarche B : k = n (indice du zéro)")):
    rows = res[(strat, 0.5)]
    L += [f"## {title}", "", "| n | T_n | k | C_k | C_{k+1} | largeur | premiers dans (C_k, C_{k+1}] | Occ | p_min |", "|---|---|---|---|---|---|---|---|---|"]
    show = [r for r in rows if r["n"] <= 25 or r["ps"] or r["n"] in (50, 100, 150, 200, 250, 300)]
    for r in show:
        L.append(f"| {r['n']} | {r['T']:.6f} | {r['k']} | {r['lo']:.6f} | {r['hi']:.6f} | {r['hi']-r['lo']:.6f} | "
                 f"{', '.join(map(str, r['ps'])) or '∅'} | {r['occ']} | {r['pmin']} |")
    occ, cnt, ho, hp, seen = summary(rows)
    L += ["", f"- cellules non vides : {len(occ)}/300 ; répartition du nombre de premiers par cellule : "
          + ", ".join(f"{k} premier(s) → {v}" for k, v in sorted(cnt.items())),
          f"- premiers rencontrés (toutes cellules) : {seen}",
          f"- Occ(z_n) dans la cellule : {ho}/300 ; p_min(z_n) dans la cellule : {hp}/300",
          f"- rangs des cellules non vides : {[r['n'] for r in occ]}", ""]
    if strat == "A":
        L += [f"- C_4 → 1 : C_4(T_1) = {rows[0]['lo']:.4f}, C_4(T_300) = {rows[-1]['lo']:.4f} ; "
              f"premier n tel que C_5 < 2 : {next(r['n'] for r in rows if r['hi'] < 2)}", ""]
    else:
        ratio = [r["lo"] / (math.sqrt(r["T"] / (2 * math.pi * math.e)) * math.exp((math.atan(2 * r["T"]) + 11 * math.pi / 8) / r["T"])) for r in rows]
        gram = [(r["n"] * math.pi - theta(r["T"])) / math.pi for r in rows]
        L += [f"- C_n / [√(T/2πe)·exp((φ + 11π/8)/T)] : min {min(ratio):.4f}, max {max(ratio):.4f}, n = 300 : {ratio[-1]:.4f}",
              f"- (nπ − θ(T_n))/π : moyenne {sum(gram)/300:.3f}, min {min(gram):.3f}, max {max(gram):.3f} (attendu 3/2, E142)",
              f"- C_n(T_1) = {rows[0]['lo']:.4f}, C_n(T_300) = {rows[-1]['lo']:.4f}, p_300 = {PR[300]} ; "
              f"largeur relative π/T_300 = {math.pi/rows[-1]['T']:.5f}", ""]

L += ["## Contrôle β (mêmes hauteurs, β = 0,4 et 0,2 ; formules évaluées)", "",
      "| démarche | β | cellules non vides | premiers rencontrés | rangs où la liste diffère de β = 1/2 |", "|---|---|---|---|---|"]
for strat in ("A", "B"):
    base = res[(strat, 0.5)]
    for beta in (0.5, 0.4, 0.2):
        rows = res[(strat, beta)]
        occ, cnt, ho, hp, seen = summary(rows)
        diff = [r["n"] for r, b in zip(rows, base) if r["ps"] != b["ps"]]
        L.append(f"| {strat} | {beta} | {len(occ)} | {seen} | {diff if diff else 'aucun'} |")
D = [(math.atan(2 * h) - math.atan(h / 0.2)) for h in T]

# --- Enroulement (auteur, 2026-10-02) : conséquences du régime à indice fixé ---
PB = sieve(20000)
pos = lambda b, h, q: (h * math.log(q) - math.atan(h / b)) / math.pi
L += ["## Enroulement à indice fixé (conséquences, compilées dans Terminal/TowerWinding.lean)", ""]
for b in (0.5, 0.4, 0.2):
    ok = sum(1 for n in range(299) for k in range(1, 11) if contact(b, T[n + 1], k) < contact(b, T[n], k))
    L.append(f"- emboîtement C_k(T_{{n+1}}) < C_k(T_n), k = 1..10, β = {b} : {ok}/{299*10} (théorème : toujours, k ≥ 1)")
dev = [pos(.5, T[n], contact(.5, T[n + 1], 4)) - 4 * T[n] / T[n + 1] for n in range(299)]
L += [f"- le contact 4 du zéro n+1 lu dans la Tour du zéro n : position 4·T_n/T_{{n+1}} + δ, δ ∈ [{min(dev):.4f}, {max(dev):.4f}] "
      f"(n = 1 → 2 : {pos(.5, T[0], contact(.5, T[1], 4)):.3f}, dans la cellule 2 du zéro 1)", "",
      "| k | hauteur maximale ((k+1)π + π/2)/log 2 | rangs (≤ 300) dont la cellule k contient un premier |", "|---|---|---|"]
for k in range(0, 11):
    Hmax = ((k + 1) * math.pi + math.pi / 2) / math.log(2)
    ne = [n + 1 for n, h in enumerate(T) if primes_in(contact(.5, h, k), contact(.5, h, k + 1))]
    L.append(f"| {k} | {Hmax:.2f} | {ne if ne else '∅'} |")
L += ["", "| premier q | fenêtre de hauteur pour la cellule 4 : (4π+φ, 5π+φ]/log q | zéros dans la fenêtre |", "|---|---|---|"]
for q in (2, 3, 5, 7):
    L.append(f"| {q} | ({(4*math.pi+math.pi/2)/math.log(q):.2f}, {(5*math.pi+math.pi/2)/math.log(q):.2f}) approx. | "
             f"{[n + 1 for n, h in enumerate(T) if 4 < pos(.5, h, q) <= 5] or '∅'} |")
L += ["", "| n | T_n | indice de 2 | indice de Occ | indice(Occ)/n | √(T/2π) | premier couple de premiers consécutifs dans une même cellule |", "|---|---|---|---|---|---|---|"]
for n in (1, 2, 10, 100, 300):
    h = T[n - 1]
    coll = next((PB[i], PB[i + 1]) for i in range(len(PB) - 1) if math.ceil(pos(.5, h, PB[i])) == math.ceil(pos(.5, h, PB[i + 1])))
    kO = math.ceil(pos(.5, h, PR[n - 1])) - 1
    L.append(f"| {n} | {h:.4f} | {math.ceil(pos(.5, h, 2)) - 1} | {kO} | {kO/n:.2f} | {math.sqrt(h/2/math.pi):.3f} | {coll} |")
L += ["", "| q | avance moyenne en cellules par passage, n = 1..50 | n = 251..299 |", "|---|---|---|"]
for q in (2, 3, 5, 7, 11, 13):
    g = [(T[n + 1] - T[n]) * math.log(q) / math.pi for n in range(299)]
    L.append(f"| {q} | {sum(g[:50])/50:.3f} | {sum(g[-49:])/49:.3f} |")
L += ["", "- avance d'un réel q par passage = ΔT·log q/π (part de hauteur du registre) ; une cellule par passage en moyenne ⟺ "
      "log q = θ'(T) = ½ log(T/2π) ⟺ q = √(T/2π), coupure de Riemann–Siegel (point col de la phase θ(T) − T log n)", ""]
L += ["", f"- déplacement relatif des contacts exp(−D/T) − 1 à β = 0,2 : T_1 {math.exp(-D[0]/T[0])-1:.2e}, T_300 {math.exp(-D[-1]/T[-1])-1:.2e}",
      "", f"Durée : {time.time()-t0:.1f} s"]
open(OUT, "w").write("\n".join(L) + "\n")

try:
    import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
    fig, ax = plt.subplots(1, 2, figsize=(14, 5.5))
    for a, strat, ttl in ((ax[0], "A", "A : k = 4 fixé"), (ax[1], "B", "B : k = n")):
        rows = res[(strat, 0.5)]
        ns = [r["n"] for r in rows]
        a.fill_between(ns, [r["lo"] for r in rows], [r["hi"] for r in rows], color="tab:blue", alpha=.35, step="mid", label="cellule (C_k, C_{k+1}]")
        for p in PR[:4]:
            a.axhline(p, color="gray", lw=.6, ls=":"); a.text(301, p, f" {p}", va="center", fontsize=8)
        hits = [(r["n"], p) for r in rows for p in r["ps"]]
        if hits: a.plot(*zip(*hits), "o", color="tab:red", ms=3.5, label="premier dans la cellule")
        if strat == "B":
            a.plot(ns, [math.sqrt(r["T"] / (2 * math.pi * math.e)) for r in rows], "k--", lw=.8, label="√(T/2πe)")
        a.set_xlabel("n (rang du zéro)"); a.set_ylabel("q (axe algébrique)"); a.set_title(ttl); a.legend(fontsize=8); a.set_ylim(0.9, 7.5)
    fig.suptitle("E151 — cellules de contact des 300 premiers zéros (β = 1/2), premiers contenus")
    fig.tight_layout(); fig.savefig(os.path.join(HERE, "e151_fixed_k_vs_rank_k_cells.png"), dpi=130)
except ImportError:
    pass
print(open(OUT).read())
