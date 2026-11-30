#!/usr/bin/env python3
"""E352 — projection des reconstructions d'E345 à E350 sur les zéros connus (règle de l'auteur, 2026-10-21).

Règle : l'arrêt à 5000 écarts, la précision de calcul et le fait qu'une somme infinie n'est pas calculable en soi
interdisent de lire les zéros retrouvés comme des valeurs propres ; chaque résultat de reconstruction (T̂, β̂) est
PROJETÉ sur le zéro connu le plus proche et ARRONDI à ses valeurs (T_n, β_n = 1/2) ; les graphiques sont refaits avec
les valeurs projetées et les conclusions en sont tirées.

Zéros connus : les 5000 premiers zéros publiés (Odlyzko). Statut de β = 1/2 : rangs 1–3 démontrés dans Lean
(N(15) = 1, N(22) = 2, N(28) = 3, `CountingDeficit`, `ZetaBox*`) ; rangs 4–5000 certificat externe. La projection
INTRODUIT donc β = 1/2 comme donnée : après projection, β n'est plus une mesure ; ce qui reste mesurable est la
qualité de reconstruction de la courbe des premiers par la famille projetée, comparée à la famille brute, et le contrôle
du monde témoin ζ(s−δ)ζ(s+δ) (mêmes hauteurs, β = 1/2 ± δ), que la même projection doit DÉGRADER.

Sources (lues telles quelles, jamais rejouées) :
  E345  inverse_reconstruction.csv   (128 écarts, canal de comptage, K = 1…5)
  E349  e349_results.json            (5000 écarts, canal lissé, 12 modes ; runs de convergence ; témoin)
  E350  data/e350_axisA_results.json (projections spectrales, horizons et variantes ; témoin)
Canal de la reconstruction refaite : reste lissé compilé R(x) (socle E350, premiers seuls, 5000 écarts) ;
modèle d'un zéro c(x ; ρ) = −2 Re(x^ρ/(ρ(ρ+1))), aucune amplitude libre.
"""
import os, sys, json, math, csv, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
EXP = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(EXP, "E350_GrammarSpectralStability"))
import e350_common as C                      # noqa: E402

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt              # noqa: E402

T0 = time.time()
NGAPS = 5000
DELTA = C.DELTA
LOG = []
def say(s):
    LOG.append(s); print(s, flush=True)

# ---------------------------------------------------------------- zéros connus
ZEROS = np.loadtxt(os.path.join(EXP, "data", "odlyzko_zeros1_first5000.txt"))
assert len(ZEROS) == 5000
CERTIFIED_LEAN = 3   # rangs dont β = 1/2 est un théorème du dépôt

# ---------------------------------------------------------------- canal des premiers (5000 écarts)
ch = C.Channels(NGAPS)
P, u_gap, du_gap, R_gap, g_gap = ch.samples("zeta", NGAPS)
PW, _, _, RW_gap, gW_gap = ch.samples("witness", NGAPS)
LO, HI = math.log(50.0), math.log(ch.pmax)
ud, gd = C.dense(ch, "zeta", LO, HI, 1e-3)
_, gWd = C.dense(ch, "witness", LO, HI, 1e-3)
say(f"canal : {NGAPS} écarts, p_max = {ch.pmax}, grille dense {len(ud)} points sur u ∈ [{LO:.3f}, {HI:.3f}] ; {time.time()-T0:.1f}s")


def family_normalized(zs, u):
    """Σ des modes normalisés de la famille zs = [(T, β), …] sur la grille u (par blocs)."""
    out = np.zeros_like(u)
    for a in range(0, len(zs), 200):
        blk = zs[a:a + 200]
        rho = np.array([b + 1j * T for T, b in blk])
        out += (-2.0 * np.real(np.exp(np.outer(rho - 0.5, u)) / (rho * (rho + 1))[:, None])).sum(0)
    return out


def rms(x):
    return float(np.sqrt(np.mean(x * x)))


# ---------------------------------------------------------------- collecte des reconstructions brutes
raw = []   # dict(source, run, ngaps, L, T_hat, beta_hat)
with open(os.path.join(EXP, "E345_HarmonicCollaborationFiveZeros", "inverse_reconstruction.csv")) as f:
    for r in csv.DictReader(f):
        raw.append(dict(source="E345", run=f"{r['passage']}/K={r['K']}", ngaps=128, L=math.log(727 / 3),
                        T_hat=float(r["T_hat"]), beta_hat=float(r["beta_hat"])))
e349 = json.load(open(os.path.join(EXP, "E349_TwoMeetingInversion5000Gaps", "e349_results.json")))
for T, b in e349["zeta_5000"]["modes"]:
    raw.append(dict(source="E349", run="zeta_5000", ngaps=5000, L=HI - LO, T_hat=T, beta_hat=b))
for c in e349["convergence"]:
    for T, b in c["modes"]:
        raw.append(dict(source="E349", run=f"conv_{c['ngaps']}", ngaps=c["ngaps"], L=math.log(c["pmax"] / 3), T_hat=T, beta_hat=b))
rawW = [dict(source="E349", run="witness_5000", ngaps=5000, L=HI - LO, T_hat=T, beta_hat=b) for T, b in e349["witness_5000"]["modes"]]
e350 = json.load(open(os.path.join(EXP, "E350_GrammarSpectralStability", "data", "e350_axisA_results.json")))
for grp in ("horizons", "variants"):
    for h in e350[grp]:
        if h["channel"] != "zeta":
            continue
        for m in h["modes"]:
            raw.append(dict(source="E350", run=f"{grp}_{h['ngaps']}_{h['taper']}", ngaps=h["ngaps"], L=h["L"],
                            T_hat=m["T"], beta_hat=m["beta_used"]))
for m in e350["witness"]["modes"]:
    rawW.append(dict(source="E350", run="witness_20000", ngaps=20000, L=e350["witness"]["L"], T_hat=m["T"], beta_hat=m["beta_used"]))
say(f"reconstructions brutes collectées : {len(raw)} (zêta), {len(rawW)} (témoin)")


# ---------------------------------------------------------------- projection
def project(entries):
    """Projette chaque (T̂, β̂) sur le zéro connu le plus proche ; au sein d'un même run, deux modes projetés sur le même
    zéro sont un doublon : on garde le PREMIER extrait (les extractions sont successives, le dominant vient d'abord ;
    les suivants sont des parasites de l'horizon fini). La variante « le plus proche en T » gardait pour E349 le parasite
    25,006 (β̂ = 0,37) à la place du mode dominant 25,04 (β̂ = 0,52) : rejetée."""
    for e in entries:
        n = int(np.argmin(np.abs(ZEROS - e["T_hat"])))
        e["rank"] = n + 1; e["T_known"] = float(ZEROS[n]); e["beta_known"] = 0.5
        e["dT"] = e["T_hat"] - e["T_known"]; e["dbeta"] = e["beta_hat"] - 0.5
        e["resolution"] = math.pi / e["L"]          # résolution de Rayleigh de l'horizon en u
        e["lean_certified"] = e["rank"] <= CERTIFIED_LEAN
    for e in entries:
        same = [f for f in entries if f["run"] == e["run"] and f["source"] == e["source"] and f["rank"] == e["rank"]]
        e["kept"] = (same[0] is e)
    return entries

project(raw); project(rawW)
kept = [e for e in raw if e["kept"]]
say(f"projetés : {len(kept)} gardés, {len(raw)-len(kept)} doublons (parasites d'horizon fini) ; "
    f"|ΔT| médian {np.median([abs(e['dT']) for e in kept]):.4f}, |ΔT|/résolution médian "
    f"{np.median([abs(e['dT'])/e['resolution'] for e in kept]):.3f}, |Δβ| médian {np.median([abs(e['dbeta']) for e in kept]):.4f}")
with open(os.path.join(HERE, "projection_table.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(raw[0].keys())); w.writeheader()
    for e in raw + rawW: w.writerow(e)


# ---------------------------------------------------------------- reconstructions refaites : brute / projetée / connue
def recon_set(entries_run):
    rawfam = [(e["T_hat"], e["beta_hat"]) for e in entries_run]
    projfam = sorted({(e["T_known"], 0.5) for e in entries_run if e["kept"]})
    return rawfam, projfam

runs = {}
runs["E349 zeta_5000 (12 modes)"] = recon_set([e for e in raw if e["source"] == "E349" and e["run"] == "zeta_5000"])
v5000 = [e for e in raw if e["source"] == "E350" and e["run"].startswith("variants_5000_hann")]
if v5000:
    runs["E350 variants_5000_hann"] = recon_set(v5000)
h128 = [e for e in raw if e["source"] == "E350" and e["run"].startswith("horizons_128")]
if h128:
    runs["E350 horizons_128_hann"] = recon_set(h128)
e345_5 = [e for e in raw if e["source"] == "E345" and e["run"] == "masked_all/K=5"]
runs["E345 masked_all K=5 (128 écarts)"] = recon_set(e345_5)

known = [(float(T), 0.5) for T in ZEROS]
truth5000 = family_normalized(known, ud)
resid_truth = gd - truth5000
say(f"référence : 5000 zéros connus, RMS résiduel sur la grille dense {rms(resid_truth):.3e} (RMS du signal {rms(gd):.3e})")

table = []
for name, (rawfam, projfam) in runs.items():
    K = len(projfam)
    r_raw = rms(gd - family_normalized(rawfam, ud))
    r_proj = rms(gd - family_normalized(projfam, ud))
    r_knownK = rms(gd - family_normalized(known[:K], ud))
    # même famille projetée + complément des zéros connus au-delà (somme à 5000) : la queue manquante
    r_proj_tail = rms(gd - family_normalized(projfam, ud) - family_normalized([z for z in known if z not in projfam], ud))
    table.append(dict(run=name, n_raw=len(rawfam), n_proj=K, rms_raw=r_raw, rms_proj=r_proj, rms_knownK=r_knownK,
                      rms_proj_plus_tail=r_proj_tail, ranks=[int(np.argmin(np.abs(ZEROS - T))) + 1 for T, _ in projfam]))
    say(f"  {name}: K_proj={K} rangs {table[-1]['ranks']} | RMS brute {r_raw:.4e} | projetée {r_proj:.4e} | "
        f"connus 1..{K} {r_knownK:.4e} | projetée + queue 5000 {r_proj_tail:.4e}")

# convergence en N (troncature de la somme sur les zéros connus)
Ns = [1, 2, 3, 5, 8, 12, 20, 50, 100, 300, 1000, 2000, 5000]
conv = [(N, rms(gd - family_normalized(known[:N], ud))) for N in Ns]
say("troncature de la somme connue : " + ", ".join(f"N={N}: {r:.3e}" for N, r in conv))

# ---------------------------------------------------------------- synchronisation par écart (demande de chaque écart)
def per_gap(fam):
    """Sur chaque écart [p_k, p_{k+1}] : incrément du modèle contre incrément du reste (canal lissé, abscisses brutes)."""
    Rm = family_normalized(fam, np.log(ch.primes[:NGAPS + 1].astype(float))) * np.sqrt(ch.primes[:NGAPS + 1].astype(float))
    Rt = ch.ch["zeta"](ch.primes[:NGAPS + 1].astype(float))
    dm, dt = np.diff(Rm), np.diff(Rt)
    same = np.mean(np.sign(dm) == np.sign(dt))
    relerr = np.median(np.abs(dm - dt) / np.maximum(np.abs(dt), 1e-12))
    followed = np.mean(np.abs(dm - dt) <= 0.5 * np.abs(dt))
    return dict(same_sign=float(same), relerr_median=float(relerr), followed=float(followed))

gap_rows = []
for name, (rawfam, projfam) in runs.items():
    gap_rows.append(dict(run=name, raw=per_gap(rawfam), proj=per_gap(projfam), knownK=per_gap(known[:len(projfam)])))
gap_conv = [(N, per_gap(known[:N])) for N in Ns]
say("synchronisation par écart (5000 écarts), part suivie à 50 % : " +
    ", ".join(f"N={N}: {d['followed']:.3f}" for N, d in gap_conv))
for gr in gap_rows:
    say(f"  {gr['run']}: brute suivie {gr['raw']['followed']:.3f} (signe {gr['raw']['same_sign']:.3f}) | "
        f"projetée {gr['proj']['followed']:.3f} (signe {gr['proj']['same_sign']:.3f})")

# ---------------------------------------------------------------- contrôle : le monde témoin sous la même projection
witness_truth = [(float(T), 0.5 + DELTA) for T in ZEROS] + [(float(T), 0.5 - DELTA) for T in ZEROS]
wraw = [(e["T_hat"], e["beta_hat"]) for e in rawW if e["run"] == "witness_5000"]
wproj = sorted({(e["T_known"], 0.5) for e in rawW if e["run"] == "witness_5000" and e["kept"]})
Kw = len(wproj)
wcorrect = [(T, 0.5 + DELTA) for T, _ in wproj] + [(T, 0.5 - DELTA) for T, _ in wproj]
wit = dict(K=Kw, rms_signal=rms(gWd), rms_raw=rms(gWd - family_normalized(wraw, ud)),
           rms_proj_zeta_values=rms(gWd - family_normalized(wproj, ud)),
           rms_proj_witness_values=rms(gWd - family_normalized(wcorrect, ud)),
           rms_truth_5000pairs=rms(gWd - family_normalized(witness_truth, ud)))
say(f"témoin (5000 écarts) : K={Kw} ; RMS signal {wit['rms_signal']:.3e} | brute {wit['rms_raw']:.3e} | "
    f"projetée sur (T_n, 1/2) {wit['rms_proj_zeta_values']:.3e} | projetée sur (T_n, 1/2 ± δ) {wit['rms_proj_witness_values']:.3e} | "
    f"vérité 5000 paires {wit['rms_truth_5000pairs']:.3e}")

# ---------------------------------------------------------------- lecture de β à la fréquence projetée, les autres zéros connus retirés
# (contribution imposée : R − part fixe des autres vrais zéros ; E350 : β par translation, H = L = moitié de l'horizon)
L_half = (HI - LO) / 2
beta_rows = []
for n in range(12):
    T = float(ZEROS[n])
    others = known[:n] + known[n + 1:]
    g_clean = gd - family_normalized(others, ud)
    b_clean, _, _ = C.beta_from_translation(g_clean, ud, T, LO, L_half, L_half, "hann")
    b_dirty, _, _ = C.beta_from_translation(gd, ud, T, LO, L_half, L_half, "hann")
    brute = [e["beta_hat"] for e in kept if e["source"] == "E349" and e["run"] == "zeta_5000" and e["rank"] == n + 1]
    beta_rows.append(dict(rank=n + 1, T=T, beta_raw_E349=(brute[0] if brute else None), beta_at_Tn_signal=b_dirty, beta_at_Tn_others_removed=b_clean))
    say(f"  rang {n+1} T={T:.6f} : β̂ brute E349 {brute[0] if brute else float('nan'):.4f} | β̂ à T_n sur le signal {b_dirty:.4f} | "
        f"β̂ à T_n, autres zéros connus retirés {b_clean:.5f}")

# ---------------------------------------------------------------- E346 : cellules admissibles projetées
adm = []
with open(os.path.join(EXP, "E346_BilateralHarmonicRaccord", "admissibility.csv")) as f:
    for r in csv.DictReader(f):
        Tr = r["T_range_admissible"].strip("()").split("/")
        lo_, hi_ = float(Tr[0]), float(Tr[1])
        ranks = sorted({int(np.argmin(np.abs(ZEROS - t))) + 1 for t in np.linspace(lo_, hi_, 50)})
        adm.append(dict(regime=r["regime"], target_rank=int(r["target_rank"]), T_range=(lo_, hi_),
                        beta_range=r["beta_range_admissible"], projected_ranks=ranks, projected_betas=[0.5] * len(ranks)))
say("E346 cellules admissibles projetées : " + "; ".join(f"{a['regime']}→rangs {a['projected_ranks']}" for a in adm))

# ---------------------------------------------------------------- figures
BLUE, ORANGE, GREEN, PURPLE, GRAY = "#2563EB", "#D97706", "#059669", "#7C3AED", "#6B7280"
plt.rcParams.update({"font.size": 9, "axes.spines.top": False, "axes.spines.right": False, "axes.grid": True,
                     "grid.color": "#E5E7EB", "grid.linewidth": 0.5, "figure.dpi": 130})

# F1 : brute → projetée
fig, axes = plt.subplots(3, 1, figsize=(9, 9), sharex=True)
for ax, (src, title) in zip(axes, [("E345", "E345 — 128 écarts, canal de comptage (K = 1…5)"),
                                   ("E349", "E349 — 5000 écarts, canal lissé (12 modes) et runs de convergence"),
                                   ("E350", "E350 — projections spectrales, horizons et variantes")]):
    es = [e for e in raw if e["source"] == src and e["T_hat"] < 45]
    for e in es:
        col = BLUE if e["kept"] else GRAY
        ax.annotate("", xy=(e["T_known"], 0.5), xytext=(e["T_hat"], e["beta_hat"]),
                    arrowprops=dict(arrowstyle="-", color=col, lw=0.6, alpha=0.5))
        ax.plot(e["T_hat"], e["beta_hat"], "o", ms=3.5, color=col, mec="white", mew=0.5)
    ax.plot(ZEROS[ZEROS < 45], np.full(np.sum(ZEROS < 45), 0.5), "s", ms=5, color=ORANGE, mec="white", mew=0.6, zorder=5)
    ax.axhline(0.5, color=ORANGE, lw=0.8, alpha=0.6)
    ax.set_title(title, loc="left", fontsize=9.5)
    ax.set_ylabel("β")
    ax.text(0.99, 0.95, f"{sum(e['kept'] for e in es)} gardés · {sum(not e['kept'] for e in es)} doublons (gris)",
            transform=ax.transAxes, ha="right", va="top", fontsize=8, color=GRAY)
axes[0].plot([], [], "o", color=BLUE, label="reconstruction brute (T̂, β̂)")
axes[0].plot([], [], "s", color=ORANGE, label="zéro connu (T_n, 1/2) — cible de la projection")
axes[0].legend(loc="lower right", frameon=False, fontsize=8)
axes[-1].set_xlabel("T (hauteur)")
fig.suptitle("E352 — chaque reconstruction est projetée sur le zéro connu le plus proche et arrondie à (T_n, 1/2)", fontsize=10)
fig.tight_layout(); fig.savefig(os.path.join(HERE, "figures", "e352_F1_raw_to_projected.png")); plt.close(fig)

# F2 : RMS résiduel brute / projetée / connus / + queue (zêta) et témoin
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11, 4), gridspec_kw=dict(width_ratios=[3, 1.6]))
labels = [t["run"] for t in table]; x = np.arange(len(labels)); wdt = 0.2
for i, (key, lab, col) in enumerate([("rms_raw", "famille brute", BLUE), ("rms_proj", "famille projetée (T_n, 1/2)", ORANGE),
                                     ("rms_knownK", "zéros connus 1..K", GREEN), ("rms_proj_plus_tail", "projetée + queue connue → 5000", PURPLE)]):
    vals = [t[key] for t in table]
    ax1.bar(x + (i - 1.5) * wdt, vals, wdt, color=col, label=lab, edgecolor="white", linewidth=1)
    for xi, v in zip(x + (i - 1.5) * wdt, vals):
        ax1.text(xi, v * 1.08, f"{v:.1e}", ha="center", fontsize=6.5, rotation=90)
ax1.set_yscale("log"); ax1.set_xticks(x); ax1.set_xticklabels([l.replace(" (", "\n(") for l in labels], fontsize=7.5)
ax1.set_ylabel("RMS du résidu g − modèle (grille dense, u ∈ [log 50, log p_max])")
ax1.axhline(rms(gd), color=GRAY, lw=0.8, ls="--"); ax1.text(len(labels) - 0.5, rms(gd) * 1.1, "RMS du signal", ha="right", fontsize=7, color=GRAY)
ax1.set_title("Zêta, 5000 écarts : la projection ne dégrade pas la reconstruction ; le résidu est la queue", loc="left", fontsize=9)
ax1.legend(frameon=False, fontsize=7.5, loc="upper right")
wk = ["signal", "brute\n(β ≈ 0,62)", "projetée\n(T_n, 1/2)", "projetée\n(T_n, 1/2 ± δ)", "vérité\n5000 paires"]
wv = [wit["rms_signal"], wit["rms_raw"], wit["rms_proj_zeta_values"], wit["rms_proj_witness_values"], wit["rms_truth_5000pairs"]]
ax2.bar(range(5), wv, color=[GRAY, BLUE, ORANGE, GREEN, PURPLE], edgecolor="white")
for i, v in enumerate(wv): ax2.text(i, v * 1.08, f"{v:.1e}", ha="center", fontsize=7)
ax2.set_yscale("log"); ax2.set_xticks(range(5)); ax2.set_xticklabels(wk, fontsize=7)
ax2.set_title(f"Témoin ζ(s−δ)ζ(s+δ), K = {Kw}", loc="left", fontsize=9)
fig.tight_layout(); fig.savefig(os.path.join(HERE, "figures", "e352_F2_residual_rms.png")); plt.close(fig)

# F3 : convergence de la troncature + points bruts/projetés
fig, ax = plt.subplots(figsize=(8, 4))
ax.plot([N for N, _ in conv], [r for _, r in conv], "-o", color=GREEN, lw=1.5, ms=4, label="somme tronquée aux N premiers zéros connus")
for t, mk, col in zip(table, ["^", "v", "<", ">"], [BLUE, ORANGE, PURPLE, GRAY]):
    ax.plot([t["n_proj"]], [t["rms_raw"]], mk, color=col, ms=8, mfc="none", label=f"{t['run']} — brute")
    ax.plot([t["n_proj"]], [t["rms_proj"]], mk, color=col, ms=8, label=f"{t['run']} — projetée")
ax.set_xscale("log"); ax.set_yscale("log"); ax.set_xlabel("nombre de zéros N (ou K modes)"); ax.set_ylabel("RMS du résidu")
ax.set_title("Une somme infinie n'est pas calculable : le résidu d'une famille de K zéros est la queue au-delà de K", loc="left", fontsize=9)
ax.legend(frameon=False, fontsize=7, loc="lower left")
fig.tight_layout(); fig.savefig(os.path.join(HERE, "figures", "e352_F3_truncation_convergence.png")); plt.close(fig)

# F4 : synchronisation par écart
fig, ax = plt.subplots(figsize=(8, 4))
ax.plot([N for N, _ in gap_conv], [d["followed"] for _, d in gap_conv], "-o", color=GREEN, lw=1.5, ms=4, label="zéros connus 1..N : part des 5000 écarts suivis à 50 %")
ax.plot([N for N, _ in gap_conv], [d["same_sign"] for _, d in gap_conv], "-s", color=PURPLE, lw=1.2, ms=4, label="zéros connus 1..N : part de même signe")
for gr, t, mk, col in zip(gap_rows, table, ["^", "v", "<", ">"], [BLUE, ORANGE, GRAY, GRAY]):
    ax.plot([t["n_proj"]], [gr["raw"]["followed"]], mk, color=col, ms=8, mfc="none", label=f"{t['run']} — brute")
    ax.plot([t["n_proj"]], [gr["proj"]["followed"]], mk, color=col, ms=8, label=f"{t['run']} — projetée")
ax.set_xscale("log"); ax.set_ylim(0, 1.02); ax.set_xlabel("nombre de zéros N (ou K modes)"); ax.set_ylabel("part des écarts")
ax.set_title("Demande de chaque écart premier : suivie par la famille projetée comme par la brute, saturée par la queue", loc="left", fontsize=9)
ax.legend(frameon=False, fontsize=6.5, loc="upper left")
fig.tight_layout(); fig.savefig(os.path.join(HERE, "figures", "e352_F4_per_gap_sync.png")); plt.close(fig)

# F5 : β lue à T_n après projection
fig, ax = plt.subplots(figsize=(8, 4))
rk = [b["rank"] for b in beta_rows]
ax.plot(rk, [b["beta_at_Tn_signal"] for b in beta_rows], "o", color=BLUE, ms=6, label="β̂ par translation à T_n sur le signal entier")
ax.plot(rk, [b["beta_at_Tn_others_removed"] for b in beta_rows], "s", color=ORANGE, ms=6, label="β̂ à T_n, les 4999 autres zéros connus retirés")
ax.plot([b["rank"] for b in beta_rows if b["beta_raw_E349"] is not None], [b["beta_raw_E349"] for b in beta_rows if b["beta_raw_E349"] is not None],
        "^", color=GRAY, ms=6, mfc="none", label="β̂ brute E349 (T̂ libre)")
ax.axhline(0.5, color=GREEN, lw=1); ax.text(12.3, 0.5, "1/2", color=GREEN, va="center", fontsize=8)
ax.axvspan(0.5, CERTIFIED_LEAN + 0.5, color=GREEN, alpha=0.07); ax.text(2, ax.get_ylim()[1] if False else 0.56, "β = 1/2 démontré dans Lean", fontsize=7, color=GREEN, ha="center")
ax.set_xlabel("rang du zéro connu"); ax.set_ylabel("β̂"); ax.set_xticks(rk)
ax.set_title("Après projection de la fréquence, la lecture de β à T_n ne dépend que de ce qui est retiré du signal", loc="left", fontsize=9)
ax.legend(frameon=False, fontsize=7.5, loc="lower right")
fig.tight_layout(); fig.savefig(os.path.join(HERE, "figures", "e352_F5_beta_after_projection.png")); plt.close(fig)

# ---------------------------------------------------------------- sorties
out = dict(ngaps=NGAPS, pmax=ch.pmax, dense_grid=dict(lo=LO, hi=HI, n=len(ud)), n_raw=len(raw), n_kept=len(kept),
           rms_signal=rms(gd), rms_truth_5000=rms(resid_truth), runs=table, truncation=conv, per_gap=gap_rows,
           per_gap_truncation=[(N, d) for N, d in gap_conv], witness=wit, beta_after_projection=beta_rows, e346_admissible_projected=adm,
           elapsed_s=time.time() - T0, log=LOG)
json.dump(out, open(os.path.join(HERE, "e352_results.json"), "w"), indent=1, default=float)
say(f"terminé en {time.time()-T0:.1f}s")
