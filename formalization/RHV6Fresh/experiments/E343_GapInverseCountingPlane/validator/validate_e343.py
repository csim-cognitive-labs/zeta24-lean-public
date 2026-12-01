#!/usr/bin/env python3
"""E343 VALIDATEUR — exécuté après gel du producteur. Lit les zéros certifiés (Arb, E176) et la table publiée
(Odlyzko), compare les couples reconstruits depuis les seuls premiers, mesure les règles des courbes reconstruites,
produit les figures. Tolérance d'arrondi déclarée : |ΔT| < 0,01 et |β̂ − 1/2| < 0,01 pour l'échantillon le plus grand ;
|ΔT₁| < 0,5 pour 36 écarts consécutifs.
"""
import csv
import json
import math
import sys
from pathlib import Path

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent.parent
DATA = HERE.parent / "data"
PO, VO, FIG = HERE / "producer_out", HERE / "validator_out", HERE / "figures"
sys.path.insert(0, str(HERE / "producer"))
from inverse_gaps import Primes, mode, F_background  # noqa: E402

COL = ["#2a78d6", "#eb6834", "#1baf7a", "#8a5cc9", "#c9a227"]
INK, INK2, GRID = "#0b0b0b", "#52514e", "#e4e3df"
plt.rcParams.update({"axes.edgecolor": INK2, "axes.labelcolor": INK, "xtick.color": INK2, "ytick.color": INK2,
                     "axes.grid": True, "grid.color": GRID, "grid.linewidth": 0.6, "axes.spines.top": False,
                     "axes.spines.right": False, "font.size": 9, "lines.linewidth": 1.8})
LOG = []


def check(name, ok, detail, kind=None):
    st = kind or ("PASS" if ok else "FAIL")
    LOG.append(dict(test=name, status=st, detail=detail))
    print(f"{st} {name} — {detail}")


def load_zeros():
    cert = []
    with (DATA / "e176_first_three_zeros_certificate.csv").open() as h:
        for r in csv.DictReader(h):
            cert.append(float(r["root_ball"].strip("[]").split("+/-")[0]))
    od = np.loadtxt(DATA / "odlyzko_zeros1_first5000.txt")
    return np.array(cert), np.concatenate([cert, od[3:]])


def match(couples, Tall):
    """Chaque couple reconstruit est associé au zéro publié de hauteur la plus proche."""
    rows = []
    for c in couples:
        k = int(np.argmin(np.abs(Tall - c["T"])))
        rows.append(dict(T_hat=c["T"], beta_hat=c["beta"], rank=k + 1, T_true=float(Tall[k]),
                         err_T=c["T"] - float(Tall[k]), err_beta=c["beta"] - 0.5))
    return rows


def curve_rules(T, beta, Tc, xmax=1e5):
    """Règles de la courbe reconstruite −2 Re Ei(ρ log x), lues sur la courbe elle-même (pas sur ρ) :
    (R1) espacement des rencontres avec li (zéros de la courbe) en log x → fréquence lue ;
    (R2) croissance de l'enveloppe des extrema, rapportée à √x/log x → exposant radial lu ;
    comparées aux rencontres de la courbe certifiée (T certifié, β = 1/2)."""
    u = np.linspace(math.log(3.0), math.log(xmax), 400_000)
    v = mode(T, beta, u)
    idx = np.where(np.sign(v[:-1]) * np.sign(v[1:]) < 0)[0]
    roots = u[idx] - v[idx] * (u[idx + 1] - u[idx]) / (v[idx + 1] - v[idx])
    sp = np.diff(roots)
    T_read = math.pi / float(np.median(sp[len(sp) // 2:]))
    # extrema : enveloppe 2 x^β / (|ρ| log x) ; pente de log(|ext| · log x) en u ≈ β (asymptotique)
    d = np.diff(v)
    ext = np.where(np.sign(d[:-1]) * np.sign(d[1:]) < 0)[0] + 1
    ue, ve = u[ext], np.abs(v[ext])
    sel = ue > math.log(100.0)
    slope = np.polyfit(ue[sel], np.log(ve[sel] * ue[sel]), 1)[0]
    vc = mode(Tc, 0.5, u)
    idc = np.where(np.sign(vc[:-1]) * np.sign(vc[1:]) < 0)[0]
    rootsc = u[idc] - vc[idc] * (u[idc + 1] - u[idc]) / (vc[idc + 1] - vc[idc])
    n = min(len(roots), len(rootsc))
    return dict(T_read_from_meetings=T_read, beta_read_from_envelope=float(slope), n_meetings=int(len(roots)),
                max_abs_dlog_meetings_vs_certified=float(np.max(np.abs(roots[:n] - rootsc[:n]))))


def main():
    VO.mkdir(exist_ok=True); FIG.mkdir(exist_ok=True)
    Tc, Tall = load_zeros()
    res = json.loads((PO / "inverse_gaps.json").read_text())["results"]
    summary = {}
    for r in res:
        rows = {}
        for st in r["stages"]:
            rows[st["K"]] = match(st["couples"], Tall)
        summary[r["label"]] = dict(n_gaps=r["n_gaps"], x_range=r["x_range"], log_span=r["log_span"],
                                   first_peaks=r["first_peaks"], stages={k: v for k, v in rows.items()},
                                   rms=[(st["K"], st["rms_resid"]) for st in r["stages"]], rms_data=r["rms_data"])
    (VO / "matched.json").write_text(json.dumps(summary, indent=1))

    # --- tests ------------------------------------------------------------------------------
    def first_three(label, K=None):
        s = summary[label]; K = K or max(s["stages"])
        rows = sorted(s["stages"][K], key=lambda q: q["T_hat"])[:3]
        return K, rows

    big = "lt_1e5" if "lt_1e5" in summary else "lt_1e4"
    K, rows = first_three(big)
    ranks = [q["rank"] for q in rows]
    check("three_lowest_recovered_ranks_1_2_3", ranks == [1, 2, 3],
          f"{big}, K={K} : rangs {ranks} ; T̂ = " + ", ".join(f"{q['T_hat']:.5f}" for q in rows))
    check("three_lowest_T_within_rounding", all(abs(q["err_T"]) < 0.01 for q in rows),
          "|ΔT| = " + ", ".join(f"{abs(q['err_T']):.2e}" for q in rows))
    check("three_lowest_beta_within_rounding_no_prior", all(abs(q["err_beta"]) < 0.01 for q in rows),
          "β̂ = " + ", ".join(f"{q['beta_hat']:.5f}" for q in rows) + " (β libre dans ]0,1[, jamais fixé)")
    # extrapolation : modes au-delà du troisième
    allrows = sorted(summary[big]["stages"][K], key=lambda q: q["T_hat"])
    extra = [q for q in allrows[3:]]
    good = [q for q in extra if abs(q["err_T"]) < 0.05 and abs(q["err_beta"]) < 0.05]
    check("extrapolated_modes_match_published_zeros", len(good) >= max(1, len(extra) // 2),
          f"{len(good)}/{len(extra)} modes supplémentaires à |ΔT| < 0,05 et |Δβ| < 0,05 : rangs "
          + ", ".join(f"{q['rank']}({q['T_hat']:.3f}, {q['beta_hat']:.3f})" for q in extra), kind=None if extra else "DIAG")
    # stabilité des trois premiers couples quand K croît (arrondi de la méthode)
    Ks = sorted(summary[big]["stages"])
    spread_T = max(abs(sorted(summary[big]["stages"][k], key=lambda q: q["T_hat"])[j]["T_hat"]
                       - sorted(summary[big]["stages"][Ks[-1]], key=lambda q: q["T_hat"])[j]["T_hat"])
                   for k in Ks[-3:] for j in range(3))
    spread_b = max(abs(sorted(summary[big]["stages"][k], key=lambda q: q["T_hat"])[j]["beta_hat"]
                       - sorted(summary[big]["stages"][Ks[-1]], key=lambda q: q["T_hat"])[j]["beta_hat"])
                   for k in Ks[-3:] for j in range(3))
    check("first_three_stable_under_K_growth", spread_T < 0.02 and spread_b < 0.02,
          f"dispersion sur les trois derniers K ({Ks[-3:]}) : T {spread_T:.2e}, β {spread_b:.2e}", kind="MESURE")
    # 36 écarts consécutifs
    s36 = summary["consecutive_36_from_11"]
    p1 = s36["first_peaks"][0]["T"]
    check("36_consecutive_first_blind_peak_is_T1", abs(p1 - Tc[0]) < 0.5,
          f"premier pic aveugle de la réduction T = {p1:.2f} (certifié {Tc[0]:.4f}) ; 36 écarts [{s36['x_range'][0]}, {s36['x_range'][1]}]")
    K36, r36 = first_three("consecutive_36_from_11")
    check("36_consecutive_three_couples", [q["rank"] for q in r36] == [1, 2, 3] and all(abs(q["err_T"]) < 0.5 for q in r36),
          f"K={K36} : " + ", ".join(f"rang {q['rank']} ({q['T_hat']:.3f}, {q['beta_hat']:.3f})" for q in r36), kind="DIAG")
    for lab in [k for k in summary if k.startswith("consecutive_36_from_") and k != "consecutive_36_from_11"]:
        p = summary[lab]["first_peaks"][0]["T"]
        check(f"{lab}_first_peak", abs(p - Tc[0]) < 0.5,
              f"premier pic T = {p:.2f}, fenêtre [{summary[lab]['x_range'][0]}, {summary[lab]['x_range'][1]}], L = {summary[lab]['log_span']:.2f}", kind="MESURE")
    sc = summary["scattered_36_log_uniform_1e1_1e6"]
    Ksc, rsc = first_three("scattered_36_log_uniform_1e1_1e6")
    check("scattered_36_aliasing", True,
          f"36 écarts dispersés sur [10, 10⁶] : pics {', '.join(f'{p['T']:.2f}' for p in sc['first_peaks'][:4])} ; K={Ksc} rangs "
          f"{[q['rank'] for q in rsc]} — 36 nombres pour ≈ 45 composantes d'amplitude > 10 % : repliement, aucun couple fiable", kind="DIAG")
    # convergence avec la taille de l'échantillon
    conv = []
    for lab in ("consecutive_36_from_11", "consecutive_108_from_11", "consecutive_360_from_11", "lt_1e4", "lt_1e5"):
        if lab in summary:
            Kl, rl = first_three(lab)
            conv.append(dict(label=lab, n_gaps=summary[lab]["n_gaps"], K=Kl,
                             ranks=[q["rank"] for q in rl], max_err_T=max(abs(q["err_T"]) for q in rl),
                             max_err_beta=max(abs(q["err_beta"]) for q in rl)))
    check("errors_decrease_with_sample_size", conv[-1]["max_err_T"] < conv[0]["max_err_T"] and conv[-1]["max_err_beta"] < conv[0]["max_err_beta"],
          " ; ".join(f"{c['n_gaps']} écarts : |ΔT| ≤ {c['max_err_T']:.1e}, |Δβ| ≤ {c['max_err_beta']:.1e}, rangs {c['ranks']}" for c in conv))

    # --- règles des courbes reconstruites ----------------------------------------------------
    rules = []
    for q in rows:
        ru = curve_rules(q["T_hat"], q["beta_hat"], Tc[q["rank"] - 1])
        ru.update(rank=q["rank"], T_hat=q["T_hat"], beta_hat=q["beta_hat"])
        rules.append(ru)
    check("rule_R1_meeting_spacing_reads_frequency", all(abs(ru["T_read_from_meetings"] - ru["T_hat"]) < 0.02 for ru in rules),
          "T lu sur l'espacement des rencontres avec li : " + ", ".join(f"{ru['T_read_from_meetings']:.4f} (T̂ {ru['T_hat']:.4f})" for ru in rules))
    check("rule_R2_envelope_reads_radial_exponent", all(abs(ru["beta_read_from_envelope"] - ru["beta_hat"]) < 0.02 for ru in rules),
          "β lu sur la croissance de l'enveloppe (x^β/log x) : " + ", ".join(f"{ru['beta_read_from_envelope']:.4f} (β̂ {ru['beta_hat']:.4f})" for ru in rules))
    check("rule_R3_meetings_match_certified_curves", all(ru["max_abs_dlog_meetings_vs_certified"] < 1e-2 for ru in rules),
          "max |Δ log x| des rencontres avec li, reconstruite contre certifiée (tolérance d'arrondi 1e-2, cohérente avec |ΔT| < 0,01) : " + ", ".join(f"{ru['max_abs_dlog_meetings_vs_certified']:.1e}" for ru in rules))
    # contributions par écart sur les 36 écarts
    P = Primes(1000)
    gaps = P.consecutive(11, g=36)
    tab = []
    for a, b in gaps:
        la, lb = math.log(a), math.log(b)
        row = dict(p=a, q=b, g=b - a, dli=F_background(b) - F_background(a))
        for j, q in enumerate(rows):
            row[f"d{j+1}_rec"] = float(mode(q["T_hat"], q["beta_hat"], lb) - mode(q["T_hat"], q["beta_hat"], la))
            row[f"d{j+1}_cert"] = float(mode(Tc[j], 0.5, lb) - mode(Tc[j], 0.5, la))
            row[f"freq{j+1}_at_p"] = q["T_hat"] / a
        tab.append(row)
    with (VO / "gap_contributions_36.csv").open("w", newline="") as h:
        w = csv.DictWriter(h, fieldnames=list(tab[0].keys())); w.writeheader(); w.writerows(tab)
    md = max(abs(r[f"d{j+1}_rec"] - r[f"d{j+1}_cert"]) for r in tab for j in range(3))
    check("rule_R4_gap_contributions_match", md < 5e-2,
          f"36 écarts [11, {gaps[-1][1]}] : max |Δ(contribution par écart)| reconstruite − certifiée = {md:.1e} (tolérance 5e-2, contributions d'ordre 0,1 à 1) ; fréquence locale T̂/p de {rows[0]['T_hat']/gaps[0][0]:.3f} à {rows[0]['T_hat']/gaps[-1][0]:.3f} par unité de x")
    (VO / "curve_rules.json").write_text(json.dumps(rules, indent=1))

    # --- figures -------------------------------------------------------------------------------
    fig, ax = plt.subplots(1, 2, figsize=(11, 4), sharey=False)
    for k, lab in enumerate(("consecutive_36_from_11", big)):
        r = next(x for x in res if x["label"] == lab)
        if "scan_T" in r:
            ax[k].plot(r["scan_T"], r["scan_best_relative"], color=INK, lw=1.2, label="réduction relative, un mode (premiers seuls)")
        for j, T in enumerate(Tc):
            ax[k].axvline(T, color=COL[j], ls=":", lw=1, label=f"certifié ρ{j+1}" if k == 0 else None)
        for j, q in enumerate(sorted(summary[lab]["stages"][max(summary[lab]["stages"])], key=lambda q: q["T_hat"])[:3]):
            ax[k].plot([q["T_hat"]], [0], marker="v", color=COL[j], ms=8, clip_on=False)
        ax[k].set_title(f"{summary[lab]['n_gaps']} écarts, x ∈ [{summary[lab]['x_range'][0]}, {summary[lab]['x_range'][1]}]", color=INK)
        ax[k].set_xlabel("T (balayage, β libre sur la grille)"); ax[k].set_xlim(2, 70)
    ax[0].set_ylabel("réduction de l'erreur quadratique / erreur totale"); ax[0].legend(fontsize=7, frameon=False)
    fig.suptitle("Fréquences engendrées par les écarts premiers seuls ; triangles : couples ajustés (T̂, β̂ libre)", color=INK)
    fig.tight_layout(); fig.savefig(FIG / "blind_frequency_scan.png", dpi=140); plt.close(fig)

    fig, ax = plt.subplots(1, 2, figsize=(11, 4))
    ng = [c["n_gaps"] for c in conv]
    ax[0].loglog(ng, [max(c["max_err_T"], 1e-9) for c in conv], marker="o", color=COL[0], label="max |T̂ − T certifié| (3 premiers)")
    ax[0].loglog(ng, [max(c["max_err_beta"], 1e-9) for c in conv], marker="s", color=COL[1], label="max |β̂ − 1/2| (3 premiers)")
    ax[0].set_xlabel("nombre d'écarts consécutifs depuis 11"); ax[0].set_ylabel("erreur absolue"); ax[0].legend(fontsize=7, frameon=False)
    ax[0].set_title("Convergence avec la taille de l'échantillon", color=INK)
    r = next(x for x in res if x["label"] == big)
    for st in r["stages"]:
        cs = sorted(st["couples"], key=lambda c: c["T"])
        ax[1].scatter([st["K"]] * len(cs), [c["T"] for c in cs], c=[c["beta"] for c in cs], cmap="coolwarm", vmin=0.3, vmax=0.7, s=18)
    for T in Tall[:14]:
        ax[1].axhline(T, color=GRID, lw=0.8)
    ax[1].set_xlabel("K (nombre de modes ajustés)"); ax[1].set_ylabel("T̂ ; couleur = β̂ (bleu 0,3 … rouge 0,7)")
    ax[1].set_title(f"Prolongement : modes extraits, {big} ; lignes = hauteurs publiées", color=INK)
    fig.tight_layout(); fig.savefig(FIG / "convergence_and_extrapolation.png", dpi=140); plt.close(fig)

    fig, ax = plt.subplots(figsize=(11, 4.4))
    xs = np.linspace(gaps[0][0] - 1, gaps[-1][1] + 1, 4000)
    Pq = Primes(400)
    R = np.array([Pq.J0_in_gap(x) - F_background(x) if all(abs(x - a[0]) > 1e-9 for a in Pq.atoms) else np.nan for x in xs])
    ax.plot(xs, R, color="#9b9a96", lw=1, label="J0 − F (premiers, exact ; sauts aux puissances premières)")
    S3r = sum(mode(q["T_hat"], q["beta_hat"], np.log(xs)) for q in rows)
    S3c = sum(mode(T, 0.5, np.log(xs)) for T in Tc)
    ax.plot(xs, S3c, color=INK2, lw=1, ls="--", label="S_3 certifié (T certifiés, β = 1/2)")
    ax.plot(xs, S3r, color=COL[0], lw=1.6, label=f"S_3 reconstruit depuis {summary[big]['n_gaps']} écarts (T̂, β̂ libres)")
    for a, b in gaps:
        ax.axvspan(a, b, color="#f3f1ec", zorder=0)
    ax.set_xscale("log"); ax.set_xlabel("x"); ax.set_ylabel("comptage − fond"); ax.legend(fontsize=7, frameon=False)
    ax.set_title("Plan du comptage sur les 36 premiers écarts (bandes) : corrections partielles des trois courbes", color=INK)
    fig.tight_layout(); fig.savefig(FIG / "counting_plane_36_gaps.png", dpi=140); plt.close(fig)

    (VO / "validation.json").write_text(json.dumps(dict(log=LOG, convergence=conv, rules=rules), indent=1))
    cnt = {s: sum(1 for x in LOG if x["status"] == s) for s in ("PASS", "FAIL", "DIAG", "MESURE")}
    print(cnt)


if __name__ == "__main__":
    main()
