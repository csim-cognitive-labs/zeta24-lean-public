#!/usr/bin/env python3
"""E348 — candidats d'inégalité arithmétique pour le chaînon manquant du but :854 (étapes 3–5 du plan fusionné, 2026-10-20).

Cible (étape 2, `CIBLE_VERIFIEE.md`) : à la hauteur de la première rupture, le pas sortant est figé (deux signaux de même
fréquence) ; il faut une inégalité lue sur les seuls premiers qui interdise deux signaux authentiques de même fréquence.
Cahier des charges (étape 3) : (i) lue sur les seuls premiers (poids exacts Λ, pas le seul support) ; (ii) jamais obtenue par
soustraction des zéros ; (iii) fausse dans le monde témoin ζ(s−δ)ζ(s+δ) (poids Λ(n)(n^δ + n^{−δ}), même support) ;
(iv) ni borne du reste à exposant fixé ni accroissement de comptage ; (v) non équivalente à RH une fois quantifiée.

Candidats = les trois seules quantités déjà MESURÉES qui séparent zêta du témoin :
  (a) exposant d'amplitude de chaque mode extrait depuis les seuls premiers (E311, cité, non rejoué : 283 s) ;
  (b) résidu d'écart pondéré par p^{−α}, g_n − Λ(p_n), premiers seuls (E329 cité pour zêta ; ici RECALCULÉ avec les poids
      exacts de zêta ET du témoin, jusqu'à 10^8) ;
  (c) pente d'amplitude de la contribution imposée par fenêtres (E324, cité, non rejoué : 89 s).
Pour chacun : force logique par le théorème compilé qui le classe, puis test numérique zêta / témoin.
Aucun zéro fabriqué ; aucune normalisation dans une lecture radiale ; aucun énoncé sur zêta tiré du témoin.
"""
import json, math, os, time
import numpy as np

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
EXP = os.path.dirname(HERE)
DELTA = 0.1
XMAX = 10 ** 8
LOG = []


def log(status, label, detail, force):
    LOG.append(dict(status=status, test=label, detail=detail, force=force))
    print(f"{status:<10} {label} — {detail}\n           force : {force}", flush=True)


# ------------------------------------------------------------ (a) exposant d'amplitude par mode (E311, cité)
m = json.load(open(os.path.join(EXP, "E311_SuccessiveModeExtraction", "e311_metrics.json")))
zeta_b = [(round(x["T_hat"], 3), round(x["b"], 4), round(x["se"], 4)) for x in m["modes"][:6]]
wit_b = [(round(t, 3), round(b, 4)) for t, b in m["witness"][:6]]
sep_a = min(b for _, b in m["witness"][:6]) - max(x["b"] + 3 * x["se"] for x in m["modes"][:6])
log("MESURE", "(a) exposant d'amplitude par mode, premiers seuls (E311)",
    f"zêta (T̂, b, σ) {zeta_b} ; témoin (T̂, b) {wit_b} ; séparation min témoin − max(zêta + 3σ) = {sep_a:+.4f}",
    "quantifié sur tous les zéros ⟺ RH (compilé : individualAmplitudeRigidity_all_iff ; par zéro : individualAmplitudeRigidity_iff ⟺ β = 1/2) ; "
    "c'est le but lui-même écrit sur l'amplitude ; critère (v) NON satisfait")
log("CLASSÉ", "(a) verdict", "séparant zêta/témoin (critère iii OK), lu sur les premiers (i OK), mais équivalent à RH", "⟺ RH")

# ------------------------------------------------------------ (c) pente d'amplitude imposée (E324, cité)
r = json.load(open(os.path.join(EXP, "E324_ImposedAmplitudeNonCompensation", "results.json")))
tab = r["table"]
zeta_slope = max(abs(t["pente_ratio"]) for t in tab)
wit_slope = min(t["temoin_beta_fen"] - 0.5 for t in tab)
log("MESURE", "(c) pente d'amplitude de la contribution imposée par fenêtres (E324)",
    f"zêta : max |pente du besoin| {zeta_slope:.5f} (compatible avec 0) ; témoin : β_fenêtre − 1/2 ≥ {wit_slope:.4f} (δ = {r['delta']})",
    "besoin constant aux rencontres ⟺ zéro sur la ligne (compilé : need_constant_iff_not_shifted, ConstantNeed ⟺ ligne) ; "
    "loi quantifiée ⟺ RH (meeting_need_law_iff_riemannHypothesis) ; critère (v) NON satisfait")
log("CLASSÉ", "(c) verdict", "séparant zêta/témoin, lu sur les premiers, mais c'est le but (besoin constant = partie réelle un demi)", "⟺ RH")

# ------------------------------------------------------------ (b) résidu d'écart pondéré, poids exacts zêta / témoin, 10^8
s = np.ones(XMAX + 1, dtype=bool); s[:2] = False
for p in range(2, math.isqrt(XMAX) + 1):
    if s[p]:
        s[p * p::p] = False
P = np.flatnonzero(s).astype(np.float64); del s
print(f"crible {len(P)} premiers ≤ 1e8, {time.time()-T0:.0f}s", flush=True)
g = np.diff(P)
p0 = P[:-1]
lp = np.log(p0)
w_zeta = lp                                   # Λ(p) = log p
w_wit = lp * (p0 ** DELTA + p0 ** (-DELTA))   # poids du monde témoin
ALPHAS = (0.5, 0.55, 0.6, 0.7, 0.75, 0.9, 1.0)


def weighted_profile(resid, alphas):
    out = {}
    for al in alphas:
        S = np.cumsum(resid * np.exp(-al * lp))
        dec = {}
        for k in range(3, 8):
            lo, hi = np.searchsorted(p0, 10 ** k), np.searchsorted(p0, 10 ** (k + 1)) - 1
            if hi <= lo or hi >= len(S):
                continue
            dec[k] = float(np.max(np.abs(S[lo:hi] - S[hi])))
        ks = np.array(sorted(dec)); osc = np.array([dec[k] for k in ks])
        slope = float(np.polyfit(ks * math.log(10), np.log(osc), 1)[0])
        out[al] = dict(final=float(S[-1]), max_abs=float(np.max(np.abs(S))), decade_oscillation={str(k): v for k, v in dec.items()},
                       oscillation_exponent=slope, rh_prediction=0.5 - al, witness_prediction=0.5 + DELTA - al)
    return out


RZ = weighted_profile(g - w_zeta, ALPHAS)
RW = weighted_profile(g - w_wit, ALPHAS)
for al in ALPHAS:
    print(f"  α={al}: zêta max|S|={RZ[al]['max_abs']:.3f} exp. oscillation={RZ[al]['oscillation_exponent']:+.3f} (RH {0.5-al:+.2f}) | "
          f"témoin max|S|={RW[al]['max_abs']:.3f} exp. oscillation={RW[al]['oscillation_exponent']:+.3f} (prédit {0.5+DELTA-al:+.2f})", flush=True)
# critère (iii) : le témoin doit violer la loi là où zêta la satisfait ; la frontière mesurée est l'exposant d'oscillation ≈ 0
zeta_bounded = [al for al in ALPHAS if RZ[al]["oscillation_exponent"] < -0.02]
wit_bounded = [al for al in ALPHAS if RW[al]["oscillation_exponent"] < -0.02]
band = sorted(set(zeta_bounded) - set(wit_bounded))
err_z = max(abs(RZ[al]["oscillation_exponent"] - (0.5 - al)) for al in ALPHAS if al < 0.9)
err_w = max(abs(RW[al]["oscillation_exponent"] - (0.5 + DELTA - al)) for al in ALPHAS if al < 0.9)
log("MESURE", "(b) résidu d'écart pondéré p^{−α}, poids exacts, 10^8",
    f"exposant d'oscillation : zêta suit 1/2 − α (écart max {err_z:.3f}, α < 0,9) ; témoin suit 1/2 + δ − α (écart max {err_w:.3f}) ; "
    f"α où zêta est borné et le témoin non (lecture à seuil −0,02) : {band} — ATTENTION : l'exposant du témoin (≈ +0,6 à α = 1/2) n'est pas une oscillation mais la DÉRIVE DU POIDS MOYEN "
    f"(g_n − Λ_W(p_n) a une moyenne ≈ −log p·p^δ) : le monde témoin n'a pas de grammaire d'écarts propre, le critère (iii) n'est pas bien posé pour un résidu d'écart ; "
    f"la seule lecture valide du témoin pour (b) est par le théorème compilé lui-même (la conclusion « tout zéro ≤ α » est fausse dans le témoin pour α < 1/2 + δ)",
    "borné à α ⟹ tout zéro de partie réelle ≤ α (compilé : zero_free_of_weighted_residual, premiers seuls) ; "
    "α = 1/2 ⟺ RH ; pour contredire le gel il faut α < 1 − β_l (le miroir de la rupture), donc une bande sans zéro à l'intérieur de la bande critique")
log("CLASSÉ", "(b) verdict",
    "critères (i) poids exacts OK, (ii) sans soustraction OK, (iii) non testable par la mesure (dérive du poids moyen), satisfait seulement par la conclusion du théorème compilé, (iv) ce n'est pas une borne du reste ni un comptage ; "
    "(v) : pas ⟺ RH pour α fixé > 1/2, MAIS la force nécessaire au but (α < 1 − β_l pour toute rupture) est une bande sans zéro de largeur positive, "
    "hors de tout résultat inconditionnel connu (région sans zéro classique : largeur nulle sur la ligne Re = 1) ; aucun candidat de démonstration",
    "demi-plan sans zéro (E329 : plus petite proposition ouverte) ; non démontré")

# ------------------------------------------------------------ bilan
survivors = []
log("VERDICT", "étape 4 : candidats survivants aux critères (i)–(v)",
    "aucun : (a) et (c) sont le but ; (b) est un demi-plan sans zéro, de force intermédiaire mais sans voie de démonstration dans le dépôt ni dans Mathlib",
    "le chaînon « reconstruction exacte ⟶ contacts du pas sortant figé » reste ouvert ; aucune implication ajoutée au contexte du but :854")
json.dump(dict(xmax=XMAX, delta=DELTA, candidate_a=dict(zeta=zeta_b, witness=wit_b, separation=sep_a),
               candidate_c=dict(zeta_max_slope=zeta_slope, witness_min_excess=wit_slope),
               candidate_b=dict(zeta=RZ, witness=RW, band_zeta_bounded_witness_not=band),
               log=LOG, seconds=time.time() - T0), open(os.path.join(HERE, "e348_results.json"), "w"), indent=1, ensure_ascii=False)
with open(os.path.join(HERE, "e348_output.md"), "w") as f:
    f.write("# E348 — candidats d'inégalité arithmétique (2026-10-20)\n\n")
    for e in LOG:
        f.write(f"- **{e['status']}** {e['test']} — {e['detail']}\n  - force : {e['force']}\n")
    f.write(f"\n{time.time()-T0:.0f} s.\n")
print(f"total {time.time()-T0:.0f}s")
