"""E327 - assemble results.json et README.md (français) à partir de results_route1.json et results_route2.json."""
import json, os, math
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
R1 = json.load(open(os.path.join(HERE, "results_route1.json")))
R2 = json.load(open(os.path.join(HERE, "results_route2.json")))
json.dump({"route1": R1, "route2": R2, "label": "observation numérique (tout nombre) ; premiers seuls ; E327"}, open(os.path.join(HERE, "results.json"), "w"))

def f(x, nd=3):
    if x is None: return "–"
    if isinstance(x, str): return x
    if x != 0 and (abs(x) >= 1e5 or abs(x) < 1e-3): return f"{x:.2e}"
    return f"{x:.{nd}f}"
def table(head, rows):
    s = "| " + " | ".join(head) + " |\n|" + "|".join("---" for _ in head) + "|\n"
    for r in rows: s += "| " + " | ".join(str(c) for c in r) + " |\n"
    return s + "\n"

real = R2["real"]; ctrl = R2["controls"]; dec = real["decades"]
NM = R2["meta"]["NMAX"]; NC = R2["meta"]["NCTRL"]
out = []
w = out.append
w(f"""# E327 — Grammaire quantitative des premiers : prédiction causale et analyse structurelle de la compensation

Toutes les valeurs numériques de ce document sont des **observations numériques** (arrondies : 3 chiffres
significatifs, ou 4 décimales dans les JSON ; une lecture indéterminée à cette précision n'est pas un désaccord).
Aucun zéro de zêta n'est utilisé nulle part : ni lu, ni fabriqué, ni comme référence. Seuls les premiers (et les suites
synthétiques de comparaison étiquetées comme telles) interviennent. Aucun Lean modifié, aucun commit.

## 1. Objectif

Mesurer, sur les premiers seuls, (Route 1) quelle information strictement passée prédit la somme future de résidus
`R_{{a,a+m}}`, et (Route 2) quelles relations exactes entre événements réalisent la compensation des sommes cumulées.
Les deux routes sont séparées dans le code (`e327_route1.py`, `e327_route2.py`) et dans ce rapport.

## 2. Définitions (toutes issues de p_0=2, p_1=3, …)

`g_n = p_(n+1) − p_n` ; `Δ_n = log(p_(n+1)/p_n)` ; `r_n = g_n − log p_n` ; classe `c_n = g_n mod 6` (n ≥ 1 : 0, 2, 4 ; `g_0 = 1` à part) ;
`R_(a,b) = Σ_(a≤n<b) r_n` ; `E_m = R_(0,m) + 2 − log p_m = p_m − θ(p_m)`.
Plage atteinte : **primes ≤ 10^9** ({R2['meta']['n_primes']} premiers ; crible segmenté numpy 12 s ; route 1 ≈ 154 s ; route 2 ≈ 140 s ; la cible 1e9 tient dans le budget, on n'a pas replié sur 1e8).
Contrôles construits sur **≤ {NC:.0e}** (5,76·10^6 premiers) et comparés aux décades 10^3…10^7 des vrais premiers.
Décade k = indices n tels que `p_n ∈ [10^k, 10^(k+1))`.

### Vérifications d'identités et de cohérence (PASS/FAIL)
""")
w(table(["contrôle", "résultat", "détail"], [[c["check"], "PASS" if c["pass"] else "FAIL", json.dumps(c["detail"], ensure_ascii=False) if not isinstance(c["detail"], str) else c["detail"]] for c in R2["checks"]]))
w(f"Bilan route 2 : {R2['n_pass']} PASS, {R2['n_fail']} FAIL. Seuil des identités : erreur relative < 1e-9 (1e-6 pour les identités par blocs sur préfixes cumulés en double précision).\n\n")

# ---------------- Route 1 ----------------
w("""## 3. ROUTE 1 — prédiction causale (aucune fuite)

**Protocole.** Prédire `R_(a,a+m)` avec les seules informations d'indices < a (les gaps `g_(a-1), g_(a-2), …` sont connus ; `g_a` est futur ; donner `g_a` serait tautologique et n'est jamais fait).
Ajustement : fenêtres de départ avec `p_a ∈ [2·10^5, 10^7[` ; test : fenêtres **non chevauchantes** avec `p_a ≥ 10^8` (échelles jamais vues, ≈ 3·10^5 fenêtres par m) ; la bande 10^7–10^8 est évaluée mais non utilisée.
Normalisation (explicite) : cible `y/log p_a` ; variables passées divisées par `log p_a` (résidus de fenêtre : par `log p_a·√w` ; `R_(0,a)` : par `√p_a`) ; **les erreurs sont rapportées en unités brutes**. Prédicteur naïf = moyenne d'ajustement de la cible.
Niveaux : **L1** moyennes conditionnelles du mot des K dernières classes (K=1,2,3) ; **L2** table des mots de longueur 6 (ordre des classes) + fréquences de classes et `#AB−#BA` sur les 36 derniers gaps (moindres carrés sur le résidu de la table) ;
**L3** L2 + 12 derniers gaps exacts (`g/log p − 1`), `log p_a`, sommes de résidus passés `R_(a-w,a)` pour w=12,36,100,1000,10000, `R_(0,a)/√p_a` ;
**L4** L3 + deux prédicteurs linéaires bâtis sur `C(h)` et `K_ab(h)` **estimés sur la fenêtre d'ajustement seulement** (lags 1..100 sur 200 ; version regroupée et version résolue par classe du passé ; les prévisions de lags simples sont combinées par moindres carrés, donc la combinaison compense leur recouvrement).
Un niveau n'est évalué que si le nombre de fenêtres d'ajustement indépendantes (≈ plage/m) ≥ 20 × nombre de paramètres ; sinon « – » (non faisable). **m = 10^6 : non faisable** (la plage d'ajustement < 10^7 ne contient que 6,5·10^5 premiers).
`m = 1` = erreur ponctuelle sur `r_a` (comparaison avec la ronde 8 seulement).

Tableau : rapport RMSE(niveau)/RMSE(naïf) sur les fenêtres de TEST (p_a ≥ 1e8) ; entre parenthèses, RMSE brut. Dernière colonne : RMSE du naïf et exposant de croissance (pente log RMSE contre log p_a sur les trois bandes de test).
""")
rows = []
levs = ["L1_K1", "L1_K2", "L1_K3", "L2", "L3", "L4"]
for m, e in R1["windows"].items():
    s = e["summary_test"]
    if s.get("naive") is None:
        rows.append([m] + ["non faisable"] * 6 + ["–"]); continue
    row = [m]
    for l in levs:
        row.append("–" if s[l] is None else f"{f(s[l]['ratio_to_naive'],4)} ({f(s[l]['rmse_test'],2)})")
    row.append(f"{f(s['naive']['rmse_test'],2)} ; α={f(s['naive']['exponent_test'],3)}")
    rows.append(row)
w(table(["m", "L1 K=1", "L1 K=2", "L1 K=3", "L2", "L3", "L4", "naïf : RMSE ; exposant test"], rows))
w("Exposants de croissance de l'erreur (pente de log RMSE en log p_a), par niveau, bandes de test (puis toutes bandes évaluées, entre crochets) :\n\n")
rows = []
for m, e in R1["windows"].items():
    s = e["summary_test"]
    if s.get("naive") is None: continue
    rows.append([m] + [("–" if s[l] is None else f"{f(s[l]['exponent_test'],3)} [{f(s[l]['exponent_all_bins'],3)}]") for l in ["naive"] + levs])
w(table(["m", "naïf", "L1 K=1", "L1 K=2", "L1 K=3", "L2", "L3", "L4"], rows))
w("Rapport au naïf par rôle d'échelle (pool des SSE ; fit = en échantillon, test = hors échelle), m=1,12,36 :\n\n")
rows = []
for m in ("1", "12", "36"):
    e = R1["windows"][m]
    for role in ("fit", "inter", "test"):
        bs = [b for b in e["bins"] if b["role"].startswith(role)]
        if not bs: continue
        row = [m, role]
        for l in levs:
            num = sum(b[l]["sse"] for b in bs); den = sum(b["naive"]["sse"] for b in bs)
            row.append(f(math.sqrt(num / den), 4))
        rows.append(row)
w(table(["m", "rôle", "L1 K=1", "L1 K=2", "L1 K=3", "L2", "L3", "L4"], rows))
m1 = R1["windows"]["1"]["summary_test"]; m12 = R1["windows"]["12"]["summary_test"]
w(f"""Lecture (observation numérique) : l'erreur ponctuelle du naïf est {f(m1['naive']['rmse_test'],2)} (≈ log p) ; aucun niveau ne la réduit de plus de {f((1-min(v['ratio_to_naive'] for k,v in m1.items() if v))*100,2)} % ; sur `m=12` le meilleur ratio est {f(min(v['ratio_to_naive'] for k,v in m12.items() if v),4)}. Le gain éventuel de L3 est de l'ordre de 10^-3 et n'est pas stable d'un m à l'autre (L2, avec 733 paramètres, est parfois plus mauvais que le naïf hors échelle). Les exposants des niveaux coïncident avec celui du naïf à 10^-3 près.

""")

# ---------------- Route 2 ----------------
w("## 4. ROUTE 2 — analyse structurelle exacte (rétrospective, tous les gaps observés)\n\n### 4.1 Amplitude de r_n par décade (observation numérique)\n\n")
rows = [[k, d["n"], f(d["r"]["mean"]), f(d["r"]["std"]), f(d["r"]["std_over_logp"]), f(d["r"]["skew"]), f(d["r"]["kurt"]), " / ".join(f(v, 1) for v in d["r"]["q"])] for k, d in dec.items()]
w(table(["décade 10^k", "n", "moyenne r", "écart-type r", "écart-type r/log p", "asymétrie", "kurtosis", "quantiles 1/5/50/95/99 %"], rows))
w("Transport entre décades (distance de Kolmogorov–Smirnov de `r/log p`, normalisation par log p explicite, sous-échantillon 4·10^5) : " + ", ".join(f"{k}: {f(v)}" for k, v in real["KS_r_over_logp_consecutive_decades"].items()) + ".\n\n")

w("### 4.2 Décomposition exacte (Σr)² = Σr² + 2Σ_{i<j} r_i r_j sur des blocs consécutifs de taille m\n\n")
w("`part croisée` = Σ_blocs(termes croisés)/Σ_blocs(S²) (négative = compensation) ; `VR` = Var(S_bloc)/(m·Var(r)) ; `fr>0` = fraction de blocs à terme croisé positif ; contributions positives et négatives rapportées séparément : moyenne par bloc de `2Σ_{i<j}(r_i r_j)^+` et `2Σ_{i<j}(r_i r_j)^−` (formule exacte par sommes de parties positives/négatives, sans matrice).\n\n")
for m in ("12", "36", "1000", "10000"):
    rows = []
    for k, d in dec.items():
        b = d["blocks"].get(m)
        if not b: continue
        rows.append([k, b["nb"], f(b["VR_centered"]), f(b["share_cross"]), f(b["frac_blocks_cross_pos"]), f(b["pairs_pos_mean"], 1), f(b["pairs_neg_mean"], 1), " / ".join(f(v, 0) for v in b["cross_q"])])
    w(f"**m = {m}**\n\n")
    w(table(["décade", "blocs", "VR", "part croisée", "fr>0", "contrib. positive/bloc", "contrib. négative/bloc", "croisé q1/5/50/95/99 %"], rows))
# échelle
w("Mise à l'échelle avec x (pente de log|moyenne du terme croisé par bloc| contre log10 de la décade) :\n\n")
rows = []
for m in ("12", "36", "1000", "10000"):
    ks = [k for k in dec if m in dec[k]["blocks"]]
    if len(ks) < 3: continue
    xs = np.array([int(k) for k in ks], float)
    ys = np.array([math.log10(abs(dec[k]["blocks"][m]["cross_mean"])) for k in ks])
    rows.append([m, f(np.polyfit(xs, ys, 1)[0], 3), "décades " + ",".join(ks)])
w(table(["m", "pente par décade (log10 |croisé moyen|)", "support"], rows))

w("### 4.3 Fenêtres consécutives : R_(a,c)² = R_(a,b)² + R_(b,c)² + 2 R_(a,b)R_(b,c)\n\n")
rows = []
for k, d in dec.items():
    for m in ("12", "36", "1000", "10000"):
        b = d["blocks"].get(m)
        if b: rows.append([k, m, f(b["consec_corr"]), f(b["consec_frac_pos"]), f(b["consec_prod_over_S2"])])
w(table(["décade", "m", "corrélation S_b,S_(b+1)", "fr. produit > 0", "moyenne produit / moyenne S²"], rows))

w("### 4.4 Sommes de classes S_d(m)=Σ_(n<m, c_n=d) r_n et modes T,B,O\n\n`T=S0+S2+S4`, `B=2S0−S2−S4`, `O=S2−S4` ; identité `S0²+S2²+S4² = T²/3+B²/6+O²/2` vérifiée (PASS ci-dessus).\n\nValeurs cumulées (depuis n=1) :\n\n")
rows = [[k, f(v["S0"], 1), f(v["S2"], 1), f(v["S4"], 1), f(v["T"], 1), f(v["B"], 1), f(v["O"], 1), f(v["share_T"], 3), f(v["share_B"], 3), f(v["share_O"], 3)] for k, v in real["modes_cumulative"].items()]
w(table(["m", "S0", "S2", "S4", "T", "B", "O", "T²/3 part", "B²/6 part", "O²/2 part"], rows))
w("Corrélations empiriques des incréments (blocs de M indices, par décade) — statistique seulement :\n\n")
rows = []
for k, d in dec.items():
    for M, v in d["modes"].items():
        rows.append([k, M, v["nb"], f(v["corr_TB"]), f(v["corr_TO"]), f(v["corr_BO"]), f(v["std_T"], 1), f(v["std_B"], 1), f(v["std_O"], 1)])
w(table(["décade", "M", "blocs", "corr(ΔT,ΔB)", "corr(ΔT,ΔO)", "corr(ΔB,ΔO)", "σ(ΔT)", "σ(ΔB)", "σ(ΔO)"], rows))

w("### 4.5 Autocorrélations C(h) (r centré par la moyenne de la décade) et K_ab(h)\n\n`C(h)/C(0)` pour h=1,2,3,5,10, et `Σ_(h≤200) C(h)/C(0)` (échantillon : au plus 4·10^6 indices de la décade pour la somme du tableau ; au plus 2·10^7 pour le vecteur complet dans le JSON).\n\n")
rows = [[k] + [f(d["C_h1_10"][h - 1], 4) for h in (1, 2, 3, 5, 10)] + [f(d["C_sum_1_200_over_C0"], 3)] for k, d in dec.items()]
w(table(["décade", "h=1", "h=2", "h=3", "h=5", "h=10", "Σ h≤200"], rows))
w("`K_ab(h)` (classes 0,2,4 ; version centrée par la classe ; moyenne sur toutes les paires, donc Σ_ab K_ab = C) — h=1, décade 10^7 puis 10^8 :\n\n")
for k in ("7", "8"):
    if k in dec:
        v = dec[k]["K_cls_h1_10"]
        rows = [[f"c_j={a}"] + [f(v[f"{a}{b}"][0], 4) for b in (0, 2, 4)] for a in (0, 2, 4)]
        w(f"décade 10^{k}\n\n" + table(["", "c_(j+1)=0", "c_(j+1)=2", "c_(j+1)=4"], rows))
        v = dec[k]["K_raw_h1_10"]
        rows = [[f"c_j={a}"] + [f(v[f"{a}{b}"][0], 3) for b in (0, 2, 4)] for a in (0, 2, 4)]
        w(f"(même décade, version NON centrée)\n\n" + table(["", "c_(j+1)=0", "c_(j+1)=2", "c_(j+1)=4"], rows))
w("Dérive de `K_ab(1)` (version centrée par la classe) par décade :\n\n")
rows = [[k] + [f(d["K_cls_h1_10"][f"{a}{b}"][0], 4) for a in (0, 2, 4) for b in (0, 2, 4)] for k, d in dec.items()]
w(table(["décade"] + [f"K_{a}{b}(1)" for a in (0, 2, 4) for b in (0, 2, 4)], rows))

w("### 4.6 La fréquence comme variable explicite — trois notions distinctes, jamais converties\n\n#### (F1) Fréquence d'occurrence (gaps / classes / mots)\n\n")
rows = [[k] + [f(x, 4) for x in d["F1"]["classes"]] + [f(d["F1"]["gap_mean"], 2)] for k, d in dec.items()]
w(table(["décade", "P(classe 0)", "P(classe 2)", "P(classe 4)", "gap moyen"], rows))
w("Mots de longueur 2 (classes 0,2,4 ; ordre lexicographique 00,02,04,20,22,24,40,42,44) :\n\n")
rows = [[k] + [f(x, 4) for x in d["F1"]["words2"]] for k, d in dec.items()]
w(table(["décade"] + ["00", "02", "04", "20", "22", "24", "40", "42", "44"], rows))
ks = list(dec)
def tv(a, b): return 0.5 * float(np.sum(np.abs(np.array(a) - np.array(b))))
rows = []
for k1, k2 in zip(ks[:-1], ks[1:]):
    rows.append([f"{k1}→{k2}"] + [f(tv(dec[k1]["F1"][key], dec[k2]["F1"][key]), 4) for key in ("classes", "words2", "words3", "words4")])
w("Dérive d'une décade à la suivante (distance en variation totale) des distributions de classes et de mots de longueur 2, 3, 4 :\n\n" + table(["décades", "classes", "mots 2", "mots 3", "mots 4"], rows))
nz = {L: int(sum(1 for v in dec[ks[-1]]["F1"][f"words{L}"] if v > 0)) for L in (2, 3, 4)}
w(f"Mots effectivement présents dans la dernière décade : longueur 2 : {nz[2]}/9, longueur 3 : {nz[3]}/27, longueur 4 : {nz[4]}/81 (observation numérique).\n\n")

sp = R2["F2_F3"]
w(f"#### (F2) Fréquences spectrales de la fluctuation E(x)=x−θ(x) dans u=log x\n\n`z(u)=E(e^u)/e^(u/2)`, θ calculé **exactement** sur une grille uniforme `du={sp['du']}` ({sp['N_points']} points, u ∈ [{f(sp['u_range'][0],2)}, {f(sp['u_range'][1],2)}]), fenêtre de Hann, remplissage nul ×2^17 ; résolution nominale 2π/largeur = {f(sp['full_range']['resolution_2pi_over_width'],3)}. Pics (positions mesurées, en radians par unité de u) :\n\n")
rows = [[i + 1, f(p["omega"], 3), f(p["power_share"] * 100, 3) + " %"] for i, p in enumerate(sp["full_range"]["peaks"])]
w(table(["rang", "ω mesuré", "part de la puissance"], rows))
rows = []
for name, v in sp["subranges"].items():
    rows.append([name] + [f(p["omega"], 2) for p in v["peaks"][:6]])
w("Positions des 6 premiers pics par sous-plage (stabilité des positions) :\n\n" + table(["plage x", "ω1", "ω2", "ω3", "ω4", "ω5", "ω6"], rows))
w("(Remarque neutre : les positions mesurées sont des nombres ; aucune identification n'est faite dans ce rapport.)\n\n")
w("#### (F3) Phase en variable logarithmique des pics détectés\n\nAjustement conjoint `z ≈ c + Σ_j A_j cos(ω_j u − φ_j)` par décade (ω_j = pics ci-dessus séparés de > 2 ; phase absolue en u, non recalée) ; φ en radians ∈ ]−π,π], A = amplitude.\n\n")
oms = sp["phase_peaks_omegas"]
rows = []
for r_ in sp["phases_per_decade"]:
    rows.append([f"10^{r_['x_range_log10'][0]:.0f}–10^{r_['x_range_log10'][1]:.0f}"] + [f"{f(p['phase'],2)} / {f(p['amp'],3)}" for p in r_["peaks"]])
w(table(["décade"] + [f"ω={f(o,2)} (φ/A)" for o in oms], rows))
w("Écart-type circulaire de la phase entre décades (10^4 et au-delà ; décade 10^3 exclue) : " + ", ".join(f"ω={f(o,2)}: {f(s,3)} rad" for o, s in zip(oms, sp["phase_circ_std_per_peak"])) + " ; coefficient de variation de l'amplitude : " + ", ".join(f(s, 3) for s in sp["amp_cv_per_peak"]) + ".\n\n")

w("### 4.7 Amplitude de E(x) (aux premiers) par décade\n\n")
rows = [[k, f(d["E"]["rms_E"], 1), f(d["E"]["mean_E_over_sqrtx"], 3), " / ".join(f(v, 3) for v in d["E"]["absE_sqrt_q"]), f(d["E"]["absE_sqrt_max"], 3), f(d["E"]["absE_sqrt_log2_q99"], 4), f(d["E"]["absE_sqrt_log2_max"], 4)] for k, d in dec.items()]
w(table(["décade", "rms E", "moyenne E/√x", "|E|/√x médiane / q99", "max |E|/√x", "q99 |E|/(√x log²x)", "max |E|/(√x log²x)"], rows))
w(f"Exposant de croissance de rms(E) en x sur les décades : **{f(real['rmsE_growth_exponent'],3)}** (observation numérique, plage finie). Amplitudes des sommes de fenêtre `|S|` (médiane / q95 / q99), m=36 et m=1000 :\n\n")
rows = [[k] + [" / ".join(f(v, 1) for v in d["blocks"][m]["absS_q"]) for m in ("36", "1000") if m in d["blocks"]] for k, d in dec.items()]
w(table(["décade", "m=36", "m=1000"], rows))

# ---------------- Contrôles ----------------
w(f"""## 5. CONTRÔLES — « suites synthétiques de comparaison » (pas des suites de premiers alternatives)

Construites sur les primes ≤ {NC:.0e}, mêmes fonctions d'analyse que pour les vrais premiers.
(a) permutation des résidus `r_n` au sein de chaque classe **et** de chaque décade (la décade est ajoutée pour ne pas mélanger les échelles) ; **positions non recalculées** (donc `E'_m = R'_(0,m)+2−log p_m` n'est plus `p_m−θ`) ;
(b) permutation des gaps par classe **globale** (mélange les échelles ; positions `p'_n = 2 + gaps cumulés` et `r'_n` recalculés) ; (b') variante locale ajoutée : au sein de tranches de 10^6 indices ;
(c) permutation de blocs de 10, 10^3, 10^5 gaps consécutifs au sein de tranches de ≈ 2·10^6 gaps (positions recalculées) ;
(d) Cramér : impairs >2 avec probabilité 2/log n (densité 1/log n). **L'énoncé littéral « 1/log n sur les impairs » donne une densité moitié (E ~ x/2, dégénéré) : conservé sous le nom `d_cramer_litteral` à titre de contrôle de ce piège** ; (d') Cramér contraint mod 6 : n ≡ ±1 (6), probabilité 3/log n, avec 2 et 3 présents.
Une décade n'est comparable que décade pour décade (même intervalle de `p_n` dans la suite concernée) ; les normalisations sont celles de la route 2 (aucune autre).

Variance-ratio `VR(m)` (VR=1 : aucune compensation ; <1 : compensation) aux décades 10^5 et 10^7 :
""")
names = list(ctrl)
def cell(c, k, m): 
    d = c["decades"].get(k)
    return f(d["blocks"][m]["VR_centered"]) if d and m in d["blocks"] else "–"
for k in ("5", "7"):
    rows = []
    for nm in names:
        c = ctrl[nm]
        rows.append([nm] + [cell(c, k, m) for m in ("12", "36", "1000", "10000")])
    rows.insert(1, ["(référence : vrais premiers, route 2)"] + [cell(real, k, m) for m in ("12", "36", "1000", "10000")])
    w(f"\n**décade 10^{k}**\n\n" + table(["suite", "VR m=12", "VR m=36", "VR m=1000", "VR m=10000"], rows))
w("Autres mesures par suite, décade 10^7 (corrélation de fenêtres consécutives m=1000 ; Σ_(h≤200)C(h)/C(0) ; rms(E)/√x ; max|E|/(√x log²x) ; exposant de croissance de rms(E)) :\n\n")
rows = []
for nm in names:
    c = ctrl[nm]; d = c["decades"].get("7")
    if not d: continue
    rows.append([nm, f(d["blocks"]["1000"]["consec_corr"]), f(d["C_sum_1_200_over_C0"]), f(d["E"]["rms_E"] / math.sqrt(d["E"]["mean_x"]), 3), f(d["E"]["absE_sqrt_log2_max"], 4), f(c.get("rmsE_growth_exponent"), 3)])
d = dec["7"]
rows.insert(1, ["(vrais premiers, route 2)", f(d["blocks"]["1000"]["consec_corr"]), f(d["C_sum_1_200_over_C0"]), f(d["E"]["rms_E"] / math.sqrt(d["E"]["mean_x"]), 3), f(d["E"]["absE_sqrt_log2_max"], 4), f(real["rmsE_growth_exponent"], 3)])
w(table(["suite", "corr. fenêtres consécutives", "Σ C(h)/C(0)", "rms E/√x", "max |E|/(√x log²x)", "exposant rms E (décades 3..7)"], rows))
w("Part croisée Σcroisé/ΣS² (m=1000) par suite, décade 10^7 : " + "; ".join(f"{nm}: {f(ctrl[nm]['decades']['7']['blocks']['1000']['share_cross'])}" for nm in names if '7' in ctrl[nm]['decades']) + ".\n\n")

# ---------------- séparation ----------------
w("## 6. Ce qui porte la compensation (observé)\n\n")
rv = {m: real["decades"]["7"]["blocks"][m]["VR_centered"] for m in ("12", "1000", "10000")}
crit = []
for nm in names:
    if nm.startswith("reel"): continue
    d = ctrl[nm]["decades"]["7"]["blocks"]
    rat = {m: d[m]["VR_centered"] / rv[m] for m in ("12", "1000", "10000")}
    sep = {m: (rat[m] > 1.25 or rat[m] < 0.8) for m in rat}
    crit.append((nm, rat, sep))
rows = [[nm] + [f(rat[m], 2) + (" (séparé)" if sep[m] else " (non séparé)") for m in ("12", "1000", "10000")] for nm, rat, sep in crit]
w("Critère de séparation (convention de ce rapport, observation) : rapport `VR_contrôle/VR_réel` hors de [0,8 ; 1,25], décade 10^7.\n\n" + table(["suite synthétique", "m=12", "m=1000", "m=10000"], rows))
big=[v['ratio_to_naive'] for m in ('1000','10000') for v in R1['windows'][m]['summary_test'].values() if v and v['ratio_to_naive']!=1.0]
rmin,rmax=(min(big),max(big)) if big else (1,1)
best1 = min(min(v["ratio_to_naive"] for v in R1["windows"][m]["summary_test"].values() if v) for m in ("1", "12", "24", "36"))
w(f"""**Route 1 (information passée).** Aucun des niveaux L1 à L4 ne sépare du prédicteur naïf sur les sommes futures : le meilleur rapport RMSE/naïf sur les fenêtres de test (m ≤ 36) est {f(best1,4)} (m ≥ 1000, niveaux évaluables : rapports entre {f(rmin,4)} et {f(rmax,4)}). La grammaire mod 6, l'ordre des classes, les gaps exacts passés, les résidus cumulés passés et les statistiques de corrélation estimées à petite échelle ne prédisent pas la somme future ; l'erreur du naïf croît avec le même exposant que celui des niveaux. En ce sens (observation numérique, plage finie) **aucun niveau d'information passée n'est observé comme porteur de la compensation des sommes cumulées**.

**Route 2 (structure exacte).** La compensation est observée (VR < 1, parts croisées négatives, fenêtres consécutives anticorrélées, Σ_(h≤200) C(h)/C(0) < 0, décade après décade, avec VR(m=1000) croissant de {f(dec['5']['blocks']['1000']['VR_centered'])} (10^5) à {f(dec['8']['blocks']['1000']['VR_centered'])} (10^8)) et chaque suite synthétique la détruit ou la déforme. Ordre d'après le tableau : la suite (a), qui conserve les positions, les classes et la suite des classes mais échange les valeurs des résidus au sein d'une classe, ramène déjà VR à ≈ 1 : la compensation n'est pas portée par la grammaire des classes, ni par les amplitudes marginales de r (conservées en (a)), mais par la relation exacte entre résidus voisins, c'est-à-dire entre gaps consécutifs et positions (r_n = g_n − log p_n avec p_n somme exacte des gaps, Σ r = p_m − θ(p_m) + …). Les permutations de gaps avec positions recalculées (b), (b'), (c) donnent VR > 1 (sur-dispersion) : l'ordre des gaps compte et les échelles se mélangent. Le Cramér contraint mod 6 a VR(m=1000) = {f(ctrl['d_cramer_mod6']['decades']['7']['blocks']['1000']['VR_centered'],3)} (décade 10^7 ; {f(ctrl['d_cramer_mod6']['decades']['5']['blocks']['1000']['VR_centered'],3)} en 10^5) tandis que les vrais premiers ont {f(rv['1000'])} (10^7) : la contrainte mod 6 seule (grammaire des classes) ne produit pas la compensation observée. Aux petites fenêtres (m ≤ 36) aucune suite ne franchit le critère de séparation (rapports 1,0–1,2) : la séparation sur les sommes cumulées apparaît à partir de m ≈ 10^3 et croît avec m. (Lecture interprétative, non démontrée.)

**Limites explicites.** (i) Plage finie, primes ≤ 10^9 ; la route 2 ne mesure rien au-delà et les contrôles sont limités à ≤ 10^8. (ii) Les modèles de Cramér satisfont eux aussi la borne critique en √x (à facteurs logarithmiques près) sur la plage mesurée : l'exposant de rms(E) et max|E|/(√x log²x) n'y sont pas des séparateurs ; ce qui sépare est VR / la corrélation de fenêtres, pas l'exposant. (iii) Aucune mesure ne démontre une borne uniforme ; les exposants affichés sont des pentes sur ≤ 6 décades, le facteur logarithmique n'est pas séparable d'un exposant à cette plage. (iv) Les statistiques C(h) et K_ab sont estimées sur ≤ 4·10^6 (ou 2·10^7) indices de chaque décade ; les petites décades (10^3, 10^4) ont peu de blocs de grande taille. (v) Ajustements L1–L4 : linéaires/par moyennes conditionnelles, avec l'optimisme possible des statistiques L4 calculées sur la même plage d'ajustement ; l'absence de gain n'exclut pas un prédicteur non linéaire plus riche. (vi) Le spectre de E(x) est mesuré par pics de périodogramme à résolution ≈ {f(sp['full_range']['resolution_2pi_over_width'],2)} ; ses positions sont des nombres mesurés, sans interprétation. (vii) Rien ici n'est une démonstration de quoi que ce soit : tout est observation numérique.

## 7. Fichiers

`e327_common.py` (crible segmenté, définitions) ; `e327_route1.py` (route 1) ; `e327_route2.py` (route 2, contrôles, spectre) ; `e327_controls.py` (suites synthétiques) ; `e327_report.py` (ce rapport) ;
`results_route1.json`, `results_route2.json`, `results.json` (fusion) ; `route2.log` ; aucune figure (matplotlib absent de l'environnement ; les figures sont facultatives).
Commandes : `venv/bin/python e327_route1.py 1e9` ; `venv/bin/python e327_route2.py 1e9 1e8` ; `venv/bin/python e327_report.py`.
""")
open(os.path.join(HERE, "README.md"), "w").write("".join(out))
print("README écrit", sum(len(x) for x in out))
