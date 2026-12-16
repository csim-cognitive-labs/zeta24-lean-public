#!/usr/bin/env python3
"""
Attaque 4/6 Zeta24 Tours: FrequencyCap / zeroMult / selection des porteurs.

Question: les caps de frequence (comptage Riemann-von Mangoldt, zeroMult
borne par le comptage en fenetre unite) peuvent-ils borner la selection des
porteurs assez fort pour (a) certifier le plafond RMS a l'echelle du gap
mesure/identifie 0.004145, ou (b) borner la somme des autres Tours au meme
raccord a l'echelle de l'exces d'une paire OFF beta=0.4 ?

Conventions reprises des audits locaux (carrier_selection.py,
tower_wrap_caps_audit.md, towers_real_axis_attack.md):
  poids d'une Tour (paire) w_i = 2/(1/4+gamma_i^2), variance totale
  identifiee (si zeros sur la ligne) 0.046201, RMS 0.214944,
  RMS mesure 0.210799, gap 0.004145.
  contributions au raccord (a,p,b): c_i = 2 Re J(1/2+i gamma_i; a,p,b),
  J(rho) = [((b-p)a^rho+(p-a)b^rho)/(b-a) - p^rho] / (rho(rho-1)).

Modeles testes, du plus faible au plus fort pour FrequencyCap:
  1. cap par zero: m_i dans [1,M] (porteur nomme) ou [0,M] (non nomme);
  2. budget par fenetre unite: somme des m_i dans [T,T+1] <= compte
     baseline + E, adversaire alloue l'extra au plus gros poids / au
     signe favorable au raccord; variantes E=0 (compte exact), 1, 2,
     ceil(a log T + b) scenarios (constantes NON revendiquees: celles de
     FrequencyCap.lean sont existentielles non explicites d'apres l'audit);
  3. compte exact par fenetre mais porteurs non nommes (allocation libre
     dans la fenetre);
  4. suppression/doublement premieres Tours et queue, Bernoulli, Poisson;
  5. cap de densite pour la queue (integrale), invariance beta.

Aucun push, aucune claim RH. Les gamma sont les hauteurs calculees
(mpmath zetazero), utilisees comme famille de porteurs modele.
"""
import json, math, os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
rng = np.random.default_rng(20261216)

TOTAL_VAR = 0.046201
IDENT_RMS = math.sqrt(TOTAL_VAR)          # 0.214944...
MEAS_RMS = 0.21079927085245392
GAP = IDENT_RMS - MEAS_RMS                # 0.004145...
N = 200  # exactes; au-dela: modele synthetique comptage (voir plus bas)

# ---------------------------------------------------------------- gammas
cache = os.path.join(HERE, "gammas_200.json")
if os.path.exists(cache):
    gam = np.array(json.load(open(cache)), dtype=float)
    assert len(gam) >= N
    gam = gam[:N]
else:
    import mpmath as mp
    mp.mp.dps = 15
    gam = np.array([float(mp.im(mp.zetazero(n))) for n in range(1, N + 1)])
    json.dump(gam.tolist(), open(cache, "w"))

w = 2.0 / (0.25 + gam**2)
tail_var_N = TOTAL_VAR - float(w.sum())   # queue au-dela de N, identifiee

def rms_of_var(v):
    return math.sqrt(max(v, 0.0))

out = {
    "conventions": {
        "total_var_identified": TOTAL_VAR, "identified_rms": IDENT_RMS,
        "measured_rms": MEAS_RMS, "gap": GAP, "N_towers": N,
        "gamma_1": float(gam[0]), "gamma_N": float(gam[-1]),
        "tail_var_beyond_N": tail_var_N,
    }
}

# ------------------------------------------------- A. concentration/queue
conc = {}
cum = np.cumsum(w)
for k in [1, 2, 3, 5, 10, 25, 50, 100, 200]:
    conc[f"top{k}"] = {
        "var_share_of_identified": float(cum[k-1] / TOTAL_VAR),
        "rms_family": rms_of_var(float(cum[k-1])),
        "tail_var_beyond": float(TOTAL_VAR - cum[k-1]),
        "tail_rms_beyond": rms_of_var(float(TOTAL_VAR - cum[k-1])),
        "tail_share_beyond": float((TOTAL_VAR - cum[k-1]) / TOTAL_VAR),
        "gamma_k": float(gam[k-1]),
    }
# porteurs effectifs (participation), convention audit: sur la famille finie
for k in [50, 200]:
    wk = w[:k]
    conc[f"eff_carriers_first{k}"] = float(wk.sum()**2 / (wk**2).sum())
# Gini des poids (famille 200, queue exclue: borne basse de concentration)
ws = np.sort(w)
conc["gini_weights_first200"] = float(
    (2 * np.sum((np.arange(1, N+1)) * ws)) / (N * ws.sum()) - (N+1)/N)
# queue asymptotique: var_beyond(T) ~ (1/pi)(log(T/2pi)+1)/T
tail_fit = {}
for k in [50, 100, 200]:
    T = float(gam[k-1]); tv = float(TOTAL_VAR - cum[k-1])
    pred = (math.log(T/(2*math.pi)) + 1) / (math.pi * T)
    tail_fit[f"beyond{k}"] = {"T": T, "tail_var": tv, "asymp_pred": pred,
                              "ratio_actual_over_pred": tv/pred}
conc["tail_asymptotic_fit"] = tail_fit
out["concentration"] = conc

# ------------------------------------------------- B. frequence observee
gaps = np.diff(gam)
win = np.floor(gam).astype(int)
counts = {}
for t in win:
    counts[int(t)] = counts.get(int(t), 0) + 1
cnt_vals = np.array(list(counts.values()), dtype=float)
freq = {
    "min_gap_first200": float(gaps.min()),
    "min_gap_at_rank": int(gaps.argmin() + 1),
    "mean_gap_first200": float(gaps.mean()),
    "max_count_unit_window": int(cnt_vals.max()),
    "mean_count_occupied_window": float(cnt_vals.mean()),
    "windows_with_1": int((cnt_vals == 1).sum()),
    "windows_with_ge3": int((cnt_vals >= 3).sum()),
    "first_window_gamma": [float(gam[0])],
    "density_main_term_at_gamma1": math.log(gam[0]/(2*math.pi))/(2*math.pi),
    "density_main_term_at_gamma200": math.log(gam[199]/(2*math.pi))/(2*math.pi),
    "density_main_term_at_gamma50": math.log(gam[49]/(2*math.pi))/(2*math.pi),
}
out["frequency_observed"] = freq

# ------------------------------------------------- C. raccords
def J(rho, a, p, b):
    C = ((b-p)*a**rho + (p-a)*b**rho)/(b-a) - p**rho
    return C/(rho*(rho-1))

def excess_rms(beta, tr):
    a, p, b = tr
    Ts = np.linspace(14, 2000, 20000)
    E = (-2*np.real(J(beta+1j*Ts, a, p, b) + J((1-beta)-1j*Ts, a, p, b))
         + 4*np.real(J(.5+1j*Ts, a, p, b)))
    return float(np.sqrt((E**2).mean()))

TRIPLES = [(97, 101, 103), (541, 547, 557), (1009, 1013, 1019), (4999, 5003, 5009)]
racc = {}
Cmat = {}
for tr in TRIPLES:
    a, p, b = tr
    c = 2*np.real(J(.5+1j*gam, a, p, b))
    Cmat[p] = c
    row = {"triple": list(tr)}
    for K in [200]:
        ck = c[:K]
        row[f"K{K}"] = {
            "sum_m1": float(ck.sum()),
            "sum_abs": float(np.abs(ck).sum()),
            "pos_sum": float(ck[ck > 0].sum()),
            "neg_sum": float(ck[ck < 0].sum()),
            "rms_others": float(np.sqrt((ck**2).sum())),
            "max_abs_c": float(np.abs(ck).max()),
            # intervalles somme selon cap par zero
            "interval_m_0_1": [float(ck[ck < 0].sum()), float(ck[ck > 0].sum())],
            "interval_m_1_2": [float(ck.sum() + ck[ck < 0].sum()),
                               float(ck.sum() + ck[ck > 0].sum())],
            "width_m_0_1": float(np.abs(ck).sum()),
            "width_m_1_2": float(np.abs(ck).sum()),
        }
    for beta in [0.49, 0.4, 0.3]:
        row[f"off_excess_rms_beta{beta}"] = excess_rms(beta, tr)
    row["width_m01_K200_over_2x_off_beta04"] = (
        row["K200"]["width_m_0_1"] / (2*row["off_excess_rms_beta0.4"]))
    racc[str(p)] = row
out["raccords"] = racc

# --------------------------------------- D. cap par zero, RMS min/max
# queue: scalee par le meme M constant (scenario), ou par M(gamma_N) en
# borne basse du max pour M croissant.
cap_zero = {}
for M in [1, 2, 3, 5]:
    cap_zero[f"M{M}_named_1_to_M"] = {
        "rms_min": IDENT_RMS,
        "rms_max": rms_of_var(M*TOTAL_VAR),
        "rms_max_over_identified_plus_gap": rms_of_var(M*TOTAL_VAR)/(IDENT_RMS+GAP),
    }
    cap_zero[f"M{M}_unnamed_0_to_M"] = {
        "rms_min": 0.0, "rms_max": rms_of_var(M*TOTAL_VAR)}
for name, Mfun in [("ceil_log_gamma", lambda g: np.ceil(np.log(g))),
                   ("ceil_half_log_gamma", lambda g: np.ceil(0.5*np.log(g))),
                   ("ceil_log_gamma_over_pi_plus1",
                    lambda g: np.ceil(np.log(g)/math.pi + 1))]:
    Mv = Mfun(gam)
    var_max = float((Mv*w).sum() + Mfun(np.array([gam[-1]]))[0]*tail_var_N)
    cap_zero[name] = {"M_at_gamma1": float(Mv[0]), "M_at_gamma200": float(Mv[199]),
                      "M_at_gamma200b": float(Mv[199]),
                      "rms_max_named": rms_of_var(var_max),
                      "note": "queue scalee par M(gamma_N): borne basse du max"}
out["per_zero_cap_rms"] = cap_zero

# ------------------------------- E. budget par fenetre unite, adversaire
# fenetres = [floor(gamma), floor(gamma)+1). Baseline n_W porteurs.
win_index = {}
for i, t in enumerate(win):
    win_index.setdefault(int(t), []).append(i)

def window_adversary(extra_fun, named=True, objective="var", p=None, sign=+1):
    """extra_fun(T)->E copies extra autorisees dans la fenetre a hauteur T.
    named: m_i>=1 + extra alloue au meilleur objectif.
    unnamed: total fenetre = n_W + E (sign=+1) ou max(n_W-E,0) (sign=-1),
    tout alloue au meilleur/pire porteur de la fenetre.
    objective 'var': poids w; 'raccord': c_i(p), sign choisit max/min.
    Retourne variance totale (queue incluse baseline) ou somme raccord."""
    total = 0.0
    for t, idx in win_index.items():
        idx = np.array(idx)
        E = int(extra_fun(float(t)))
        if objective == "var":
            vals = w[idx]
        else:
            vals = Cmat[p][idx]
        if named:
            base = vals.sum()
            gain_per_copy = vals.max() if sign > 0 else vals.min()
            total += base + E*gain_per_copy
        else:
            nW = len(idx)
            tot_copies = nW + E if sign > 0 else max(nW - E, 0)
            pick = vals.max() if sign > 0 else vals.min()
            total += tot_copies * pick
    if objective == "var":
        total += tail_var_N  # queue baseline, non touchee par l'adversaire
    return float(total)

scenarios = {
    "E0_exact_count": lambda T: 0,
    "E1_per_window": lambda T: 1,
    "E2_per_window": lambda T: 2,
    "E_ceil_0.137logT": lambda T: math.ceil(0.137*math.log(max(T, 3))),
    "E_ceil_0.137logT_plus1": lambda T: math.ceil(0.137*math.log(max(T, 3)) + 1),
    "E_ceil_0.5logT": lambda T: math.ceil(0.5*math.log(max(T, 3))),
}
win_out = {}
for name, ef in scenarios.items():
    var_named_max = window_adversary(ef, named=True, objective="var")
    var_unnamed_max = window_adversary(ef, named=False, objective="var", sign=+1)
    var_unnamed_min = window_adversary(ef, named=False, objective="var", sign=-1)
    row = {
        "E_at_first_window_T14": int(ef(14.0)),
        "named_rms_range": [IDENT_RMS, rms_of_var(var_named_max)],
        "unnamed_rms_range": [rms_of_var(var_unnamed_min),
                              rms_of_var(var_unnamed_max)],
    }
    for p in [101, 547, 1013, 5003]:
        s_named_hi = window_adversary(ef, named=True, objective="raccord", p=p, sign=+1)
        s_named_lo = window_adversary(ef, named=True, objective="raccord", p=p, sign=-1)
        s_unn_hi = window_adversary(ef, named=False, objective="raccord", p=p, sign=+1)
        s_unn_lo = window_adversary(ef, named=False, objective="raccord", p=p, sign=-1)
        row[f"raccord{p}"] = {
            "named_interval": [s_named_lo, s_named_hi],
            "named_width": s_named_hi - s_named_lo,
            "unnamed_interval": sorted([s_unn_lo, s_unn_hi]),
            "unnamed_width": abs(s_unn_hi - s_unn_lo),
            "named_width_over_2x_off_beta04":
                (s_named_hi - s_named_lo) / (2*racc[str(p)]["off_excess_rms_beta0.4"]),
        }
    win_out[name] = row
out["window_budget_adversary"] = win_out

# cas special: extra uniquement dans la premiere fenetre (m1 = 1+E)
first_win = {}
for E in [0.1, 0.178, 0.5, 1, 2, 3]:
    first_win[f"extra_{E}"] = rms_of_var(TOTAL_VAR + E*float(w[0]))
out["first_tower_extra_only_rms"] = first_win

# --------------------------------------- F. suppression/doublement/selection
sel = {}
def stats_m(m, tail_mult=1.0):
    v = float((m*w).sum() + tail_mult*tail_var_N)
    return rms_of_var(v)
sel["baseline"] = stats_m(np.ones(N))
for k in [1, 5, 10, 50, 200]:
    m = np.ones(N); m[:k] = 0; sel[f"delete_first{k}"] = stats_m(m)
    m = np.ones(N); m[:k] = 2; sel[f"double_first{k}"] = stats_m(m)
sel["delete_tail_beyond200"] = rms_of_var(float(w[:200].sum()))
sel["double_tail_beyond200"] = rms_of_var(
    float(w[:200].sum()) + 2*float(TOTAL_VAR - w[:200].sum()))
sel["delete_tail_beyond200b"] = stats_m(np.ones(N), tail_mult=0.0)
for name, gen in [("bernoulli_keep90", lambda: rng.binomial(1, .9, N)),
                  ("bernoulli_keep50", lambda: rng.binomial(1, .5, N)),
                  ("poisson1", lambda: rng.poisson(1, N))]:
    sims = np.array([stats_m(gen().astype(float)) for _ in range(4000)])
    sel[name] = {"rms_mean": float(sims.mean()), "rms_sd": float(sims.std()),
                 "q05": float(np.quantile(sims, .05)),
                 "q95": float(np.quantile(sims, .95)),
                 "frac_above_identified_plus_gap": float((sims > IDENT_RMS+GAP).mean())}
out["selection_models_rms"] = sel

# --------------------------------------- G. precision requise (falsification)
req = {}
# delta multiplicite continue sur un groupe pour rester <= identifie+gap
for k in [1, 5, 10, 50, 200]:
    wk = float(w[:k].sum())
    req[f"max_common_delta_m_first{k}_within_gap"] = (
        ((IDENT_RMS+GAP)**2 - TOTAL_VAR) / wk)
    req[f"dRMS_per_unit_common_delta_first{k}"] = wk/(2*IDENT_RMS)
# au raccord: (M-1) max pour largeur intervalle <= 2*exces OFF beta .4
for p in [101, 547, 1013, 5003]:
    req[f"max_Mminus1_raccord{p}_width_le_2x_off04_K200"] = (
        2*racc[str(p)]["off_excess_rms_beta0.4"] / racc[str(p)]["K200"]["width_m_0_1"])
    req[f"max_extra_copies_first_window_raccord{p}"] = (
        2*racc[str(p)]["off_excess_rms_beta0.4"] / abs(float(Cmat[p][0])))
out["required_precision"] = req

# --------------------------------------- H. cap densite -> queue; beta
dens = {}
for K in [200]:
    T = float(gam[K-1]); actual = float(TOTAL_VAR - cum[K-1])
    row = {"T": T, "actual_tail_var": actual,
           "actual_tail_rms": rms_of_var(actual)}
    for C in [0.0, 1.0, 2.0, 5.0]:
        # integrale_T^inf (2/t^2)*(1/2pi)(log(t/2pi)+C) dt
        # = (1/pi T)(log(T/2pi)+1+C)
        bound = (math.log(T/(2*math.pi)) + 1 + C)/(math.pi*T)
        row[f"density_cap_C{C}_tail_var_bound"] = bound
        row[f"density_cap_C{C}_bound_over_actual"] = bound/actual
    dens[f"beyond{K}"] = row
out["density_cap_tail"] = dens

beta_inv = {}
for beta in [0.49, 0.4, 0.3]:
    g1 = float(gam[0])
    w_on = 2/(0.25+g1**2)
    w_off = 1/(beta**2+g1**2) + 1/((1-beta)**2+g1**2)
    beta_inv[f"beta{beta}"] = {
        "w_pair_off_over_on_at_gamma1": w_off/w_on,
        "note": "FrequencyCap compte ON+OFF, paire OFF compte 2: "
                "invariant sous deplacement beta a hauteur fixee"}
out["beta_invariance"] = beta_inv

# --------------------------------------- I. extension synthetique queue
# Hauteurs synthetiques par inversion du comptage principal
# N(T)=T/2pi log(T/2pi e): c'est exactement l'information de frequence
# lisse que FrequencyCap controle. Modele, pas hauteurs exactes.
def T_of_N(n):
    lo, hi = 10.0, 1e7
    for _ in range(200):
        mid = 0.5*(lo+hi)
        if mid/(2*math.pi)*math.log(mid/(2*math.pi*math.e)) < n:
            lo = mid
        else:
            hi = mid
    return 0.5*(lo+hi)

synth = {}
ranks = np.arange(201, 5001)
g_syn = np.array([T_of_N(int(n)) for n in ranks])
w_syn = 2.0/(0.25+g_syn**2)
synth["tail_var_201_5000_synthetic"] = float(w_syn.sum())
synth["tail_var_beyond200_identified"] = float(TOTAL_VAR - w.sum())
synth["ratio_synthetic_over_identified_tail"] = float(
    w_syn.sum()/(TOTAL_VAR - w.sum()))
for K in [500, 1000, 2000, 5000]:
    synth[f"T_of_rank{K}"] = T_of_N(K)
    synth[f"tail_rms_beyond{K}_model"] = rms_of_var(
        (math.log(T_of_N(K)/(2*math.pi))+1)/(math.pi*T_of_N(K)))
for p in [101, 547, 1013, 5003]:
    a, pp, b = [t for t in TRIPLES if t[1] == p][0]
    c_syn = 2*np.real(J(.5+1j*g_syn, a, pp, b))
    synth[f"raccord{p}_width_extension_201_5000_synthetic"] = float(
        np.abs(c_syn).sum())
    synth[f"raccord{p}_width_total_1_5000_model"] = float(
        racc[str(p)]["K200"]["width_m_0_1"] + np.abs(c_syn).sum())
out["synthetic_tail_model"] = synth

# ------------------- J. budget CUMULATIF (forme la plus forte du cap)
# lower_cap/upper_cap bornent le compte cumule: l'extra total jusqu'a
# hauteur T est <= erreur de comptage, pas E par fenetre independante.
# Adversaire: B copies extra au total (porteurs nommes m_i>=1), au plus
# Ewin extra par fenetre unite, allouees gloutonnement au meilleur gain.
def cumulative_adversary(B, Ewin, gains):
    """gains: gain par copie extra sur chaque porteur. Retourne gain total
    max sous budget total B et cap Ewin par fenetre."""
    order = np.argsort(-gains)
    used_win = {}
    total_gain, left = 0.0, B
    for i in order:
        if left <= 0:
            break
        t = int(win[i])
        room = Ewin - used_win.get(t, 0)
        take = min(room, left)
        if take > 0:
            total_gain += take * float(gains[i])
            used_win[t] = used_win.get(t, 0) + take
            left -= take
    return total_gain

cum_out = {}
for B in [1, 2, 3, 5, 10]:
    row = {}
    for Ewin in [1, 2, 100]:
        var_max = TOTAL_VAR + cumulative_adversary(B, Ewin, w)
        row[f"Ewin{Ewin}_rms_max_named"] = rms_of_var(var_max)
    # suppression: B suppressions cumulees, plus gros poids d'abord
    var_min = TOTAL_VAR - float(np.sort(w)[::-1][:B].sum())
    row["rms_min_delete_B_largest"] = rms_of_var(var_min)
    for p in [101, 547, 1013, 5003]:
        c = Cmat[p]
        hi = float(c.sum()) + cumulative_adversary(B, 1, c)
        lo = float(c.sum()) - cumulative_adversary(B, 1, -c)
        row[f"raccord{p}_interval_Ewin1"] = [lo, hi]
        row[f"raccord{p}_width_over_2x_off04"] = (
            (hi-lo)/(2*racc[str(p)]["off_excess_rms_beta0.4"]))
    cum_out[f"B{B}"] = row
# B permis par scenarios d'erreur de comptage a hauteur gamma200=396
cum_out["B_scenarios_at_T396"] = {
    "a0.137_logT": 0.137*math.log(float(gam[-1])),
    "a0.137_logT_plus1": 0.137*math.log(float(gam[-1]))+1,
    "a0.5_logT": 0.5*math.log(float(gam[-1])),
    "note": "scenarios, constantes FrequencyCap existentielles non explicites",
}
out["cumulative_budget_adversary"] = cum_out

json.dump(out, open(os.path.join(HERE, "results.json"), "w"), indent=1)

# ------------------------------------------------------------- resume
print(f"identifie {IDENT_RMS:.6f} mesure {MEAS_RMS:.6f} gap {GAP:.6f}")
print(f"top1 {conc['top1']['var_share_of_identified']:.4f} "
      f"top5 {conc['top5']['var_share_of_identified']:.4f} "
      f"top50 {conc['top50']['var_share_of_identified']:.4f} "
      f"eff200 {conc['eff_carriers_first200']:.2f} ")
print(f"queue>200 rms {conc['top200']['tail_rms_beyond']:.4f} "
      f"({conc['top200']['tail_rms_beyond']/GAP:.1f}x gap)")
for name in scenarios:
    r = win_out[name]
    print(f"{name}: E(14)={r['E_at_first_window_T14']} "
          f"named RMS max {r['named_rms_range'][1]:.4f} "
          f"unnamed RMS [{r['unnamed_rms_range'][0]:.4f},{r['unnamed_rms_range'][1]:.4f}] "
          f"racc101 named width {r['raccord101']['named_width']:.4f} "
          f"({r['raccord101']['named_width_over_2x_off_beta04']:.0f}x 2*OFF.4)")
for p in [101, 547, 1013, 5003]:
    r = racc[str(p)]
    print(f"raccord {p}: width m[0,1] K200 {r['K200']['width_m_0_1']:.4f} "
          f"OFF.4 {r['off_excess_rms_beta0.4']:.6f} "
          f"ratio K200 {r['width_m01_K200_over_2x_off_beta04']:.0f}x")
print("delta m1 max dans gap:", req["max_common_delta_m_first1_within_gap"])
print("delta commun first5 max:", req["max_common_delta_m_first5_within_gap"])
print("sel delete1/double1/delete50/double-tail200:",
      sel["delete_first1"], sel["double_first1"], sel["delete_first50"],
      sel["double_tail_beyond200"])
print("poisson1:", sel["poisson1"])
