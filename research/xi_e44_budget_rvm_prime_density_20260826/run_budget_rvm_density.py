from __future__ import annotations

import json, math
from pathlib import Path
import mpmath as mp

HERE = Path(__file__).resolve().parent
OUT = HERE / "RESULTS.json"
ABLATION_OUT = HERE / "TDD_ABLATIONS.json"
mp.mp.dps = 40

# External certified lower bounds are used only as asymptotic budget coefficients.
# 2/3 is exact from Anthropic theorem A. 0.67250 is the displayed numerical value
# of the stronger Montgomery--Taylor coefficient in the external repository README.
C_TWO_THIRDS = 2.0 / 3.0
C_MT_DISPLAY = 0.67250


def rvm_main(T: float) -> float:
    return T/(2*math.pi)*math.log(T/(2*math.pi)) - T/(2*math.pi) + 7/8


def xi(x: float, t: float):
    s = mp.mpf('0.5') + mp.mpf(str(x)) + 1j*mp.mpf(str(t))
    return mp.mpf('0.5')*s*(s-1)*mp.power(mp.pi,-s/2)*mp.gamma(s/2)*mp.zeta(s)


def xi_log_deriv_abs(sigma: float, t: float) -> float:
    def xi_s(s):
        return mp.mpf('0.5')*s*(s-1)*mp.power(mp.pi,-s/2)*mp.gamma(s/2)*mp.zeta(s)
    s = mp.mpf(str(sigma)) + 1j*mp.mpf(str(t))
    return float(abs(mp.diff(xi_s, s) / xi_s(s)))


def critical_contact_inverse_jacobian(T: float) -> float:
    """1/|det d(B,Gamma)/d(L,q)| at m=1 and the central readout B=1/2."""
    phase = math.atan(2*T)
    L = math.exp(phase/T)
    return L * math.sin(phase)**2 / (math.pi*T*T)


def strictly_decreases(values):
    return all(values[i+1] < values[i] for i in range(len(values)-1))


def roots_by_sign(x: float, kind: str, lo=10.0, hi=120.0, step=0.25):
    def f(t):
        z = xi(x, t)
        return mp.re(z) if kind == 'A' else mp.im(z)/x
    roots=[]
    a=lo; fa=f(a); b=a+step
    while b <= hi + 1e-12:
        fb=f(b)
        if fa*fb < 0:
            aa,bb=a,b; faa=fa
            for _ in range(40):
                mm=(aa+bb)/2; fm=f(mm)
                if faa*fm <= 0: bb=mm
                else: aa=mm; faa=fm
            r=(aa+bb)/2
            if not roots or abs(r-roots[-1]) > 1e-7:
                roots.append(r)
        a=b; fa=fb; b+=step
    return roots

budget=[]
for T in [20,40,80,160,320,640,1280,2560]:
    Ndy = rvm_main(2*T)-rvm_main(T)
    pair23 = (1-C_TWO_THIRDS)/2*Ndy
    pairMT = (1-C_MT_DISPLAY)/2*Ndy
    prime_density_proxy = 1/math.log(T)
    budget.append({
        "T":T,
        "RvM_main_dyadic":Ndy,
        "AG_pair_budget_two_thirds":pair23,
        "AG_pair_budget_MT_display":pairMT,
        "prime_density_proxy_1_over_log_T":prime_density_proxy,
        "MT_budget_times_density_proxy":pairMT*prime_density_proxy,
    })

interlacing=[]
for x in [0.05,0.25,0.45]:
    A=roots_by_sign(x,'A'); G=roots_by_sign(x,'G')
    merged=sorted([(t,'A') for t in A]+[(t,'G') for t in G])
    strict=all(merged[i][1] != merged[i+1][1] for i in range(len(merged)-1))
    gaps=[]; ratios=[]
    for a,g in zip(A,G):
        gap=abs(a-g); t=(a+g)/2
        mean_spacing=2*math.pi/math.log(t/(2*math.pi))
        gaps.append(gap); ratios.append(gap/mean_spacing)
    interlacing.append({
        "x":x,
        "A_roots":len(A),
        "G_roots":len(G),
        "strict_interlacing":strict,
        "min_AG_gap":min(gaps),
        "max_AG_gap":max(gaps),
        "min_gap_over_RvM_mean_spacing":min(ratios),
        "max_gap_over_RvM_mean_spacing":max(ratios),
        "first_gap_over_RvM_mean_spacing":ratios[0],
        "last_gap_over_RvM_mean_spacing":ratios[-1],
    })

# Pre-registered TDD scale ablations.  The three splits are disjoint.  These are scale tests only:
# there is no independently certified integer boundary degree at these windows, so no candidate may
# pass the mandatory degree-ratio criterion or be retained as the missing analytic bridge.
split_names = {
    "TRAIN": [20, 40, 80, 160],
    "HOLDOUT": [320, 640],
    "SECOND_HOLDOUT": [1280, 2560],
}
ablation_rows = []
for row in budget:
    T = row["T"]
    Ndy = row["RvM_main_dyadic"]
    density = row["prime_density_proxy_1_over_log_T"]
    eta = 0.25
    log_deriv_raw = max(xi_log_deriv_abs(sigma, T + 0.5)
                        for sigma in [0.05, 0.25, 0.5, 0.75, 0.95])
    log_deriv_theorem_normalized = log_deriv_raw / (1 + T)**(1 + eta)
    contact_inverse_jacobian = critical_contact_inverse_jacobian(T)
    rvm_cancelled_relative = abs(Ndy/(T*math.log(T)) - 1/(2*math.pi))
    ablation_rows.append({
        "T": T,
        "A_zero_count_term_alone": Ndy,
        "B_prime_density_term_alone": density,
        "C_logDeriv_xi_theorem_scale_normalized": log_deriv_theorem_normalized,
        "C_raw_logDeriv_xi_max_at_T_plus_half": log_deriv_raw,
        "D_E44_contact_inverse_jacobian": contact_inverse_jacobian,
        "E_prime_density_times_zero_budget": row["MT_budget_times_density_proxy"],
        "F_RvM_leading_cancelled_relative_remainder": rvm_cancelled_relative,
        "F_cancelled_remainder_times_prime_density": rvm_cancelled_relative*density,
    })

ablation_keys = [
    "A_zero_count_term_alone",
    "B_prime_density_term_alone",
    "C_logDeriv_xi_theorem_scale_normalized",
    "D_E44_contact_inverse_jacobian",
    "E_prime_density_times_zero_budget",
    "F_RvM_leading_cancelled_relative_remainder",
    "F_cancelled_remainder_times_prime_density",
]
split_verdicts = {}
for key in ablation_keys:
    split_verdicts[key] = {}
    for split, heights in split_names.items():
        values = [row[key] for row in ablation_rows if row["T"] in heights]
        split_verdicts[key][split] = strictly_decreases(values)

tdd_ablation = {
    "protocol": "PRE_REGISTERED_PHASE_7_ABLATIONS",
    "splits": split_names,
    "rows": ablation_rows,
    "strict_decrease_by_split": split_verdicts,
    "degree_upper_bound_ratio_testable": False,
    "degree_ratio_obstruction": (
        "No independently certified integer boundaryDegree is available on these height windows; "
        "the existing numerical zero windings are finite controls and cannot certify the ratio."
    ),
    "scale_candidate": "F_RvM_leading_cancelled_relative_remainder",
    "scale_candidate_retained": False,
    "retention_failure": (
        "The scale decreases after exact leading-term cancellation, but no theorem or independent "
        "data bound boundaryDegree by this remainder."
    ),
    "analytic_note": (
        "For the RvM main-term model the cancellation is algebraic and leaves an O(1/log T) "
        "relative remainder; this is not a boundary observable theorem."
    ),
}

result={
  "experiment":"Xi/E44 + Anthropic zero budget + RvM + prime-density proxy",
  "date":"2026-08-26",
  "warnings":[
    "Anthropic proportion theorems are asymptotic epsilon statements; low-T budget rows are scale models, not certified applications of their T0.",
    "1/log(T) is only the PNT density scale proxy. No theorem currently bounds the A/G boundary degree by this proxy.",
    "The RvM main term omits the explicit error term in this numerical scale comparison."
  ],
  "external_anthropic": {
    "audited_commit": "cec57f919ccf34e5fa5372b4ba332f7c848bbb6e",
    "theorem_A_on_line_lower_fraction": "liminf >= 2/3",
    "theorem_D_displayed_on_line_lower_fraction": C_MT_DISPLAY,
    "positive_height_OFF_pair_cost_in_zero_count": 2,
    "AG_common_zero_pair_budget_fraction_from_two_thirds": (1-C_TWO_THIRDS)/2,
    "AG_common_zero_pair_budget_fraction_from_MT_display": (1-C_MT_DISPLAY)/2,
    "tightness_no_go": (
      "rank/trace/Frobenius/multiplicity/positive-index certificate cannot by itself distinguish "
      "an on-line double zero from a tight off-line pair"
    )
  },
  "budget_scale_table":budget,
  "interlacing_vs_RvM_spacing":interlacing,
  "tdd_ablation_summary": tdd_ablation,
  "verdicts":{
    "anthropic_budget_reduces_possible_OFF_fraction":True,
    "anthropic_budget_forces_OFF_zero":False,
    "tight_rank_trace_can_close_RH_alone":False,
    "RvM_turns_fraction_budget_into_absolute_O_T_logT_budget":True,
    "prime_density_proxy_decreases":True,
    "pair_budget_decreases":False,
    "MT_pair_budget_times_1_over_logT_decreases":False,
    "naive_prime_density_times_budget_closure":"REFUTED_BY_SCALE_MODEL",
    "interlacing_gap_remains_positive_on_tested_sections":True,
    "interlacing_gap_is_nonvanishing_fraction_of_RvM_mean_spacing_on_tested_domain":True,
    "missing_TDD_bridge":"derive integer boundary degree <= C * genuinely decaying prime-side quantity, or prove A/G interlacing directly",
    "tdd_scale_candidate_retained": False,
    "riemann_hypothesis_proved": False
  }
}
OUT.write_text(json.dumps(result,indent=2),encoding='utf-8')
ABLATION_OUT.write_text(json.dumps(tdd_ablation,indent=2),encoding='utf-8')
print(json.dumps(result['verdicts'],indent=2))
