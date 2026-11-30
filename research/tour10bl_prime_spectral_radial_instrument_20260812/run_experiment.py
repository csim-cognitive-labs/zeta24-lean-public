#!/usr/bin/env python3
from pathlib import Path
import math, json
import numpy as np
import pandas as pd
import mpmath as mp

base = Path(__file__).resolve().parent
base.mkdir(parents=True, exist_ok=True)
heights_path = base.parent / "tour10bj_signal_density_lifted_rigidity_20260812" / "heights_2000.txt"
if heights_path.exists():
    gammas = np.array([float(x) for x in heights_path.read_text().splitlines() if x.strip()])[:100]
else:
    mp.mp.dps = 30
    gammas = np.array([float(mp.im(mp.zetazero(i))) for i in range(1, 101)], dtype=float)

u_edges = np.array([math.log(1e4),12.511502889488225,15.812665407000267,math.log(2e8)])
windows = [(u_edges[i], u_edges[i+1]) for i in range(3)]

def coeff(beta, gamma, mult=1.0):
    rho = beta + 1j*gamma
    return -mult/(rho*(rho+1.0))

def normalized_band(u, target_idx, delta):
    y = np.zeros_like(u)
    for j,g in enumerate(gammas):
        if j == target_idx:
            if delta == 0:
                c = coeff(.5,g,2.0)
                y += 2*np.real(c*np.exp(1j*g*u))
            else:
                for b in (.5-delta,.5+delta):
                    c = coeff(b,g,1.0)
                    y += 2*np.real(c*np.exp((b-.5)*u + 1j*g*u))
        else:
            c = coeff(.5,g,1.0)
            y += 2*np.real(c*np.exp(1j*g*u))
    return y

def fit_100_modes(u,y):
    cols=[]
    for g in gammas:
        cols.extend((np.cos(g*u),np.sin(g*u)))
    X=np.column_stack(cols)
    coef, *_ = np.linalg.lstsq(X,y,rcond=None)
    residual=np.linalg.norm(y-X@coef)/max(np.linalg.norm(y),1e-300)
    amps=[]; phases=[]
    for j in range(len(gammas)):
        a,b=coef[2*j],coef[2*j+1]
        amps.append(math.hypot(a,b)); phases.append(math.atan2(-b,a))
    return np.array(amps),np.array(phases),residual

rows=[]
deltas=[0.0,0.0025,0.005,0.01,0.02,0.05,0.10,0.25,0.40]
targets=[0,4,9,49]
for ti in targets:
    for d in deltas:
        amps=[]; phs=[]; residuals=[]
        for lo,hi in windows:
            u=np.linspace(lo,hi,4096,endpoint=False)
            A,P,R=fit_100_modes(u,normalized_band(u,ti,d))
            amps.append(A[ti]); phs.append(P[ti]); residuals.append(R)
        pdiffs=[math.atan2(math.sin(phs[i]-phs[0]),math.cos(phs[i]-phs[0])) for i in (1,2)]
        rows.append({
            "zero_index":ti+1,"gamma":gammas[ti],"delta_abs":d,
            "radial_excess_Alog2_minus_mass":0.0 if d==0 else 2*(math.cosh(d*math.log(2))-1),
            "fiber_curvature_Asecond0":2*d*d,
            "amp_w2_over_w1":amps[1]/amps[0],"amp_w3_over_w1":amps[2]/amps[0],
            "phase_w2_minus_w1":pdiffs[0],"phase_w3_minus_w1":pdiffs[1],
            "fit_residual_w1":residuals[0],"fit_residual_w2":residuals[1],"fit_residual_w3":residuals[2],
        })
df=pd.DataFrame(rows)
df.to_csv(base/"SYNTHETIC_STAGE11_SENSITIVITY.csv",index=False)

hist_w2=np.array([1.001056575315386,1.099626275239206,1.0151168640063406,1.012840973359964,1.009530949584772])
hist_w3=np.array([0.9889636712292953,1.0772567684898136,1.000712151620977,0.9985531644889982,0.9771854199233817])
hist_phase_w3=np.array([0.002168961826529703,0.03226392573541226,0.011192535234386902,0.02666936853862767,0.042527304450214354])

tiny=[]
for d in [10.0**(-j) for j in range(1,9)]:
    for p in [2,3,5,11]:
        a=math.log(p)
        excess=2*(math.cosh(d*a)-1)
        H2=4*(math.cosh(2*d*a)-math.cosh(d*a)**2)
        exact_h2=4*(math.sinh(d*a)**2)
        tiny.append({"delta":d,"p":p,"radial_excess":excess,"H2":H2,
                     "H2_exact_4sinh2":exact_h2,
                     "relative_formula_error":abs(H2-exact_h2)/max(abs(exact_h2),1e-300)})
tiny_df=pd.DataFrame(tiny)
tiny_df.to_csv(base/"NEAR_CRITICAL_STRESS.csv",index=False)

summary={
    "experiment_id":"E039_TOUR_10BL_PRIME_SPECTRAL_RADIAL_INSTRUMENT",
    "claim_boundary":{"experiment_only":True,"lean_premise":False,"rh_claim":False},
    "historical_stage11_observed":{"amp_ratio_w2_w1_first5":hist_w2.tolist(),
        "amp_ratio_w3_w1_first5":hist_w3.tolist(),"phase_w3_w1_first5_rad":hist_phase_w3.tolist(),
        "status":"FINITE_WINDOW_NUMERICAL_INSTRUMENT_NOT_EXACT_IDENTITY"},
    "synthetic_design":{"100_frequencies":True,"target_fiber_mass":2,
        "control":"critical multiplicity 2 versus reflected pair of same total multiplicity",
        "windows":[list(w) for w in windows],
        "fit":"simultaneous least-squares of all 100 critical-frequency sin/cos modes"},
    "near_critical_stress":{"min_delta":float(tiny_df.delta.min()),"max_delta":float(tiny_df.delta.max()),
        "all_radial_excess_positive_for_delta_gt0":bool((tiny_df.radial_excess>0).all()),
        "max_h2_formula_relative_error_double_precision":float(tiny_df.relative_formula_error.max())},
    "verdicts":{"EXACT_RADIAL_EXCESS_LAW":"ALGEBRAIC_CANDIDATE_STRONGER_THAN_H2_UNDER_REFLECTION",
        "SYNTHETIC_INSTRUMENT_DISTINGUISHES_OFFLINE_BY_WINDOW_DRIFT":"YES_FOR_NONZERO_DELTA_IN_EXACT_SYNTHETIC_BAND",
        "HISTORICAL_PRIME_DATA_ESTABLISHES_EXACT_ZERO_DRIFT":"NO","FINITE_WINDOW_STAGE11_CAN_PROVE_RADIAL_EXCESS_ZERO":"NO",
        "PRIME_SIDE_EXACT_FIBER_DECOMPOSITION":"MISSING"}}
(base/"RESULTS.json").write_text(json.dumps(summary,indent=2,sort_keys=True)+"\n")
print(df[df.zero_index==1][["delta_abs","amp_w2_over_w1","amp_w3_over_w1","fit_residual_w3"]].to_string(index=False))
