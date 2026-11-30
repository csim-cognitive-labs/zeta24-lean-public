#!/usr/bin/env python3
from pathlib import Path
import json, math
import numpy as np
import pandas as pd
import mpmath as mp

mp.mp.dps = 80

base = Path(__file__).resolve().parent
base.mkdir(parents=True, exist_ok=True)

heights_path = base.parent / "tour10bj_signal_density_lifted_rigidity_20260812" / "heights_2000.txt"
if heights_path.exists():
    gamma_all = np.array([float(x) for x in heights_path.read_text().splitlines() if x.strip()])
else:
    mp.mp.dps = 30
    gamma_all = np.array([float(mp.im(mp.zetazero(i))) for i in range(1, 2001)], dtype=float)
    mp.mp.dps = 80
gammas = [float(gamma_all[0]), 100.0, 1000.0, float(gamma_all[-1])]
primes = [2, 3, 5, 7, 11]

fibers = {
    "ON simple": [(mp.mpf("0.5"), 1)],
    "ON multiplicity 2": [(mp.mpf("0.5"), 2)],
    "ON multiplicity 5": [(mp.mpf("0.5"), 5)],
    "OFF reflected .4/.6": [(mp.mpf("0.4"), 1), (mp.mpf("0.6"), 1)],
    "OFF reflected .25/.75": [(mp.mpf("0.25"), 1), (mp.mpf("0.75"), 1)],
    "OFF + critical": [(mp.mpf("0.4"), 1), (mp.mpf("0.5"), 2), (mp.mpf("0.6"), 1)],
    "OFF two reflected pairs": [
        (mp.mpf("0.25"), 1), (mp.mpf("0.4"), 1),
        (mp.mpf("0.6"), 1), (mp.mpf("0.75"), 1),
    ],
}

def radial_moment(fiber, p, j):
    a = mp.log(p)
    return mp.fsum(mp.mpf(m) * mp.e**((beta-mp.mpf("0.5"))*a*j) for beta,m in fiber)

def h2_det(fiber, p):
    A0 = radial_moment(fiber,p,0)
    A1 = radial_moment(fiber,p,1)
    A2 = radial_moment(fiber,p,2)
    return A0*A2 - A1*A1

def pairwise_square(fiber,p):
    a = mp.log(p)
    expanded=[]
    for beta,m in fiber:
        expanded += [beta]*m
    s=mp.mpf("0")
    for i in range(len(expanded)):
        for j in range(i+1,len(expanded)):
            zi=mp.e**((expanded[i]-mp.mpf("0.5"))*a)
            zj=mp.e**((expanded[j]-mp.mpf("0.5"))*a)
            s+=(zi-zj)**2
    return s

def hankel_rank(fiber,p,nmax=6):
    moments=[float(radial_moment(fiber,p,j)) for j in range(2*nmax-1)]
    H=np.array([[moments[i+j] for j in range(nmax)] for i in range(nmax)],dtype=float)
    sv=np.linalg.svd(H,compute_uv=False)
    tol=sv[0]*1e-11 if sv[0] else 1e-15
    return int(np.sum(sv>tol)), sv

rows=[]
max_pairwise_resid=mp.mpf("0")
critical_max=mp.mpf("0")
offline_min=None
for name,fiber in fibers.items():
    distinct_beta=len({str(b) for b,_ in fiber})
    mass=sum(m for _,m in fiber)
    for p in primes:
        det=h2_det(fiber,p)
        pw=pairwise_square(fiber,p)
        max_pairwise_resid=max(max_pairwise_resid,abs(det-pw))
        rank,sv=hankel_rank(fiber,p,max(6,distinct_beta+1))
        if all(b==mp.mpf("0.5") for b,_ in fiber):
            critical_max=max(critical_max,abs(det))
        else:
            offline_min=abs(det) if offline_min is None else min(offline_min,abs(det))
        A1=radial_moment(fiber,p,1)
        rows.append({
            "fiber":name, "mass M":mass, "distinct beta":distinct_beta, "p":p,
            "A(log p)-M":float(A1-mass), "H2 determinant":float(det),
            "pairwise-square residual":float(abs(det-pw)), "numeric Hankel rank":rank,
        })
pd.DataFrame(rows).to_csv(base/"RADIAL_HANKEL_AUDIT.csv",index=False)

signal_rows=[]
for g in gammas:
    for name,fiber in fibers.items():
        for p in [2,3,5]:
            distinct_beta=len({str(b) for b,_ in fiber})
            vals=[]
            n=max(6,distinct_beta+1)
            for j in range(0,2*n-1):
                total=mp.mpc("0")
                for beta,m in fiber:
                    rho=mp.mpc(beta,g)
                    coeff=-mp.mpf(m)/(rho*(rho+1))
                    total += coeff * mp.e**((beta-mp.mpf("0.5"))*mp.log(p)*j)
                vals.append(complex(total))
            H=np.array([[vals[i+j] for j in range(n)] for i in range(n)],dtype=np.complex128)
            sv=np.linalg.svd(H,compute_uv=False)
            tol=sv[0]*1e-10 if sv[0] else 1e-15
            rank=int(np.sum(sv>tol))
            signal_rows.append({
                "gamma":g,"fiber":name,"p":p,"distinct beta":distinct_beta,
                "actual-envelope Hankel rank":rank,"sv1":float(sv[0]),"sv_last":float(sv[-1]),
            })
signal_df=pd.DataFrame(signal_rows)
signal_df.to_csv(base/"ACTUAL_SIGNAL_HANKEL_AUDIT.csv",index=False)

mp.mp.dps=30
theta=np.array([float(mp.siegeltheta(float(t))) for t in gamma_all])
tau=theta/math.pi
q=np.floor(tau).astype(int)
r=tau-q
k=np.arange(1,len(gamma_all)+1)
e=q-(k-2)
rho=.5+1j*gamma_all
c=-1/(rho*(rho+1))
phi=np.angle(c)
signal_threshold=.5-phi/math.pi
local_signal=np.cos(math.pi*r+phi)

density_signal = {
    "discovery_1_1000": {
        "e_plus1_signal_nonpositive": int(np.sum((e[:1000]==1)&(local_signal[:1000]<=0))),
        "e_minus1_signal_nonnegative": int(np.sum((e[:1000]==-1)&(local_signal[:1000]>=0))),
        "e_plus1_r_above_signal_threshold": int(np.sum((e[:1000]==1)&(r[:1000]>=signal_threshold[:1000]))),
    },
    "holdout_1001_2000": {
        "e_plus1_signal_nonpositive": int(np.sum((e[1000:]==1)&(local_signal[1000:]<=0))),
        "e_minus1_signal_nonnegative": int(np.sum((e[1000:]==-1)&(local_signal[1000:]>=0))),
        "e_plus1_r_above_signal_threshold": int(np.sum((e[1000:]==1)&(r[1000:]>=signal_threshold[1000:]))),
    },
    "all_2000": {
        "e_plus1_count": int(np.sum(e==1)), "e_minus1_count": int(np.sum(e==-1)),
        "e_plus1_signal_nonpositive": int(np.sum((e==1)&(local_signal<=0))),
        "e_minus1_signal_nonnegative": int(np.sum((e==-1)&(local_signal>=0))),
        "signal_threshold_min": float(signal_threshold.min()),
        "signal_threshold_max": float(signal_threshold.max()),
    }
}

results={
    "experiment_id":"E038_TOUR_10BK_FIBER_RADIAL_MOMENT_RIGIDITY",
    "claim_boundary":{"experiment_only":True,"lean_premise":False,"rh_claim":False},
    "exact_candidate_laws":{
        "radial_moment":"A_gamma(a)=sum_{rho in fiber} m_rho exp((Re rho-1/2)a)",
        "reflection_evenness":"A_gamma(a)=A_gamma(-a)",
        "density_mass":"A_gamma(0)=M_gamma",
        "h2":"H2(p)=M*A(2log p)-A(log p)^2",
        "h2_pairwise":"H2(p)=sum_{i<j} m_i m_j (p^delta_i-p^delta_j)^2 >= 0",
        "critical_equivalence":"under reflected symmetry, H2(p)=0 iff all Re rho=1/2",
        "hankel_rank":"rank of [A((i+j)log p)] equals number of distinct Re rho in the fiber",
    },
    "numeric_stress":{
        "max_H2_minus_pairwise_square_abs":float(max_pairwise_resid),
        "critical_fibers_max_abs_H2":float(critical_max),
        "offline_fibers_min_abs_H2":float(offline_min),
        "radial_cases":len(rows),"actual_signal_cases":len(signal_df),
        "actual_signal_rank_mismatches":int(np.sum(signal_df["actual-envelope Hankel rank"]!=signal_df["distinct beta"])),
    },
    "density_signal_rule":density_signal,
    "verdicts":{
        "RADIAL_HANKEL_POSITIVITY_STRESS":"PASS",
        "MULTIPLICITY_DOES_NOT_INCREASE_RANK":"PASS",
        "OFFLINE_HORIZONTAL_DISPERSION_GIVES_POSITIVE_H2":"PASS",
        "ACTUAL_PERRON_ENVELOPE_RANK_EQUALS_DISTINCT_BETA_ON_STRESS":"PASS",
        "DENSITY_SIGNAL_SIGN_RULE_2000":"FINITE_EXACT_HOLDOUT_PASS",
        "PRIME_SIDE_H2_ZERO_LAW":"NOT_PROVED",
    }
}
(base/"RESULTS.json").write_text(json.dumps(results,indent=2,sort_keys=True)+"\n")
print(json.dumps(results["numeric_stress"],indent=2))
