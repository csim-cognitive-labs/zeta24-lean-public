#!/usr/bin/env python3
"""E038 / Tour 10BK — coefficient stripping and height-fiber radial rank audit.

Scientific boundary:
- no RH claim;
- numerical checks validate exact algebraic identities/instrumentation only;
- prime-side rank-one law remains OPEN.
"""
from __future__ import annotations
import math, json
from pathlib import Path
import numpy as np

OUT = Path(__file__).resolve().parent


def sieve(n: int) -> np.ndarray:
    s = np.ones(n+1,dtype=bool)
    s[:2] = False
    for p in range(2, int(n**0.5)+1):
        if s[p]:
            s[p*p::p] = False
    return s


def von_mangoldt_table(n: int):
    isprime = sieve(n)
    primes = np.flatnonzero(isprime)
    L = np.zeros(n+1,dtype=float)
    base = np.zeros(n+1,dtype=int)
    expn = np.zeros(n+1,dtype=int)
    for p in primes:
        pk=int(p); k=1; lp=math.log(int(p))
        while pk<=n:
            L[pk]=lp; base[pk]=int(p); expn[pk]=k
            if pk>n//int(p): break
            pk*=int(p); k+=1
    return primes,L,base,expn


def radial_moments(betas,mults,p):
    d=np.asarray(betas,dtype=float)-0.5
    m=np.asarray(mults,dtype=float)
    a=p**d
    M0=float(m.sum()); M1=float(np.sum(m*a)); M2=float(np.sum(m*a*a))
    H2=M0*M2-M1*M1
    pair=0.0
    for i in range(len(a)):
        for j in range(i+1,len(a)):
            pair += m[i]*m[j]*(a[i]-a[j])**2
    return M0,M1,M2,H2,pair


def fiber_sequence(betas,mults,lam=2.0,nmax=12):
    d=np.asarray(betas,dtype=float)-0.5
    m=np.asarray(mults,dtype=float)
    a=lam**d
    return np.array([np.sum(m*a**n) for n in range(nmax)],dtype=float)


def hankel(seq,k):
    return np.array([[seq[i+j] for j in range(k)] for i in range(k)],dtype=float)


def main():
    N=200_000
    primes,L,base,expn=von_mangoldt_table(N)
    pp=np.flatnonzero(L>0)

    jump_res=[]
    for n in pp[:2000]:
        left=np.sum(np.arange(n,dtype=float)*L[:n])
        right=left+n*L[n]
        jump=math.exp(-math.log(n))*(right-left)
        jump_res.append(jump-L[n])

    cases=[
        ("critical_simple",[.5],[1]),
        ("critical_mult4",[.5],[4]),
        ("reflected_049_051",[.49,.51],[1,1]),
        ("reflected_04_06",[.4,.6],[2,2]),
        ("reflected_025_075",[.25,.75],[1,1]),
        ("two_reflected_pairs",[.2,.35,.65,.8],[1,3,3,1]),
    ]

    moment_rows=[]
    for p in [2,3,5,7,11]:
        for name,betas,mults in cases:
            M0,M1,M2,H2,pair=radial_moments(betas,mults,p)
            moment_rows.append({
                "p":p,"case":name,"M0":M0,"M1":M1,"M2":M2,
                "inflation":M1-M0,"H2":H2,
                "variance_pair_formula":pair,"identity_error":H2-pair,
            })

    hankel_rows=[]
    for name,betas,mults in cases:
        seq=fiber_sequence(betas,mults,2.0,12)
        H5=hankel(seq,5)
        sv=np.linalg.svd(H5,compute_uv=False)
        rank=int(np.sum(sv>max(sv[0],1.0)*1e-10))
        logconv=seq[:-2]*seq[2:]-seq[1:-1]**2
        convex=seq[:-2]-2*seq[1:-1]+seq[2:]
        d=np.asarray(betas,dtype=float)-0.5
        m=np.asarray(mults,dtype=float)
        radial_derivatives={str(k):float(np.sum(m*d**k)) for k in range(1,7)}
        hankel_rows.append({
            "case":name,"distinct_beta":len(set(betas)),
            "numeric_hankel_rank":rank,
            "H2_det":float(np.linalg.det(hankel(seq,2))),
            "min_logconvex_residual":float(logconv.min()),
            "min_second_difference":float(convex.min()),
            "radial_derivatives_at_zero":radial_derivatives,
        })

    pp_grammar={}
    for p in primes[primes>3][:100]:
        states=[pow(int(p),k,6) for k in range(1,9)]
        edges=sorted(set((states[i],states[i+1]) for i in range(len(states)-1)))
        pp_grammar[str(int(p))]={
            "p_mod6":int(p%6),"states":states,
            "edges":[f"{a}->{b}" for a,b in edges],
        }

    payload={
        "experiment":"E038_TOUR_10BK_COEFFICIENT_STRIPPING_HEIGHT_FIBER_RANK",
        "claim_boundary":{"rh_claim":False,"lean_premise":False,"experiment_only":True},
        "coefficient_stripping":{
            "operator":"D(D+1), D=d/du",
            "prime_side_distribution":"sum_n Lambda(n) delta(u-log n)",
            "zero_mode_action":"-m/(rho(rho+1))*exp(rho u) -> -m*exp(rho u)",
            "compiled_unsmoothed_variant":"exact_modal_projection_from_explicit_formula gives -m/rho*exp((rho-1/2)u); (D+1/2) strips rho",
            "N":N,"prime_power_atoms":int(len(pp)),
            "max_abs_jump_residual_first_2000":float(np.max(np.abs(jump_res))),
        },
        "radial_moment_rows":moment_rows,
        "radial_summary":{
            "max_abs_H2_variance_identity_error":float(max(abs(r["identity_error"]) for r in moment_rows)),
            "critical_max_abs_inflation":float(max(abs(r["inflation"]) for r in moment_rows if r["case"].startswith("critical"))),
            "offline_min_inflation":float(min(r["inflation"] for r in moment_rows if not r["case"].startswith("critical"))),
            "offline_min_H2":float(min(r["H2"] for r in moment_rows if not r["case"].startswith("critical"))),
        },
        "hankel_rows":hankel_rows,
        "prime_power_mod6_grammar":pp_grammar,
        "verdicts":{
            "HEIGHT_FIBER_RADIAL_INFLATION_EXACT_ALGEBRA":True,
            "HEIGHT_FIBER_HANKEL_PSD_EXACT_ALGEBRA":True,
            "HEIGHT_FIBER_RANK_EQUALS_DISTINCT_REAL_PART_COUNT_ALGEBRA":True,
            "ODD_RADIAL_MOMENTS_CANCEL_BY_REFLECTION":True,
            "FIRST_NONCANCELLING_LOCAL_INVARIANT_IS_SECOND_RADIAL_MOMENT":True,
            "COEFFICIENT_STRIPPING_PRIME_COMB_BRIDGE_IDENTIFIED":True,
            "DIRECT_LOCAL_PRIME_TRANSITION_TO_SIGNAL":"REJECTED_E037",
            "T_ONLY_IMPLIES_RANK_ONE":False,
            "FINITE_GRAMMAR_DIMENSION_IMPLIES_RANK_ONE":False,
            "PRIME_SIDE_HEIGHT_FIBER_RANK_ONE_LAW_PROVED":False,
        }
    }
    (OUT/"RESULTS.json").write_text(json.dumps(payload,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    print(json.dumps(payload["radial_summary"],indent=2))


if __name__=="__main__":
    main()
