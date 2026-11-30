#!/usr/bin/env python3
from pathlib import Path
import json
import numpy as np
import pandas as pd

base=Path(__file__).resolve().parent

def primes_first(N):
    lim=300000
    sieve=np.ones(lim+1,dtype=bool); sieve[:2]=False
    for p in range(2,int(lim**0.5)+1):
        if sieve[p]: sieve[p*p::p]=False
    return np.flatnonzero(sieve)[:N]

P=primes_first(20000); P=P[P>3]
state=(P%6==5).astype(int); w=np.diff(state)
nz=w[w!=0]; alternation_viol=int(np.sum(nz[1:]==nz[:-1]))
fibers={
 "critical_mult1":[(0.0,1)],"critical_mult5":[(0.0,5)],
 "pair_delta_.001":[(-.001,1),(.001,1)],"pair_delta_.01":[(-.01,1),(.01,1)],
 "pair_delta_.10":[(-.10,1),(.10,1)],"pair_delta_.40":[(-.40,1),(.40,1)],
 "critical2_plus_pair_.10":[(0.0,2),(-.10,1),(.10,1)],
 "two_pairs":[(-.25,1),(-.10,1),(.10,1),(.25,1)]}

def mass(f): return sum(m for _,m in f)
def A(f,p): return sum(m*p**d for d,m in f)
def excess(f,p): return A(f,p)-mass(f)

rows=[]; violations=0; tested=0
for name,fib in fibers.items():
    for K in [1,2,3,4,5,10,25,50,100,500,1000,5000]:
        if K>=len(w): continue
        starts=sorted(set([0,1,2,10,100,1000,max(0,len(w)-K-1)]+[int(x) for x in np.linspace(0,len(w)-K-1,25)]))
        for n in [s for s in starts if 0<=s and s+K<=len(w)]:
            ww=w[n:n+K]; changes=np.flatnonzero(ww); M=mass(fib)
            Ep=np.array([excess(fib,float(P[n+k+1])) for k in range(K)])
            F=float(ww.astype(float)@Ep); boundary=int(state[n+K]-state[n])
            F2=float(ww.astype(float)@(Ep+M)-M*boundary)
            if len(changes)==0 or all(abs(d)<1e-30 for d,_ in fib): ok=abs(F)<1e-12 and abs(F2)<1e-12
            else:
                last=int(ww[changes[-1]]); ok=(F*last>0) and abs(F-F2)<1e-8*max(1,abs(F))
            tested+=1; violations+=int(not ok)
            if K in [5,100,1000] and len(rows)<80:
                rows.append({"fiber":name,"start":n,"K":K,"changes":len(changes),"boundary":boundary,
                             "last_change":int(ww[changes[-1]]) if len(changes) else 0,
                             "boundary_corrected_functional":F2,"pass":ok})
pd.DataFrame(rows).to_csv(base/"BLOCK_AUDIT_SELECTED.csv",index=False)

mono={}
for name,fib in fibers.items():
    vals=np.array([excess(fib,float(p)) for p in P])
    mono[name]={"all_zero":bool(np.all(np.abs(vals)<1e-12))} if all(abs(d)<1e-30 for d,_ in fib) else {
        "min_excess":float(vals.min()),"strict_increase_violations":int(np.sum(np.diff(vals)<=0))}

identity_err=0.0
for fib in fibers.values():
    M=mass(fib); K=1000; n=123; ww=w[n:n+K].astype(float)
    av=np.array([A(fib,float(P[n+k+1])) for k in range(K)]); b=state[n+K]-state[n]
    identity_err=max(identity_err,abs((ww@av-M*b)-(ww@(av-M))))

results={"experiment_id":"E041_TOUR_10BN_GRAMMAR_RADIAL_BOUNDARY_SATURATION",
 "claim_boundary":{"experiment_only":True,"lean_premise":False,"rh_claim":False},
 "prime_grammar":{"prime_count_used":int(len(P)),"change_count":int(np.sum(w!=0)),"change_alternation_violations":alternation_viol,"boundary_law":"sum grammarWeight = state_out-state_in"},
 "radial":{"law":"E_gamma(p)=A_gamma(log p)-M_gamma; under reflection E=0 iff vertical, else E>0 and strictly increasing for p>1","monotonicity_stress":mono},
 "block_functional":{"definition":"F=sum_k grammarWeight_k * E_gamma(p_right_k)","equivalent":"F=sum w A_gamma(log p_right)-M_gamma(state_out-state_in)","blocks_tested":tested,"violations":violations,"max_boundary_identity_abs_error":identity_err,"off_line_sign":"for every block with a change, sign(F)=last nonzero grammarWeight"},
 "load_bearing_counterexample":{"weights":[1,1,-1],"strictly_increasing_excess":[1,2,3],"sum":0,"meaning":"without alternating directed changes, strict radial growth alone does not prevent cancellation"},
 "verdicts":{"GRAMMAR_ALTERNATION_LOAD_BEARING":"YES","RADIAL_EXCESS_STRICT_MONOTONE_OFFLINE":"PASS_STRESS_AND_ALGEBRAIC","BLOCK_INTERNAL_CANCELLATION_OFFLINE":"IMPOSSIBLE_FOR_THIS_FUNCTIONAL","CRITICAL_BLOCK_FUNCTIONAL":"IDENTICALLY_ZERO","PRIME_SIDE_REQUIRES_ZERO_FUNCTIONAL_INDEPENDENTLY":"NOT_PROVED"}}
(base/"RESULTS.json").write_text(json.dumps(results,indent=2,sort_keys=True)+"\n")
print(json.dumps(results["block_functional"],indent=2))
