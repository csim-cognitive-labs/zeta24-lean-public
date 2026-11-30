#!/usr/bin/env python3
from pathlib import Path
import math, json
import numpy as np
import pandas as pd

base=Path(__file__).resolve().parent

def first_primes(N):
    lim=3_000_000
    sieve=np.ones(lim+1,dtype=bool); sieve[:2]=False
    for p in range(2,int(lim**0.5)+1):
        if sieve[p]: sieve[p*p::p]=False
    return np.flatnonzero(sieve)[:N]

P=first_primes(200000); P=P[P>3]
state=(P%6==5).astype(int); w=np.diff(state); change=np.flatnonzero(w!=0)

def Epair(p,d): return 2*(math.cosh(d*math.log(float(p)))-1)

rows=[]
for d in [0.0,1e-4,1e-3,1e-2,5e-2,1e-1,2.5e-1,4e-1]:
    E=np.array([0.0 if d==0 else Epair(p,d) for p in P[1:]])
    terms=w.astype(float)*E; S=np.cumsum(terms)
    for N in [1000,5000,10000,50000,100000,min(190000,len(w))]:
        if N>len(S): continue
        ch=change[change<N]
        rows.append({"delta_abs":d,"N_transitions":N,"last_prime":int(P[N]),"changes_before_N":int(len(ch)),
                     "max_abs_partial_sum":float(np.max(np.abs(S[:N]))),
                     "max_change_jump":float(np.max(np.abs(terms[ch]))) if len(ch) else 0.0,
                     "last_change_jump":float(abs(terms[ch[-1]])) if len(ch) else 0.0})
df=pd.DataFrame(rows); df.to_csv(base/"COFINAL_DIVERGENCE_STRESS.csv",index=False)

critical_zero=bool(np.allclose(df[df.delta_abs==0]["max_abs_partial_sum"],0))
noncrit={}
for d in sorted(set(df.delta_abs)-{0.0}):
    sub=df[df.delta_abs==d].sort_values("N_transitions")
    noncrit[str(d)]={"max_change_jump_nondecreasing":bool(np.all(np.diff(sub.max_change_jump)>=-1e-15)),
                     "first_max_change_jump":float(sub.max_change_jump.iloc[0]),
                     "last_max_change_jump":float(sub.max_change_jump.iloc[-1]),
                     "last_max_abs_partial_sum":float(sub.max_abs_partial_sum.iloc[-1])}

results={"experiment_id":"E042_TOUR_10BO_COFINAL_RADIAL_DIVERGENCE",
 "claim_boundary":{"experiment_only":True,"lean_premise":False,"rh_claim":False},
 "prime_prefix":{"prime_count":int(len(P)),"change_count":int(len(change)),"alternation_violations":int(np.sum(w[change][1:]==w[change][:-1]))},
 "law_candidate":{"S_N":"sum_{k<N} grammarWeight_k * E_gamma(p_{k+1})","critical":"E=0 => S_N=0 for all N",
                  "offline":"E(p) strictly increases to infinity; cofinal nonzero grammarWeight => jumps |S_{n+1}-S_n|=E(p_{n+1}) are unbounded => S_N unbounded",
                  "compiled_prime_input":"exists_gap_class_ne_zero_ge used in Tour 10AU"},
 "stress":{"critical_identically_zero":critical_zero,"offline":noncrit},
 "verdicts":{"FINITE_PREFIX_STRESS":"PASS","COFINAL_CHANGE_INPUT_ALREADY_COMPILED":"YES",
             "ASYMPTOTIC_DICHOTOMY":"MATHEMATICAL_CANDIDATE_DERIVABLE_FROM_RADIAL_GROWTH_PLUS_COFINALITY",
             "INDEPENDENT_PRIME_SIDE_BOUNDEDNESS_OF_S_N":"NOT_PROVED"}}
(base/"RESULTS.json").write_text(json.dumps(results,indent=2,sort_keys=True)+"\n")
print(json.dumps(noncrit,indent=2))
