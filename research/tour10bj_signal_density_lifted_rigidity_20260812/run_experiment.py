#!/usr/bin/env python3
"""E037 / Tour 10BJ — deterministic signal/density/lifted passage audit.

No statistical score can promote a rule. Discovery 1..1000, holdout 1001..2000.
Requires a file with one zero ordinate per line (default heights_2000.txt).
"""
from __future__ import annotations
import argparse, json, math
from collections import Counter
from pathlib import Path
import mpmath as mp
import numpy as np

def first_primes_upto(limit: int) -> np.ndarray:
    s=np.ones(limit+1,dtype=bool); s[:2]=False
    for p in range(2,int(limit**0.5)+1):
        if s[p]: s[p*p::p]=False
    return np.flatnonzero(s)

def phase_metrics(gamma: np.ndarray):
    theta=np.array([float(mp.siegeltheta(float(t))) for t in gamma])
    tau=theta/math.pi
    q=np.floor(tau).astype(int); r=tau-q
    k=np.arange(1,len(gamma)+1); e=q-(k-2)
    return theta,tau,q,r,e

def edges(arr):
    c=Counter(zip(arr[:-1],arr[1:]))
    return {f"{int(a)}->{int(b)}":int(n) for (a,b),n in sorted(c.items())}

def reconstruct_dgamma(z2,z3,max_gamma=10):
    l2,l3=math.log(2),math.log(3)
    a2,a3=np.angle(z2),np.angle(z3)
    N=int(max_gamma*l2/(2*math.pi))+3
    best=(1e99,None)
    for n in range(-N,N+1):
        cand=(a2+2*math.pi*n)/l2
        if cand < -1e-9 or cand > max_gamma: continue
        err=abs(np.angle(np.exp(1j*(cand*l3-a3))))
        if err<best[0]: best=(err,cand)
    return best[1],best[0]

def reconstruct_delta(z2,z3,max_abs_gamma=40):
    l2,l3=math.log(2),math.log(3)
    db=math.log(abs(z2))/l2
    a2,a3=np.angle(z2),np.angle(z3)
    N=int(max_abs_gamma*l2/(2*math.pi))+4
    best=(1e99,None)
    for n in range(-N,N+1):
        cand=(a2+2*math.pi*n)/l2
        if abs(cand)>max_abs_gamma: continue
        err=abs(np.angle(np.exp(1j*(cand*l3-a3))))
        if err<best[0]: best=(err,cand)
    return db,best[1],best[0]

def compact_control(gamma):
    _,_,q,r,e=phase_metrics(gamma)
    E=set(zip(e[:-1],e[1:]))
    return {
      "e_min":int(e.min()),"e_max":int(e.max()),"outside_abs1":int(np.sum(np.abs(e)>1)),
      "plus_half_viol":int(np.sum((e==1)&(r>=.5))),
      "minus_half_viol":int(np.sum((e==-1)&(r<=.5))),
      "edge_support_count":len(E),
      "minus1_self_loop":bool((-1,-1) in E),"plus1_self_loop":bool((1,1) in E),
      "qstep_support":sorted(map(int,set(np.diff(q))))
    }

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--heights",type=Path,default=Path(__file__).with_name("heights_2000.txt"))
    ap.add_argument("--out",type=Path,default=Path(__file__).with_name("RESULTS_RERUN.json"))
    args=ap.parse_args()
    mp.mp.dps=30
    gamma=np.array([float(x) for x in args.heights.read_text().splitlines() if x.strip()])
    if len(gamma)!=2000 or not np.all(np.diff(gamma)>0):
        raise ValueError("need exactly 2000 strictly increasing ordinates")
    theta,tau,q,r,e=phase_metrics(gamma)
    idx=np.arange(1,2001)
    defect=idx-1.5-tau

    # Exact signal geometry on critical-line controls.
    rho=.5+1j*gamma
    c=-1/(rho*(rho+1))
    S0=2*np.real(c); dS0=2*np.real(c*rho)
    S0f=2*(gamma*gamma-.75)/((gamma*gamma-.75)**2+4*gamma*gamma)
    dS0f=-3/(gamma*gamma+2.25)

    # Quarter/half/full normalized wave action.
    def z(beta,g,u):
        rr=beta+1j*g; cc=-1/(rr*(rr+1))
        return np.exp(-u/2)*cc*np.exp(rr*u)
    errs={"0.5":[],"1":[],"2":[]}
    for g in gamma[:200]:
        z0=z(.5,g,.37)
        for frac,target in [(.5,1j),(1,-1+0j),(2,1+0j)]:
            errs[str(frac)].append(abs(z(.5,g,.37+frac*math.pi/g)/z0-target))

    # Density discovery/holdout.
    d_edges,h_edges=edges(e[:1000]),edges(e[1000:])
    gaps=np.diff(gamma)
    controls={}
    for name,gp in {
      "REVERSED":gaps[::-1],"SORT_ASC":np.sort(gaps),"SORT_DESC":np.sort(gaps)[::-1],
      "CYCLIC_1":np.roll(gaps,1),"CYCLIC_17":np.roll(gaps,17)
    }.items():
        gg=np.r_[gamma[0],gamma[0]+np.cumsum(gp)]
        controls[name]=compact_control(gg)

    # Two-prime lossless passage signature.
    l2,l3=math.log(2),math.log(3)
    dg=np.diff(gamma)
    xi2=np.exp(1j*dg*l2); xi3=np.exp(1j*dg*l3)
    re=[]
    for a,b,t in zip(xi2,xi3,dg):
        cand,pe=reconstruct_dgamma(a,b,10)
        re.append((abs(cand-t),pe))
    syn_db=syn_dg=syn_phase=0.0
    for db0 in [-.4,-.1,0,.1,.4]:
      for dg0 in [0,1,5,10,25,-7]:
        a=np.exp((db0+1j*dg0)*l2); b=np.exp((db0+1j*dg0)*l3)
        db,dg1,pe=reconstruct_delta(a,b,40)
        syn_db=max(syn_db,abs(db-db0)); syn_dg=max(syn_dg,abs(dg1-dg0)); syn_phase=max(syn_phase,pe)

    # Same-height two-scale rank law / positive Gram determinant.
    def chi(beta,g,x):
        return np.exp(((beta-.5)+1j*g)*math.log(x))
    def coeff(beta,g):
        rr=beta+1j*g
        return -1/(rr*(rr+1))
    def env(beta,g,x):
        d=beta-.5
        return coeff(beta,g)*x**d + coeff(1-beta,g)*x**(-d)
    rank_det_err=rank_on_max=rank_off_min=gram_err=gram_off_min=rect_err=0.0
    rank_off_min=float("inf"); gram_off_min=float("inf")
    for beta in [.01,.1,.25,.4,.49,.5,.51,.6,.75,.9,.99]:
      d=beta-.5
      for g in [float(gamma[0]),100.0,1000.0,float(gamma[-1])]:
       for ps,qs in [(2.,3.),(2.,5.),(3.,7.),(5.,11.)]:
        det=chi(beta,g,ps)*chi(1-beta,g,qs)-chi(1-beta,g,ps)*chi(beta,g,qs)
        expected=np.exp(1j*g*(math.log(ps)+math.log(qs)))*((ps/qs)**d-(qs/ps)**d)
        rank_det_err=max(rank_det_err,abs(det-expected))
        v1=np.array([chi(beta,g,ps),chi(beta,g,qs)],complex)
        v2=np.array([chi(1-beta,g,ps),chi(1-beta,g,qs)],complex)
        G=np.array([[np.vdot(v1,v1),np.vdot(v1,v2)],[np.vdot(v2,v1),np.vdot(v2,v2)]])
        gd=float(np.linalg.det(G).real)
        gram_err=max(gram_err,abs(gd-abs(det)**2))
        if beta==.5:
            rank_on_max=max(rank_on_max,abs(det),abs(gd))
        else:
            rank_off_min=min(rank_off_min,abs(det)); gram_off_min=min(gram_off_min,gd)
        D=env(beta,g,1)*env(beta,g,ps*qs)-env(beta,g,ps)*env(beta,g,qs)
        exD=coeff(beta,g)*coeff(1-beta,g)*(ps**d-ps**(-d))*(qs**d-qs**(-d))
        rect_err=max(rect_err,abs(D-exD))

    # Direct local transition falsification.
    primes=first_primes_upto(300000)
    primes=primes[primes>3]
    pst=np.where(primes%6==1,0,1)
    ptr=[f"{a}{b}" for a,b in zip(pst[:-1],pst[1:])]
    u=np.log(primes.astype(float))
    sig={t:set() for t in ["00","01","10","11"]}
    cross={t:set() for t in sig}
    phi=np.angle(c)
    for g,ph in zip(gamma[:100],phi[:100]):
        phase=g*u+ph
        s=(np.cos(phase)>=0).astype(int)
        zi=np.floor((phase-math.pi/2)/math.pi).astype(np.int64)
        for t,a,b,nc in zip(ptr,s[:-1],s[1:],np.diff(zi)):
            sig[t].add((int(a),int(b))); cross[t].add(int(nc))

    result={
      "density":{
        "discovery_e_counts":dict(Counter(map(int,e[:1000]))),
        "holdout_e_counts":dict(Counter(map(int,e[1000:]))),
        "discovery_edges":d_edges,"holdout_edges":h_edges,
        "holdout_unseen_edges":sorted(set(h_edges)-set(d_edges)),
        "half_rule_plus_viol_2000":int(np.sum((e==1)&(r>=.5))),
        "half_rule_minus_viol_2000":int(np.sum((e==-1)&(r<=.5))),
        "quarter_rule_plus_holdout_viol":int(np.sum((e[1000:]==1)&(r[1000:]>=.25))),
        "quarter_rule_minus_holdout_viol":int(np.sum((e[1000:]==-1)&(r[1000:]<=.75))),
        "delta_tau_plus_delta_defect_minus_1_maxerr":float(np.max(np.abs(np.diff(tau)+np.diff(defect)-1))),
        "controls":controls
      },
      "signal":{
        "intercept_formula_maxerr":float(np.max(abs(S0-S0f))),
        "slope_formula_maxerr":float(np.max(abs(dS0-dS0f))),
        "positive_intercept_viol":int(np.sum(S0<=0)),
        "negative_slope_viol":int(np.sum(dS0>=0)),
        "quarter_wave_maxerr":float(max(errs["0.5"])),"half_wave_maxerr":float(max(errs["1"])),
        "full_wave_maxerr":float(max(errs["2"]))
      },
      "two_prime_passage":{
        "real_delta_gamma_maxerr":float(max(x[0] for x in re)),
        "real_phase_maxerr":float(max(x[1] for x in re)),
        "synthetic_delta_beta_maxerr":syn_db,"synthetic_delta_gamma_maxerr":syn_dg,
        "synthetic_phase_maxerr":syn_phase
      },
      "same_height_rank_law":{
        "character_matrix_det_formula_maxerr":float(rank_det_err),
        "critical_line_det_and_gram_maxabs":float(rank_on_max),
        "off_line_min_det_abs_grid":float(rank_off_min),
        "gram_det_equals_absdet_sq_maxerr":float(gram_err),
        "off_line_min_gram_det_grid":float(gram_off_min),
        "multiplicative_rectangle_formula_maxerr":float(rect_err),
        "semantic":"same-height reflected block has two-scale rank 1 at beta=1/2 and rank 2 for beta!=1/2"
      },
      "direct_local_falsification":{
        t:{"signal_transitions":[f"{a}{b}" for a,b in sorted(sig[t])],
           "cross_count_min":min(cross[t]),"cross_count_max":max(cross[t])}
        for t in sig
      }
    }
    args.out.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print(json.dumps(result["two_prime_passage"],indent=2))
if __name__=="__main__":
    main()
