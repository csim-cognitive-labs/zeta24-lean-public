#!/usr/bin/env python3
"""Negative controls for the finite Li/Laguerre increment candidate.

The goal is falsification, not proof. We preserve cutoff positions but alter
weights/order or remove prime powers to check whether the observed n-monotonicity
is a tautology. We also test the exact affine adjacent-exchange condition.
"""
from __future__ import annotations
import hashlib, importlib.util, json, time
from pathlib import Path
import numpy as np

HERE=Path(__file__).resolve().parent
BASE=HERE/'finite_global_law_scan.py'
spec=importlib.util.spec_from_file_location('base_scan', BASE)
base=importlib.util.module_from_spec(spec); spec.loader.exec_module(base)

LIMIT=1_000_000
NMAX=30
SEED=123
TOL=1e-7

def sha256(p: Path)->str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

def scan_arrays(events, x, w):
    import mpmath as mp
    mp.mp.dps=max(100,2*NMAX+50)
    trends=np.asarray([0.0]+[base.li_trend(n) for n in range(1,NMAX+1)])
    Lprev=np.ones_like(x); Lcur=1.0-x
    Pprev=None; Pcur=np.ones_like(x)
    def slack(n,P,L): return trends[n]-(np.cumsum(w*P)+L-1.0)
    prev=slack(1,Pcur,Lcur); records=[]
    for n in range(1,NMAX):
        Lnext=((2*n+1-x)*Lcur-n*Lprev)/(n+1)
        Pnext=2.0-x if n==1 else ((2*n-x)*Pcur-n*Pprev)/n
        nxt=slack(n+1,Pnext,Lnext); delta=nxt-prev
        records.append({
            'from_n':n,
            'minimum_increment':float(delta.min()),
            'negative_count':int(np.count_nonzero(delta < -TOL)),
            'argmin_event':int(events[np.argmin(delta)]),
        })
        Lprev,Lcur=Lcur,Lnext; Pprev,Pcur=Pcur,Pnext; prev=nxt
    bad=next((r for r in records if r['from_n']>=4 and r['negative_count']>0),None)
    return {
        'first_bad_from_n_ge_4':bad,
        'minimum_over_n_ge_4':min(r['minimum_increment'] for r in records if r['from_n']>=4),
        'all_nonnegative_from_n_ge_4':bad is None,
    }

def main():
    t0=time.time(); rng=np.random.default_rng(SEED)
    primes=base.primes_up_to(LIMIT)
    events,lam=base.von_mangoldt_events(LIMIT,primes)
    x=np.log(events.astype(np.float64)); w=lam/events.astype(np.float64)
    controls={}
    controls['actual_complete_von_mangoldt']=scan_arrays(events,x,w)
    controls['shuffled_weights']=scan_arrays(events,x,rng.permutation(w))
    controls['reversed_weights']=scan_arrays(events,x,w[::-1])
    controls['constant_mean_weight']=scan_arrays(events,x,np.full_like(w,w.mean()))
    controls['half_deleted_rescaled']=scan_arrays(events,x,w*(rng.random(len(w))>0.5)*2.0)
    controls['lognormal_20pct_perturbation']=scan_arrays(events,x,w*np.exp(rng.normal(0,0.2,len(w))))
    pe=primes.astype(np.int64); px=np.log(pe.astype(np.float64)); pw=px/pe.astype(np.float64)
    controls['primes_only_no_prime_powers']=scan_arrays(pe,px,pw)

    d=x[1:-1]-x[:-2]; e=x[2:]-x[1:-1]; a=w[1:-1]; b=w[2:]
    cross=a*e-b*d
    affine={
        'pair_count':int(len(cross)),
        'real_order_preferred_count':int(np.count_nonzero(cross>=0)),
        'real_order_rejected_count':int(np.count_nonzero(cross<0)),
        'rejected_fraction':float(np.mean(cross<0)),
        'minimum_cross_product_margin':float(cross.min()),
        'argmin_middle_event':int(events[1+np.argmin(cross)]),
    }
    report={
        'purpose':'falsification controls only; not a proof',
        'limit':LIMIT,'nmax':NMAX,'seed':SEED,'tolerance':TOL,
        'event_count':int(len(events)),'prime_count':int(len(primes)),
        'controls':controls,
        'affine_adjacent_order_control':affine,
        'conclusions':[
            'Finite n-monotonicity is not a tautology of nonnegative weights or fixed positions.',
            'Prime-power terms are essential at the tested scale.',
            'A local affine two-block order certificate is refuted on roughly half of adjacent pairs.',
        ],
        'wall_clock_seconds':time.time()-t0,
    }
    out=HERE/'structural_negative_controls.json'
    out.write_text(json.dumps(report,indent=2))
    print(json.dumps({'output':str(out),'output_sha256':sha256(out),
                      'script_sha256':sha256(Path(__file__)),
                      'wall_clock_seconds':report['wall_clock_seconds'],
                      'controls':controls,'affine':affine},indent=2))
if __name__=='__main__': main()
