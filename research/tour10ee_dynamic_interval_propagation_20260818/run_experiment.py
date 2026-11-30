from __future__ import annotations
import json, math
from pathlib import Path
import numpy as np
import mpmath as mp

SEED=20260818
rng=np.random.default_rng(SEED)
mp.mp.dps=30
OUT=Path(__file__).with_name("results.json")

def primes_upto(n:int)->np.ndarray:
    sieve=bytearray(b"\x01")*(n+1)
    sieve[:2]=b"\x00\x00"
    for p in range(2,int(n**0.5)+1):
        if sieve[p]:
            s=p*p
            sieve[s:n+1:p]=b"\x00"*(((n-s)//p)+1)
    return np.flatnonzero(np.frombuffer(sieve,dtype=np.uint8)).astype(np.int64)

P=primes_upto(5_000_000)
mods=P%6
sigma=np.zeros(len(P),dtype=np.int8)
sigma[mods==1]=1
sigma[mods==5]=-1
a,b=sigma[:-1],sigma[1:]
codes=np.full(len(a),-1,dtype=np.int8)
codes[(a==1)&(b==1)]=0
codes[(a==1)&(b==-1)]=1
codes[(a==-1)&(b==1)]=2
codes[(a==-1)&(b==-1)]=3
prefix=np.zeros((len(P),4),dtype=np.int32)
for c in range(4):
    prefix[1:,c]=np.cumsum(codes==c)

gam=np.array([float(mp.im(mp.zetazero(k))) for k in range(1,101)])
dg=np.diff(gam)

def stats(v):
    v=np.asarray(v,float)
    return {"min":float(np.min(v)),"median":float(np.median(v)),"max":float(np.max(v)),
            "p10":float(np.quantile(v,.1)),"p90":float(np.quantile(v,.9))}

def nearest_indices(xs):
    xs=np.asarray(xs,float)
    j=np.searchsorted(P,xs)
    j=np.clip(j,1,len(P)-1)
    l=j-1
    choose=np.abs(P[j]-xs)<np.abs(P[l]-xs)
    return np.where(choose,j,l)

def endpoint_score(R, expected:str, samples=800, seed=0):
    lo=np.searchsorted(P,1000)
    hi=np.searchsorted(P,5_000_000/R)-1
    if hi<=lo+10:return None
    rr=np.random.default_rng(seed)
    idx=rr.choice(np.arange(lo,hi+1),size=min(samples,hi-lo+1),replace=False)
    q=nearest_indices(P[idx]*R)
    mask=(sigma[idx]!=0)&(sigma[q]!=0)&(q>idx)
    idx,q=idx[mask],q[mask]
    same=float(np.mean(sigma[idx]==sigma[q]))
    score=same if expected=="same" else 1-same
    return score, float(np.median(np.abs(np.log(P[q]/P[idx])-math.log(R)))), float(np.median(q-idx))

def endpoint_control(scales, expected, perturb=0.01):
    rows=[]
    for i,R in enumerate(scales):
        if R*1000>5_000_000:continue
        ex=endpoint_score(float(R),expected,800,100+i)
        if ex is None:continue
        ctr=[]
        for c,e in enumerate([-perturb,-perturb/2,perturb/2,perturb]):
            v=endpoint_score(float(R*math.exp(e)),expected,800,5000+i*10+c)
            if v:ctr.append(v[0])
        if ctr:rows.append((ex[0],float(np.mean(ctr)),ex[1],ex[2]))
    z=np.asarray(rows,float)
    return {"n_scales":len(rows),"median_exact_score":float(np.median(z[:,0])),
            "median_perturbed_score":float(np.median(z[:,1])),
            "mean_exact_minus_control":float(np.mean(z[:,0]-z[:,1])),
            "exact_better_fraction":float(np.mean(z[:,0]>z[:,1])),
            "median_nearest_prime_log_error":float(np.median(z[:,2])),
            "median_prime_index_span":float(np.median(z[:,3]))}

def feature_distance(R, samples=600, seed=0):
    lo=np.searchsorted(P,1000)
    hi=np.searchsorted(P,5_000_000/(R*R))-1
    if hi<=lo+10:return None
    rr=np.random.default_rng(seed)
    idx=rr.choice(np.arange(lo,hi+1),size=min(samples,hi-lo+1),replace=False)
    j=nearest_indices(P[idx]*R)
    k=nearest_indices(P[idx]*R*R)
    mask=(j>idx+2)&(k>j+2)
    idx,j,k=idx[mask],j[mask],k[mask]
    if len(idx)==0:return None
    c1=prefix[j]-prefix[idx]
    c2=prefix[k]-prefix[j]
    s1,s2=c1.sum(1),c2.sum(1)
    good=(s1>0)&(s2>0)
    f1=c1[good]/s1[good,None]
    f2=c2[good]/s2[good,None]
    if len(f1)==0:return None
    return float(np.median(np.abs(f1-f2).sum(1)))

def feature_control(scales, perturb_n=20):
    rr=np.random.default_rng(77)
    rows=[]
    indexed=[]
    for i,R in enumerate(scales):
        if R*R*1000>5_000_000:continue
        ex=feature_distance(float(R),600,77+i)
        if ex is None:continue
        ctr=[]
        for c in range(perturb_n):
            eps=rr.choice([-1,1])*rr.uniform(.002,.02)
            v=feature_distance(float(R*math.exp(eps)),600,77+10000+i*50+c)
            if v is not None:ctr.append(v)
        if ctr:
            cm=float(np.median(ctr))
            rows.append((ex,cm))
            indexed.append((i,ex,cm))
    z=np.asarray(rows,float)
    def subset(lo,hi):
        a=np.asarray([(e,c) for i,e,c in indexed if lo<=i<hi],float)
        if len(a)==0:return None
        return {"n":len(a),"exact_better_fraction":float(np.mean(a[:,0]<a[:,1])),
                "mean_exact_minus_control":float(np.mean(a[:,0]-a[:,1]))}
    return {"n_scales":len(rows),"median_exact_l1":float(np.median(z[:,0])),
            "median_perturbed_l1":float(np.median(z[:,1])),
            "mean_exact_minus_control":float(np.mean(z[:,0]-z[:,1])),
            "exact_better_fraction":float(np.mean(z[:,0]<z[:,1])),
            "first49":subset(0,49),"last50":subset(49,99)}

logP=np.log(P.astype(float))
cumlog=np.concatenate([[0.0],np.cumsum(logP)])
def theta(x):
    return float(cumlog[np.searchsorted(P,x,side="right")])
def psi_direct(x):
    idx=np.searchsorted(P,x,side="right")
    ps=P[:idx].astype(float)
    if len(ps)==0:return 0.0
    k=np.floor(np.log(x)/np.log(ps)+1e-12)
    return float(np.sum(np.log(ps)*k))

beat_half=np.exp(np.pi/dg)
beat_full=np.exp(2*np.pi/dg)
valid=[float(r) for r in beat_half if 1<r<50]
res=[]
for t in range(500):
    R=valid[rng.integers(len(valid))]
    xmax=5_000_000/R
    x=float(math.exp(rng.uniform(math.log(100),math.log(xmax))))
    lhs=psi_direct(R*x)-psi_direct(x)
    M=int(math.floor(math.log(R*x,2)))
    rhs=sum(theta((R*x)**(1/m))-theta(x**(1/m)) for m in range(1,M+1))
    res.append(abs(lhs-rhs))

def terminal_static_gap(c,R=11/5):
    return R**c-R**(-c)
profiles={
    "constant_d_0p1":np.full(100,.1),
    "linear_minus0p1_to_plus0p1":np.linspace(-.1,.1,100),
    "alternating_pm0p1":np.array([.1 if i%2==0 else -.1 for i in range(100)])
}
dyn={}
for name,d in profiles.items():
    dd=np.diff(d)
    L=2*np.pi/dg
    defect=np.abs(2*dd*L)
    dyn[name]={"max_abs_log_magnitude_ratio":float(np.max(defect)),
               "median_abs_log_magnitude_ratio":float(np.median(defect)),
               "all_dynamic_equal":bool(np.all(defect<1e-14))}
dyn["constant_d_0p1"]["terminal_static_offdiag_gap_on_11_over_5"]=float(terminal_static_gap(.1))

out={
 "data":{"prime_count":int(len(P)),"prime_max":int(P[-1]),"zero_count":100,
         "gamma_first":float(gam[0]),"gamma_last":float(gam[-1])},
 "E10EE_1_kinematics":{
   "angular_speed_m1_gamma":stats(gam),
   "single_contact_halfturn_log_step_pi_over_gamma":stats(np.pi/gam),
   "single_contact_halfturn_local_scale_exp_pi_over_gamma":stats(np.exp(np.pi/gam)),
   "single_contact_fullturn_local_scale_exp_2pi_over_gamma":stats(np.exp(2*np.pi/gam)),
   "successive_height_gap":stats(dg),
   "beat_halfturn_log_step_pi_over_DeltaGamma":stats(np.pi/dg),
   "beat_halfturn_local_scale":stats(beat_half),
   "beat_fullturn_local_scale":stats(beat_full),
   "exact_floor_invariance":"global u step for floor m is m*L; local prime coordinate y=exp(u/m) therefore scales by exp(L), independent of m."
 },
 "E10EE_2_endpoint_grammar_controls":{
   "single_half_expected_flip":endpoint_control(np.exp(np.pi/gam),"flip"),
   "single_full_expected_same":endpoint_control(np.exp(2*np.pi/gam),"same"),
   "beat_half_expected_flip":endpoint_control(beat_half,"flip"),
   "beat_full_expected_same":endpoint_control(beat_full,"same"),
   "verdict":"No pointwise state transport enrichment at zero-derived scales versus nearby perturbed scales."
 },
 "E10EE_3_beat_interval_profile_recurrence":{
   "half_beat":feature_control(beat_half),
   "full_beat":feature_control(beat_full),
   "verdict":"Half-beat none. Full-beat has a tiny ~0.2% profile-distance improvement, same sign in both halves of the zero-gap set; WEAK_NUMERIC_HINT_ONLY, far too small for promotion and requires larger independent holdout."
 },
 "E10EE_4_chebyshev_floor_resolved_motion":{
   "tests":500,"max_abs_float_residual":float(max(res)),
   "median_abs_float_residual":float(np.median(res)),
   "identity":"psi(Rx)-psi(x) = sum_m [theta((Rx)^(1/m))-theta(x^(1/m))], with each floor moving by log(R)/m.",
   "verdict":"CONFIRMED numeric control of existing exact Chebyshev tower identity on moving two-border intervals."
 },
 "E10EE_5_dynamic_four_member_rectangle":{
   "formula":"For rho_j=1/2+d_j+i gamma_j and rho_{j+1}, choose L=2pi/(Delta gamma). Translation u->u+L gives the same phase to both heights; reflected branches have reciprocal radial multipliers. Equality of the two vertical reflected gains iff d_{j+1}=d_j.",
   "profiles":dyn,
   "countermodel":"d_j=c!=0 for every height satisfies every dynamic adjacent-height equality but violates static oriented fidelity. Therefore the dynamic law is strictly weaker than the terminal RH socket in this algebraic model.",
   "verdict":"PRIMARY NONTERMINAL DYNAMIC RIGIDITY CANDIDATE."
 },
 "E10EE_6_synthesis":{
   "prime_dynamic_object":"Let B_j=exp(2pi/DeltaGamma_j). On harmonic floor m, a full relative beat requires global log-step m*log(B_j), so x scales by B_j^m; in the floor-local prime coordinate y=x^(1/m), the interval ratio is exactly B_j, independent of m. Compare consecutive local intervals (y,B_j*y] and (B_j*y,B_j^2*y].",
   "next_lock":"Derive member-sensitive covariance of the Chebyshev/tower interval carrier under this beat translation before tsum. If it forces d_{j+1}=d_j, combine propagation with the existing reversal/reflection symmetry to seek an anchor forcing the constant defect to be zero."
 }
}
OUT.write_text(json.dumps(out,indent=2),encoding="utf-8")
print(json.dumps(out["E10EE_5_dynamic_four_member_rectangle"],indent=2))
