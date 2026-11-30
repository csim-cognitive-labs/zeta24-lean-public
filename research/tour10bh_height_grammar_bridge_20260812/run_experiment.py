import math, json, time, hashlib
from pathlib import Path
import numpy as np
import mpmath as mp
from scipy.signal import find_peaks

OUT=Path('/mnt/data/height_grammar_campaign')
OUT.mkdir(exist_ok=True)
SEED=20260812
rng=np.random.default_rng(SEED)
XMAX=20_000_000
NGRID=32768
KZERO=100
KFIT=20

# ---------- utilities ----------
def sieve(n):
    a=np.ones(n+1,dtype=np.bool_); a[:2]=False
    lim=int(math.isqrt(n))
    for p in range(2,lim+1):
        if a[p]: a[p*p:n+1:p]=False
    return np.flatnonzero(a).astype(np.int64)

def detrend(y,u):
    A=np.column_stack([np.ones_like(u),u])
    coef=np.linalg.lstsq(A,y,rcond=None)[0]
    return y-A@coef

def fourier_coef(y,u,g):
    return (2.0/len(u))*np.sum(y*np.exp(-1j*g*u))

def circ_dist(a,b):
    d=abs(a-b)%(2*math.pi)
    return min(d,2*math.pi-d)

def class_signals(primes, ugrid):
    p=primes[primes>3]
    left=p[:-1]; right=p[1:]
    gaps=right-left
    cls=(gaps%6).astype(np.int8)
    resid=gaps.astype(float)-np.log(left.astype(float))
    ur=np.log(right.astype(float))
    idx=np.searchsorted(ur,ugrid,side='right')
    Fs={}
    raw={}
    for c in (0,2,4):
        vals=np.where(cls==c,resid,0.0)
        cum=np.concatenate([[0.0],np.cumsum(vals)])
        s=cum[idx]
        raw[c]=s
        Fs[c]=detrend(s/np.sqrt(np.exp(ugrid)),ugrid)
    return Fs,raw,{'left':left,'right':right,'gaps':gaps,'cls':cls,'resid':resid,'du':np.log(right/left)}

def modes(Fs):
    return {
      'T':Fs[0]+Fs[2]+Fs[4],
      'B':2*Fs[0]-Fs[2]-Fs[4],
      'O':Fs[2]-Fs[4],
    }

def coeff_vector(Fs,u,g):
    return np.array([fourier_coef(Fs[c],u,g) for c in (0,2,4)],dtype=complex)

def ratio_vec(v):
    t=v.sum()
    return v/t if abs(t)>1e-15 else np.full(3,np.nan+1j*np.nan)

def mode_ratios(v):
    t=v.sum(); b=2*v[0]-v[1]-v[2]; o=v[1]-v[2]
    return b/t, o/t

def complex_disp(vals):
    vals=np.asarray(vals,dtype=complex)
    m=np.mean(vals)
    return float(np.sqrt(np.mean(np.abs(vals-m)**2))/max(abs(m),1e-15))

t0=time.time(); mp.mp.dps=40
zeros=[]
for k in range(1,KZERO+1):
    z=mp.zetazero(k)
    zeros.append(float(mp.im(z)))
zeros=np.array(zeros)
dgamma=np.diff(zeros)
zero_meta={
  'count':len(zeros),'strictly_increasing':bool(np.all(np.diff(zeros)>0)),
  'first10':zeros[:10].tolist(),'generation':'mpmath.zetazero, mp.dps=40',
  'seconds':time.time()-t0}

t0=time.time(); primes=sieve(XMAX); sieve_sec=time.time()-t0
umin=math.log(1e4); umax=math.log(XMAX)
u=np.linspace(umin,umax,NGRID)
Fs,raw,trans=class_signals(primes,u); M=modes(Fs)

win=np.hanning(NGRID)
y=M['T']
sp=np.abs(np.fft.rfft(y*win))**2
freq=np.fft.rfftfreq(NGRID,d=u[1]-u[0]); ga=2*math.pi*freq
sel=(ga>=8)&(ga<=250)
peaks,_=find_peaks(sp[sel])
gsel=ga[sel]; ssel=sp[sel]
top=peaks[np.argsort(ssel[peaks])[::-1][:120]]
top_g=gsel[top]
res=2*math.pi/(umax-umin)
blind=[]
for k,g in enumerate(zeros[:20]):
    q=top_g[np.argmin(np.abs(top_g-g))]
    blind.append({'k':k+1,'true':float(g),'peak':float(q),'abs_error':float(abs(q-g)),'within_half_resolution':bool(abs(q-g)<res/2)})
true_amp=np.array([abs(fourier_coef(y,u,g)) for g in zeros[:20]])
decoy_freq=(zeros[:20]+np.r_[zeros[1:20],zeros[19]+(zeros[19]-zeros[18])])/2
decoy_amp=np.array([abs(fourier_coef(y,u,g)) for g in decoy_freq])
E0={
 'u_range':[umin,umax],'x_range':[math.exp(umin),XMAX],'resolution_delta_gamma':res,
 'blind_first20':blind,
 'blind_within_half_resolution_count':sum(r['within_half_resolution'] for r in blind),
 'targeted_true_amp_median':float(np.median(true_amp)),
 'targeted_decoy_amp_median':float(np.median(decoy_amp)),
 'median_true_over_decoy':float(np.median(true_amp)/np.median(decoy_amp)),
 'first10_true_over_decoy':[float(a/b) for a,b in zip(true_amp[:10],decoy_amp[:10])],
}

NTR=min(200_000,len(trans['du']))
du=trans['du'][:NTR]
sumdu=float(np.sum(du)); sumdg=float(np.sum(dgamma))
lhs=float(np.sum(dgamma[:,None]*du[None,:]))
rhs=float(sumdg*sumdu)
E1={
 'n_zero_passages':len(dgamma),'n_prime_passages':NTR,
 'sum_dgamma':sumdg,'gamma_last_minus_first':float(zeros[-1]-zeros[0]),
 'sum_du':sumdu,'log_p_end_over_start':float(math.log(trans['right'][NTR-1]/trans['left'][0])),
 'double_sum_omega':lhs,'factorized_boundary_product':rhs,
 'double_sum_abs_error':abs(lhs-rhs),
 'collision_kernel_exact_statement':'dgamma=0 => Omega=0 and exp(i Omega)=1 for every prime passage',
}

edges=np.linspace(umin,umax,4)
windows=[]
for w in range(3):
    uw=np.linspace(edges[w],edges[w+1],8192)
    Fw,_,tw=class_signals(primes,uw)
    windows.append((uw,Fw,tw))

ratios={}
for w,(uw,Fw,tw) in enumerate(windows):
    ratios[w]=[]
    for g in zeros[:KFIT]:
        v=coeff_vector(Fw,uw,g)
        ratios[w].append(ratio_vec(v))
train=np.mean(np.array(ratios[0][:5]),axis=0)
errs=[]
for w in range(3):
  for k in range(5,KFIT):
    r=ratios[w][k]
    errs.append(float(np.linalg.norm(r-train)/max(np.linalg.norm(train),1e-15)))
allr=np.array([ratios[w][k] for w in range(3) for k in range(KFIT)])
spread=float(np.sqrt(np.mean(np.sum(np.abs(allr-np.mean(allr,axis=0))**2,axis=1))))
E2={
 'candidate':'fixed complex class-coupling vector r_c(gamma)=C_c(gamma)/C_T(gamma), independent of gamma and window',
 'train_first5_window1':[[float(z.real),float(z.imag)] for z in train],
 'heldout_relative_error_median':float(np.median(errs)),
 'heldout_relative_error_p90':float(np.quantile(errs,.9)),
 'global_complex_spread':spread,
 'exact_identity_supported':bool(max(errs)<1e-8),
 'reading':'Only this strict fixed-factorization form of SAME grammar is tested.'
}

sig_by_gamma=[]
for k,g in enumerate(zeros[:KFIT]):
    br=[]; orr=[]
    for w,(uw,Fw,tw) in enumerate(windows):
        v=coeff_vector(Fw,uw,g)
        b,o=mode_ratios(v); br.append(b); orr.append(o)
    sig_by_gamma.append({'k':k+1,'gamma':float(g),'disp_B_over_T':complex_disp(br),'disp_O_over_T':complex_disp(orr),
                         'B_over_T':[[float(z.real),float(z.imag)] for z in br],
                         'O_over_T':[[float(z.real),float(z.imag)] for z in orr]})
real_disp=np.array([max(r['disp_B_over_T'],r['disp_O_over_T']) for r in sig_by_gamma])
null_medians=[]
base_cls=trans['cls']; base_resid=trans['resid']; base_right=trans['right']
for rep in range(12):
    sh=base_cls.copy(); rng.shuffle(sh)
    rep_disp=[]
    for w in range(3):
        uw=windows[w][0]
        idx=np.searchsorted(np.log(base_right.astype(float)),uw,side='right')
        Fsh={}
        for c in (0,2,4):
            vals=np.where(sh==c,base_resid,0.0)
            cum=np.concatenate([[0.0],np.cumsum(vals)])
            ss=cum[idx]
            Fsh[c]=detrend(ss/np.sqrt(np.exp(uw)),uw)
        if w==0: rep_vals=[([],[]) for _ in range(KFIT)]
        for k,g in enumerate(zeros[:KFIT]):
            v=coeff_vector(Fsh,uw,g); b,o=mode_ratios(v)
            rep_vals[k][0].append(b); rep_vals[k][1].append(o)
    for k in range(KFIT): rep_disp.append(max(complex_disp(rep_vals[k][0]),complex_disp(rep_vals[k][1])))
    null_medians.append(float(np.median(rep_disp)))
E3={
 'candidate':'gamma-specific canonical grammar signature (B/T,O/T) stable across disjoint x-windows',
 'real_dispersion_median':float(np.median(real_disp)),
 'real_dispersion_p90':float(np.quantile(real_disp,.9)),
 'null_shuffled_class_dispersion_medians':null_medians,
 'null_median_of_medians':float(np.median(null_medians)),
 'real_better_than_all_nulls':bool(np.median(real_disp)<min(null_medians)),
 'per_gamma':sig_by_gamma,
}

NQ=min(300_000,len(trans['left']))
ulog=np.log(trans['left'][:NQ].astype(float)); clsq=trans['cls'][:NQ]
Q=np.empty((len(dgamma),3),dtype=complex)
for j,dg in enumerate(dgamma):
    ph=np.exp(1j*dg*ulog)
    for ci,c in enumerate((0,2,4)):
        Q[j,ci]=ph[clsq==c].mean()
real_rough=float(np.sum(np.linalg.norm(np.diff(Q,axis=0),axis=1)**2))
perm_rough=[]
for rep in range(1000):
    perm=rng.permutation(len(Q)); qq=Q[perm]
    perm_rough.append(float(np.sum(np.linalg.norm(np.diff(qq,axis=0),axis=1)**2)))
perm_rough=np.array(perm_rough)
L=np.empty((len(dgamma),3),dtype=complex)
for j,dg in enumerate(dgamma):
    ph=np.exp(1j*dg*trans['du'][:NQ])
    for ci,c in enumerate((0,2,4)):
        L[j,ci]=ph[clsq==c].mean()
E4={
 'candidate':'order of the 99 real height gaps is special in the canonical class-conditioned phase signature',
 'signature':'Q_j,c = mean_{prime passages of class c} exp(i DeltaGamma_j log p_n)',
 'ordered_roughness':real_rough,
 'permutation_roughness_mean':float(perm_rough.mean()),
 'permutation_roughness_sd':float(perm_rough.std()),
 'ordered_percentile_among_permutations':float(np.mean(perm_rough<=real_rough)),
 'ordered_z_vs_permutation':float((real_rough-perm_rough.mean())/perm_rough.std()),
 'interpretation_guard':'A low/high percentile is evidence of order structure only, not a proof or grammar identification.'
}

coll=np.ones(3,dtype=complex)
def modes_of_vec(v): return {'T':v.sum(),'B':2*v[0]-v[1]-v[2],'O':v[1]-v[2]}
collision_modes=modes_of_vec(coll)
ldist=np.linalg.norm(L-coll,axis=1)
near=[]
for dg in [1.0,0.1,0.01,0.001,0.0]:
    ph=np.exp(1j*dg*trans['du'][:NQ]); v=np.array([ph[clsq==c].mean() for c in (0,2,4)])
    mm=modes_of_vec(v)
    near.append({'dgamma':dg,'distance_to_collision':float(np.linalg.norm(v-coll)),
                 'abs_B':float(abs(mm['B'])),'abs_O':float(abs(mm['O'])),'abs_T':float(abs(mm['T']))})
E5={
 'collision_signature_local_kernel':[[1.0,0.0],[1.0,0.0],[1.0,0.0]],
 'collision_modes':{k:[float(v.real),float(v.imag)] for k,v in collision_modes.items()},
 'real_gap_min_distance_to_collision':float(ldist.min()),
 'real_gap_median_distance_to_collision':float(np.median(ldist)),
 'near_collision_sensitivity':near,
 'beta_blindness':'The height-only kernels depend on gamma or DeltaGamma only; two members with the same height but different beta are indistinguishable in this channel unless amplitude/identity information is retained.'
}

E6={
 'gate':'formalize only noncontroversial carrier identities unless E2/E3 provides a surviving grammar candidate',
 'lean_runtime_available':False,
 'formalizable_now':['DeltaGamma definition','DeltaLogPrime definition','Omega=product','mixed difference identity','telescoping on both axes','DeltaGamma=0 => Omega=0 => exp(i Omega)=1'],
 'grammar_candidate_ready_for_lean':bool(E2['exact_identity_supported'] or E3['real_better_than_all_nulls']),
}

summary={
 'seed':SEED,'generated_at_unix':time.time(),'xmax':XMAX,'prime_count':int(len(primes)),'sieve_seconds':sieve_sec,
 'zero_meta':zero_meta,'E0':E0,'E1':E1,'E2':E2,'E3':E3,'E4':E4,'E5':E5,'E6':E6,
}
(OUT/'RESULTS.json').write_text(json.dumps(summary,indent=2),encoding='utf-8')
lines=[]
for e in ['E0','E1','E2','E3','E4','E5','E6']:
    lines.append(f'## {e}\n```json\n'+json.dumps(summary[e],indent=2)[:12000]+'\n```\n')
(OUT/'REPORT.md').write_text('\n'.join(lines),encoding='utf-8')
print(json.dumps({
 'prime_count':len(primes),'zero_seconds':zero_meta['seconds'],'sieve_seconds':sieve_sec,
 'E0_true_decoy':E0['median_true_over_decoy'],'E0_blind':E0['blind_within_half_resolution_count'],
 'E2_med':E2['heldout_relative_error_median'],'E2_p90':E2['heldout_relative_error_p90'],'E2_exact':E2['exact_identity_supported'],
 'E3_real_med':E3['real_dispersion_median'],'E3_null_med':E3['null_median_of_medians'],'E3_better':E3['real_better_than_all_nulls'],
 'E4_percentile':E4['ordered_percentile_among_permutations'],'E4_z':E4['ordered_z_vs_permutation'],
 'E5_min_dist':E5['real_gap_min_distance_to_collision'],'E6_ready':E6['grammar_candidate_ready_for_lean']
},indent=2))
