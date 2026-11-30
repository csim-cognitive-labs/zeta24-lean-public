#!/usr/bin/env python3
"""E-XXX-TimeFMPatternMatching: reproducible prime/spectral log-time dataset.

No RH claim, no synthetic OFF zero passed off as genuine. Optional zeros CSV
must have columns gamma,beta (beta defaults to 0.5 if omitted); supplied zeros
are treated as certified ONLY if their provenance is documented externally.

Usage:
 python generate.py --x-max 1000000 --du .001 --out ./output
 python generate.py --zeros-csv verified_zeros.csv --k 1000 --out ./output
"""
import argparse, json, math, pathlib
import numpy as np
import pandas as pd

FIRST_GAMMAS = [14.134725141734693,21.022039638771555,25.01085758014569,
30.424876125859513,32.93506158773919,37.58617815882567,
40.918719012147495,43.327073280914999,48.00515088116716,49.77383247767230]

def prime_power_data(limit):
    # Smallest-prime-factor sieve: integer arithmetic, not floating primality.
    spf=np.zeros(limit+1,dtype=np.int32)
    for p in range(2,math.isqrt(limit)+1):
        if spf[p]==0:
            spf[p]=p
            for n in range(p*p,limit+1,p):
                if spf[n]==0: spf[n]=p
    lam=np.zeros(limit+1,dtype=np.float64)
    primes=[]
    for n in range(2,limit+1):
        if spf[n]==0:
            primes.append(n); lam[n]=math.log(n)
        else:
            p=int(spf[n]); m=n
            while m%p==0:m//=p
            if m==1:lam[n]=math.log(p)
    return np.asarray(primes,dtype=np.int64),lam

def zero_data(path,k):
    if path:
        z=pd.read_csv(path)
        if 'gamma' not in z:raise ValueError('zeros CSV requires gamma')
        gamma=z.gamma.to_numpy(dtype=float)[:k]
        beta=z.beta.to_numpy(dtype=float)[:k] if 'beta' in z else np.full(len(gamma),.5)
        source=str(path)
    else:
        gamma=np.array(FIRST_GAMMAS[:k],dtype=float)
        beta=np.full(len(gamma),.5)
        source='embedded first 10 approximate ordinates; NOT a certification file'
    if np.any(gamma<=0) or np.any((beta<=0)|(beta>=1)):
        raise ValueError('zeros must satisfy gamma>0 and 0<beta<1')
    return beta,gamma,source

def spectral(u,beta,gamma,chunk=512):
    # For real arithmetic signal include conjugates: -2 Re sum x^rho/rho.
    # For E(x)=int_1^x(psi(t)-t)dt integrate each zero term exactly:
    # -2 Re sum [(x^(rho+1)-1)/(rho*(rho+1))-(x-1)/rho].
    # The integral of the entire explicit formula also contains nonzero
    # trivial-zero, constant and endpoint corrections; this is only the
    # nontrivial-zero contribution, not E(x) itself.
    psi=np.zeros(len(u)); eint=np.zeros(len(u))
    for j in range(0,len(u),chunk):
        v=u[j:j+chunk,None]; x=np.exp(v)
        rho=(beta+1j*gamma)[None,:]
        xr=np.exp(v*rho)
        psi[j:j+chunk]=-2*np.real(np.sum(xr/rho,axis=1))
        term=(x*xr-1)/(rho*(rho+1))-(x-1)/rho
        eint[j:j+chunk]=-2*np.real(np.sum(term,axis=1))
    return psi,eint

def build(args):
    out=pathlib.Path(args.out);out.mkdir(parents=True,exist_ok=True)
    if args.x_max<4:raise ValueError('x-max must be >=4')
    if args.du<=0:raise ValueError('du must be positive')
    u=np.arange(math.log(2),math.log(args.x_max)+1e-12,args.du)
    if u[-1]<math.log(args.x_max)-1e-10:u=np.append(u,math.log(args.x_max))
    x=np.exp(u)
    primes,lam=prime_power_data(args.x_max)
    psi_prefix=np.cumsum(lam)
    nlam_prefix=np.cumsum(np.arange(len(lam))*lam)
    m=np.minimum(np.floor(x).astype(np.int64),args.x_max)
    # Exact real-x identity: E(x)=x*sum_{n<=x}Lambda(n)-sum nLambda(n)-(x²-1)/2
    E=x*psi_prefix[m]-nlam_prefix[m]-(x*x-1)/2
    Enorm=E/x**1.5
    idx=np.searchsorted(primes,x,side='right')-1
    # Orientation of transition 1<->5; 11 and 55 contribute zero,
    # 15 and 51 opposite signs. Telescopes to a bounded endpoint difference.
    states=np.where(primes%6==1,1,np.where(primes%6==5,-1,0))
    orientation=np.zeros(len(primes));
    orientation[1:]=(states[1:]-states[:-1])/2
    orient_cum=np.cumsum(orientation)
    S=np.where(idx>=0,orient_cum[np.maximum(idx,0)],0)
    # W/Q require an explicit R_n convention. Choose R_n=log(p_n)-log(p_0)
    # as a documented exploratory proxy; do NOT label it Mertens remainder.
    gaps=np.diff(primes).astype(float)
    R=np.log(primes.astype(float)/float(primes[0]))
    Wprime=np.zeros(len(primes));Qprime=np.zeros(len(primes))
    # Abel identity: p_(m-1) R_(m-1) - sum_{n=0}^{m-2} g_n R_n
    Wprime[1:]=primes[1:]*R[1:]-np.cumsum(gaps*R[:-1])
    Qprime[1:]=np.cumsum(gaps*gaps/(2*primes[:-1]))
    W=np.where(idx>=0,Wprime[np.maximum(idx,0)],0)
    Q=np.where(idx>=0,Qprime[np.maximum(idx,0)],0)
    beta,gamma,zsrc=zero_data(args.zeros_csv,args.k)
    psi_spec,e_spec=spectral(u,beta,gamma)
    # OFF perturbation: replacement of one ON conjugate pair, not addition
    # of an unpaired positive-frequency complex term.
    b0=.5;g0=float(gamma[0]);boff=b0+args.delta
    if boff>=1:raise ValueError('delta must satisfy 0<delta<0.5')
    onpsi,one=spectral(u,np.array([b0]),np.array([g0]))
    offpsi,offe=spectral(u,np.array([boff]),np.array([g0]))
    psi_off=psi_spec-onpsi+offpsi
    e_off=e_spec-one+offe
    # User-proposed half-scale transform preserved as exploratory diagnostic;
    # it is NOT asserted to be an exact arithmetic recurrence.
    half_x=x/2
    half_m=np.floor(half_x).astype(np.int64)
    half_E=half_x*psi_prefix[half_m]-nlam_prefix[half_m]-(half_x*half_x-1)/2
    delta_half=E-3*x*x/8-half_E/2
    df=pd.DataFrame(dict(time_step=np.arange(len(u)),u=u,x=x,
        prime_rank=idx+1,last_prime=np.where(idx>=0,primes[np.maximum(idx,0)],0),
        S_orient=S,W_abel_proxy=W,Q_quad=Q,E_exact=E,E_norm_target=Enorm,
        psi_exact=psi_prefix[m],Psi_spectral_ON_real=psi_spec,
        E_spectral_ON_integrated_norm=e_spec/x**1.5,
        Psi_spectral_OFF_counterfactual=psi_off,
        E_spectral_OFF_counterfactual_norm=e_off/x**1.5,
        delta_E_halfscale_diagnostic=delta_half))
    df.to_csv(out/'timesfm_multichannel.csv',index=False,float_format='%.15g')
    # One row per timestamp/channel; useful for univariate TimesFM batching.
    cols=['S_orient','W_abel_proxy','Q_quad','E_norm_target',
          'Psi_spectral_ON_real','E_spectral_ON_integrated_norm',
          'Psi_spectral_OFF_counterfactual','E_spectral_OFF_counterfactual_norm']
    df[['time_step','u']+cols].melt(id_vars=['time_step','u'],var_name='series_id',value_name='value').to_csv(
        out/'timesfm_long.csv',index=False,float_format='%.15g')
    # Chronological splits only; no random split leakage.
    n=len(df);train=int(.7*n);val=int(.85*n)
    splits={'train':[0,train],'validation':[train,val],'test':[val,n]}
    (out/'splits.json').write_text(json.dumps(splits,indent=2))
    metadata=dict(experiment='E-XXX-TimeFMPatternMatching',x_max=args.x_max,
        du=args.du,n_samples=n,n_primes=len(primes),n_zeros=len(gamma),
        zero_source=zsrc,delta_off=args.delta,splits=splits,
        warnings=['E/x^1.5 boundedness and strict stationarity are not established by RH',
        'OFF is synthetic and is not a zeta zero',
        'W_abel_proxy uses a declared proxy R_n; substitute the canonical project Mertens remainder before claims',
        'S_orient boundedness is algebraic telescoping; its long-run mean is not asserted zero',
        'The half-scale formula is diagnostic, not a proved identity',
        'Finite spectral sums are truncated and are not the full explicit formula',
        'Forecasting gain is association, not causal proof'])
    (out/'metadata.json').write_text(json.dumps(metadata,indent=2,ensure_ascii=False))
    print(json.dumps({'output':str(out),'samples':n,'primes':len(primes),'zeros':len(gamma)},indent=2))

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--x-max',type=int,default=1000000)
    ap.add_argument('--du',type=float,default=.001)
    ap.add_argument('--zeros-csv',type=str,default=None)
    ap.add_argument('--k',type=int,default=10)
    ap.add_argument('--delta',type=float,default=.1)
    ap.add_argument('--out',default='output')
    build(ap.parse_args())
if __name__=='__main__':main()