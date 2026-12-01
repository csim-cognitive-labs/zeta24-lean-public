#!/usr/bin/env python3
"""Large-scale, provenance-aware log-time dataset for RHV6Fresh.

Produces full prime and zero catalogues, exact arithmetic on a log grid, and
spectral evaluations only when the requested work fits a declared budget.
No fake or fabricated zero ordinates. No RH or stationarity claim.
"""
import argparse, json, math, pathlib, hashlib
import numpy as np
import pandas as pd

def primes_to_count(count):
    if count < 1: raise ValueError('prime count must be positive')
    if count < 6: bound=20
    else:
        n=float(count); bound=int(n*(math.log(n)+math.log(math.log(n)))+100)
    while True:
        odd=np.ones(bound//2+1,dtype=np.bool_);odd[0]=False
        for p in range(3,math.isqrt(bound)+1,2):
            if odd[p//2]:odd[p*p//2::p]=False
        result=np.r_[np.array([2],dtype=np.int64),2*np.flatnonzero(odd)+1]
        result=result[result<=bound]
        if len(result)>=count:return result[:count]
        bound=int(bound*1.3)

def mangoldt(limit):
    # Prime-power spikes, no SPF array or per-integer Python loop.
    out=np.zeros(limit+1,dtype=np.float64)
    base=primes_to_limit(limit)
    for p in base:
        pp=int(p);lp=math.log(pp)
        while pp<=limit:
            out[pp]=lp
            if pp>limit//int(p):break
            pp*=int(p)
    return out

def primes_to_limit(bound):
    odd=np.ones(bound//2+1,dtype=np.bool_);odd[0]=False
    for p in range(3,math.isqrt(bound)+1,2):
        if odd[p//2]:odd[p*p//2::p]=False
    result=np.r_[np.array([2],dtype=np.int64),2*np.flatnonzero(odd)+1]
    return result[result<=bound]

def read_zeros(path,n):
    if not path:raise ValueError('--zeros-csv is required: no fabricated zeros')
    z=pd.read_csv(path,nrows=n)
    if 'gamma' not in z.columns:raise ValueError('zeros CSV requires gamma')
    if len(z)<n:raise ValueError(f'only {len(z)} zeros supplied, requested {n}')
    if 'beta' not in z.columns:raise ValueError('zeros CSV requires explicit beta; do not silently assume RH')
    gamma=z.gamma.to_numpy(dtype=np.float64);beta=z.beta.to_numpy(dtype=np.float64)
    if not(np.all(np.isfinite(gamma)) and np.all(np.isfinite(beta)) and np.all(gamma>0) and np.all((beta>0)&(beta<1)) and np.all(np.diff(gamma)>=0)):
        raise ValueError('invalid or unsorted zero catalogue')
    return z,beta,gamma

def spectral_block(u,beta,gamma,zero_block=256,time_block=128):
    """Exact finite conjugate-pair sum, numerically blockwise; O(K*N) work."""
    psi=np.zeros(len(u));ein=np.zeros(len(u))
    for t in range(0,len(u),time_block):
        v=u[t:t+time_block,None];x=np.exp(v)
        ps=np.zeros(len(v));es=np.zeros(len(v))
        for k in range(0,len(gamma),zero_block):
            rho=(beta[k:k+zero_block]+1j*gamma[k:k+zero_block])[None,:]
            xr=np.exp(v*rho)
            ps+=-2*np.real(np.sum(xr/rho,axis=1))
            es+=-2*np.real(np.sum((x*xr-1)/(rho*(rho+1))-(x-1)/rho,axis=1))
        psi[t:t+len(v)]=ps;ein[t:t+len(v)]=es
    return psi,ein

def write(df,path,fmt):
    if fmt=='parquet':df.to_parquet(path.with_suffix('.parquet'),index=False)
    else:df.to_csv(path.with_suffix('.csv.gz'),index=False,compression='gzip')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--prime-count',type=int,default=2_000_000)
    p.add_argument('--zero-count',type=int,default=2_000_000)
    p.add_argument('--zeros-csv',required=True)
    p.add_argument('--zero-provenance',required=True,help='Certification source/version, stored verbatim')
    p.add_argument('--du',type=float,default=.001)
    p.add_argument('--grid-points',type=int,default=0,help='0 means full uniform grid to largest prime')
    p.add_argument('--spectral-zero-count',type=int,default=0,help='0 skips spectral evaluation; full catalogue still exported')
    p.add_argument('--spectral-max-operations',type=int,default=100_000_000)
    p.add_argument('--format',choices=['csv','parquet'],default='csv')
    p.add_argument('--out',default='output_large')
    a=p.parse_args()
    if a.du<=0 or a.prime_count<1 or a.zero_count<1:raise ValueError('invalid counts or du')
    out=pathlib.Path(a.out);out.mkdir(parents=True,exist_ok=True)
    primes=primes_to_count(a.prime_count)
    zeros,beta,gamma=read_zeros(a.zeros_csv,a.zero_count)
    write(pd.DataFrame({'rank':np.arange(1,len(primes)+1),'prime':primes}),out/'primes',a.format)
    write(zeros,out/'zeros',a.format)
    limit=int(primes[-1]);lam=mangoldt(limit)
    psi=np.cumsum(lam);npsi=np.cumsum(np.arange(limit+1,dtype=np.float64)*lam)
    if a.grid_points>0:
        u=np.linspace(math.log(2),math.log(limit),a.grid_points)
    else:
        u=np.arange(math.log(2),math.log(limit),a.du)
        if not len(u) or u[-1]<math.log(limit):u=np.r_[u,math.log(limit)]
    x=np.exp(u);m=np.minimum(np.floor(x).astype(np.int64),limit)
    rank=np.searchsorted(primes,x,side='right')
    # S orientation is endpoint-telescoping of prime states; no mean-zero assertion.
    states=np.where(primes%6==1,1,np.where(primes%6==5,-1,0))
    s=np.zeros(len(u));valid=rank>0
    s[valid]=(states[rank[valid]-1]-states[0])/2
    E=x*psi[m]-npsi[m]-(x*x-1)/2
    gaps=np.diff(primes).astype(float)
    Q=np.r_[0,np.cumsum(gaps*gaps/(2*primes[:-1]))]
    # Proxy W deliberately omitted: project's canonical Mertens remainder needed.
    frame=pd.DataFrame({'time_step':np.arange(len(u)),'u':u,'x':x,'prime_rank':rank,
        'S_orient':s,'Q_quad':Q[np.maximum(rank-1,0)],'E_exact':E,
        'E_norm_target':E/x**1.5,'psi_exact':psi[m]})
    spec_count=a.spectral_zero_count
    if spec_count:
        if spec_count>a.zero_count:raise ValueError('spectral count exceeds zero count')
        work=len(u)*spec_count
        if work>a.spectral_max_operations:
            raise ValueError(f'spectral work {work:,} > budget {a.spectral_max_operations:,}; use a validated fast algorithm or smaller spectral subset')
        ps,es=spectral_block(u,beta[:spec_count],gamma[:spec_count])
        frame['Psi_spectral_finite_real']=ps
        frame['E_spectral_finite_norm']=es/x**1.5
    write(frame,out/'timesfm_multichannel',a.format)
    n=len(frame);splits={'train':[0,int(.7*n)],'validation':[int(.7*n),int(.85*n)],'test':[int(.85*n),n]}
    meta={'prime_count':len(primes),'zero_count':len(zeros),'max_prime':limit,'grid_points':n,
        'du_requested':a.du,'spectral_zero_count':spec_count,'spectral_work':n*spec_count,
        'zero_provenance':a.zero_provenance,'zero_input_sha256':hashlib.sha256(pathlib.Path(a.zeros_csv).read_bytes()).hexdigest(),
        'splits':splits,'warnings':['Zero certification is external and must be verified against provenance',
        'No assumption of strict stationarity or bounded E/x^1.5','Finite spectral sum is not the full explicit formula',
        'W_abel not exported until canonical Mertens remainder is defined',
        'Two million zero ordinates require a real input catalogue; none generated synthetically']}
    (out/'metadata.json').write_text(json.dumps(meta,indent=2))
    print(json.dumps({k:meta[k] for k in ('prime_count','zero_count','max_prime','grid_points','spectral_zero_count')},indent=2))
if __name__=='__main__':main()