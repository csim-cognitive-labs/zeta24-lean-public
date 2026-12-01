#!/usr/bin/env python3
"""Scan all 2,001,052 user-provided zeta ordinates, not just the first 5,000.
Usage: python e_2million_zeros_grammar_phase.py --zeros /path/to/zero
Requires numpy; creates CSV outputs; no assumption of index correspondence
between prime gaps and zeta zeros.
"""
import argparse, csv, hashlib, math
from pathlib import Path
import numpy as np
def primes(n):
    lim=60000; sieve=np.ones(lim+1,dtype=bool);sieve[:2]=False
    for p in range(2,math.isqrt(lim)+1):
        if sieve[p]:sieve[p*p::p]=False
    return np.flatnonzero(sieve)[np.flatnonzero(sieve)>=5][:n+1]
def probe(z,frequencies):
    out=np.zeros(len(frequencies),dtype=complex)
    for j,f in enumerate(frequencies):
        for start in range(0,len(z),100000):
            out[j]+=np.exp(1j*f*z[start:start+100000]).sum()
    return out/len(z)
def write(path,records):
    with open(path,"w",newline="") as f:
        w=csv.DictWriter(f,fieldnames=list(records[0]));w.writeheader();w.writerows(records)
def main():
    a=argparse.ArgumentParser();a.add_argument("--zeros",required=True);a.add_argument("--out",default="two_million_phase_results");o=a.parse_args()
    z=np.loadtxt(o.zeros);assert len(z)==2001052 and np.all(np.diff(z)>0)
    sha=hashlib.sha256(Path(o.zeros).read_bytes()).hexdigest()
    assert sha=="2ef7b752c2f17405222e670a61098250c8e4e09047f823f41e2b41a7b378e7c6"
    out=Path(o.out);out.mkdir(exist_ok=True,parents=True)
    ps=primes(5000);assert len(ps)==5001 and ps[-1]==48647
    kinds=[f"{p%6}->{q%6}" for p,q in zip(ps,ps[1:])]
    groups={k:[i for i,x in enumerate(kinds) if x==k] for k in ("1->1","1->5","5->1","5->5")}
    idx=sorted(set(i for ids in groups.values() for i in ids[:8]+[ids[j] for j in np.linspace(0,len(ids)-1,8,dtype=int)]))
    prime_samples=[5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,127,151,199,251,307,401,503,701]
    freqs=[("prime",p,math.log(p)) for p in prime_samples]+[("neighbor",p+1,math.log(p+1)) for p in prime_samples]+[("gap",i+1,math.log(ps[i+1]/ps[i])) for i in idx]
    rows=[]
    for label,subset in (("all",z),("first_100k",z[:100000]),("around_1m",z[950000:1050000]),("last_100k",z[-100000:])):
        for (kind,key,f),v in zip(freqs,probe(subset,[x[2] for x in freqs])):
            rows.append(dict(window=label,kind=kind,key=key,frequency=f,real=v.real,imag=v.imag,modulus=abs(v),sample_size=len(subset)))
    write(out/"spectral_probes.csv",rows)
    spacings=[]
    for start in (0,450000,950000,1450000,1900000):
        d=np.diff(z[start:start+100001]);spacings.append(dict(start_rank=start+1,end_rank=start+100001,mean_gap=d.mean(),median_gap=np.median(d),normalized_std=d.std()/d.mean(),min_gap=d.min(),max_gap=d.max()))
    write(out/"spacing_windows.csv",spacings)
    summaries=[]
    for n in (500,1000,2500,4539,5000):
        count={k:kinds[:n].count(k) for k in groups}
        sums={k:sum(int(ps[i+1]-ps[i]) for i in range(n) if kinds[i]==k) for k in groups}
        inc=np.log(ps[1:n+1]/ps[:n])
        ratio=(sum(x for x,k in zip(inc,kinds) if k=="1->5")-sum(x for x,k in zip(inc,kinds) if k=="5->1"))/math.log(ps[n]/5)
        residue=(sums["1->5"]-4*count["1->5"]-sums["5->1"]+2*count["5->1"])//6
        summaries.append(dict(n=n,last_prime=int(ps[n]),cross_phase_ratio=ratio,cross_cell_residual=residue,**{"count_"+k:count[k] for k in groups},**{"sum_"+k:sums[k] for k in groups}))
    write(out/"grammar_prefixes.csv",summaries)
    print("all",len(z),"SHA256",sha,"first",z[0],"millionth",z[999999],"last",z[-1])
    print("median prime Fourier modulus",np.median([r["modulus"] for r in rows if r["window"]=="all" and r["kind"]=="prime"]))
    print("median neighbor Fourier modulus",np.median([r["modulus"] for r in rows if r["window"]=="all" and r["kind"]=="neighbor"]))
if __name__=="__main__":main()
