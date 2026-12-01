#!/usr/bin/env python3
"""E364--E370 common data layer: fixed finite zero signals on the E355 windows.

The finite spectral signal is deliberately kept separate from the exact arithmetic
remainder and from the infinite explicit formula.  The heights below are the first
36 published non-trivial zero ordinates, used as fixed control data only.
"""
from __future__ import annotations
import json, math
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent
WINDOW = 5000
TS = np.array([14.134725141734695,21.022039638771556,25.01085758014569,30.424876125859512,32.93506158773919,37.586178158825675,40.9187190121475,43.327073280915,48.00515088116716,49.7738324776723,52.970321477714464,56.44624769706339,59.34704400260235,60.83177852460981,65.1125440480816,67.07981052949417,69.54640171117398,72.0671576744819,75.70469069908393,77.1448400688748,79.33737502024937,82.91038085408603,84.73549298051705,87.42527461312523,88.80911120763446,92.49189927055849,94.65134404051989,95.87063422824531,98.83119421819369,101.31785100573138,103.72553804047834,105.44662305232609,107.1686111842764,111.02953554316967,111.87465917699264,114.32022091545271])

def primes_for_gaps(n: int) -> np.ndarray:
    limit = max(100, int(n*(math.log(n+10)+math.log(math.log(n+10)))+100))
    while True:
        s=bytearray(b"\1")*(limit+1); s[:2]=b"\0\0"
        for p in range(2,int(limit**.5)+1):
            if s[p]: s[p*p:limit+1:p]=b"\0"*(((limit-p*p)//p)+1)
        q=np.fromiter((i for i,x in enumerate(s) if x),dtype=np.int64)
        if len(q)>=n+2: return q[:n+2]
        limit*=2

def load_windows():
    p=primes_for_gaps(500000+2)[2:]
    gaps=np.diff(p)[:500000]
    return p,gaps

def q_signal(u, ts):
    """ON-line renormalized signal Q_N(u), with fixed coefficients 1/rho."""
    rho=.5+1j*ts
    return float((-2*np.real(np.sum(np.exp(1j*ts*u)/rho))))

def exact_signal(u, ts, beta=None):
    if beta is None: beta=np.full(len(ts),.5)
    rho=beta+1j*ts
    x=math.exp(u)
    return float(-2*np.real(np.sum(np.exp(rho*u)/rho)))

def contact(beta,t,k):
    return math.exp((math.atan(t/beta)+k*math.pi)/t)

def make_data():
    p,g=load_windows(); starts=np.arange(0,500000,WINDOW)
    rows=[]
    for j,a in enumerate(starts):
        b=a+WINDOW
        um,up=math.log(float(p[a])),math.log(float(p[b]))
        row={'window':j+1,'gap_start':int(a),'gap_end':int(b),'p_start':int(p[a]),'p_end':int(p[b]),'u_minus':um,'u_plus':up,'log_length':up-um,'phase_turns':(TS*(up-um)/(2*math.pi)).tolist()}
        for n in (12,24,36):
            t=TS[:n]; vals=np.array([q_signal(u,t) for u in np.linspace(um,up,129)])
            row[f'N{n}']={'q_left':q_signal(um,t),'q_right':q_signal(up,t),'q_delta':q_signal(up,t)-q_signal(um,t),'q_min':float(vals.min()),'q_max':float(vals.max()),'sign_changes':int(np.sum(vals[:-1]*vals[1:]<0)),'term_rms':float(np.sqrt(np.mean([q_signal(u,np.array([z]))**2 for u in np.linspace(um,up,129) for z in t])))}
        rows.append(row)
    out={'experiment':'E364','fixed_zeros':'first 36 ordinates, mpmath zetazero values recorded as control constants','windows':rows,'formula':'Q_N(u)=-2 Re sum exp(i*T_k*u)/(1/2+i*T_k)','status':'finite fixed-signal measurement; no inference about the infinite spectrum'}
    (ROOT/'e364_results.json').write_text(json.dumps(out,indent=2)+'\n')
    return p,g,out

if __name__=='__main__':
    _,_,o=make_data(); print(json.dumps({'windows':len(o['windows']),'zeros':[12,24,36]},indent=2))
