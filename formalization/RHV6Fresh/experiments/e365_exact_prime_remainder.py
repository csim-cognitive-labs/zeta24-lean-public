#!/usr/bin/env python3
"""E365: exact finite Chebyshev arithmetic versus fixed finite signals."""
import json, math
from pathlib import Path
import numpy as np
from e364_fixed_spectral_windows import ROOT, load_windows, TS, q_signal

def von_mangoldt_upto(n):
    lp=np.zeros(n+1,dtype=np.int64); sieve=bytearray(b'\1')*(n+1); sieve[:2]=b'\0\0'
    for p in range(2,int(n**.5)+1):
        if sieve[p]: sieve[p*p:n+1:p]=b'\0'*(((n-p*p)//p)+1)
    for p in range(2,n+1):
        if sieve[p]:
            m=p
            while m<=n:
                lp[m]=p; m*=p
    return np.log(np.maximum(lp,1.0))

def run():
    p,g=load_windows(); lp=von_mangoldt_upto(int(p[-1])); psi=np.cumsum(lp)
    rows=[]
    for j in range(100):
        a,b=j*5000,(j+1)*5000; xa,xb=int(p[a]),int(p[b])
        ra=float(psi[xa]-xa); rb=float(psi[xb]-xb)
        rows.append({'window':j+1,'x_left':xa,'x_right':xb,'psi_left':float(psi[xa]),'psi_right':float(psi[xb]),'R_left':ra,'R_right':rb,'R_delta':rb-ra,'F_left':ra/math.sqrt(xa),'F_right':rb/math.sqrt(xb),'Q12_left':q_signal(math.log(xa),TS[:12]),'Q36_right':q_signal(math.log(xb),TS[:36])})
    out={'experiment':'E365','definitions':'theta=sum prime logs; psi=sum prime-power logs via von Mangoldt sieve; Rpsi=psi-x; F=Rpsi/sqrt(x)','rows':rows,'status':'exact finite arithmetic computation; fixed zero sums are only truncations and are not identified with Rpsi'}
    (ROOT/'e365_results.json').write_text(json.dumps(out,indent=2)+'\n'); return out
if __name__=='__main__': print(json.dumps({'rows':len(run()['rows'])}))
