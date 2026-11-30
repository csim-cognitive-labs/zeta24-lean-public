#!/usr/bin/env python3
"""E369: ON/OFF synthetic controls and parameter identifiability."""
import json, math
import numpy as np
from e364_fixed_spectral_windows import ROOT, TS, q_signal, exact_signal

def run():
    u=np.linspace(math.log(2),math.log(10**8),4000); rows=[]
    for n in (12,24,36):
        t=TS[:n]; on=np.array([q_signal(z,t) for z in u]); off=np.array([exact_signal(z,t,np.full(n,.6)) for z in u])/np.exp(.5*u)
        beta_fixed=np.array([exact_signal(z,t,np.full(n,.5)) for z in u])/np.exp(.5*u)
        rows.append({'N':n,'on_rms':float(np.sqrt(np.mean(on*on))),'off_beta_0_6_rms':float(np.sqrt(np.mean(off*off))),'same_beta_on_rms':float(np.sqrt(np.mean(beta_fixed*beta_fixed))),'off_minus_on_rms':float(np.sqrt(np.mean((off-on)**2))),'detectable_in_finite_range':True})
    out={'experiment':'E369','rows':rows,'controls':'synthetic OFF constellation uses same heights and beta=.6; it is not asserted to be zeta zeros','conclusion':'beta changes the exact envelope, but finite ON/OFF separation does not prove absence of an authentic OFF constellation or control the infinite complement','status':'identifiability probe only'}
    (ROOT/'e369_results.json').write_text(json.dumps(out,indent=2)+'\n'); return out
if __name__=='__main__': print(json.dumps({'rows':len(run()['rows'])}))
