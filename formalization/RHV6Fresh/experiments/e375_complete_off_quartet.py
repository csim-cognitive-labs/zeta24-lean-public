#!/usr/bin/env python3
"""E375: synthetic complete quartets; not authenticated zeta data."""
import json, numpy as np
from e364_fixed_spectral_windows import ROOT, TS
def quartet_signal(u, beta, ts):
    rho=np.concatenate([beta+1j*ts, (1-beta)+1j*ts])
    return -2*np.real(np.sum(np.exp(rho[:,None]*u[None,:])/rho[:,None], axis=0))
def run():
    u=np.linspace(np.log(2e3),np.log(1e9),2000); rows=[]
    for beta in (.5,.49,.4888899,.48,.45,.4):
        t=TS[:12]
        off=quartet_signal(u,beta,t); onv=quartet_signal(u,.5,t)
        rows.append({'beta_scenario':beta,'max_signal_difference':float(np.max(np.abs(off-onv))),'rms_difference':float(np.sqrt(np.mean((off-onv)**2))),'classification':'synthetic scenario; not an authenticated OFF zero constellation'})
    out={'experiment':'E375','rows':rows,'quartet':'beta±iT and (1-beta)±iT represented in the real explicit contribution','omitted_complement':'not controlled by this finite experiment','conclusion':'finite ON/OFF signal separation does not prove or disprove a zeta zero'}
    (ROOT/'e375_results.json').write_text(json.dumps(out,indent=2)+'\n'); return out
if __name__=='__main__': run(); print('E375 written')
