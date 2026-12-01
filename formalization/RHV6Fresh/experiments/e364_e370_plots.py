#!/usr/bin/env python3
"""Three synchronized views for E364--E370."""
import json, math
from pathlib import Path
import numpy as np
from e364_fixed_spectral_windows import ROOT, load_windows, TS, q_signal

def run():
    try:
        import matplotlib.pyplot as plt
    except ImportError:
        return {'status':'matplotlib unavailable'}
    p,g=load_windows(); c=g%6; x=np.arange(1,101)
    er=json.loads((ROOT/'e365_results.json').read_text()); sr=json.loads((ROOT/'e364_results.json').read_text())
    fig,ax=plt.subplots(3,1,figsize=(12,11),sharex=True)
    for k in (0,2,4): ax[0].plot(x,[np.mean(c[(j)*5000:(j+1)*5000]==k) for j in range(100)],label=f'classe {k}')
    ax[0].set_ylabel('fréquence grammaticale'); ax[0].legend(); ax[0].set_title('Vue A — arithmétique / grammaire canonique mod 6')
    for n,col in zip((12,24,36),('C0','C1','C2')): ax[1].plot(x,[r[f'N{n}']['q_delta'] for r in sr['windows']],color=col,label=f'ΔQ{n}')
    ax[1].set_ylabel('variation du signal'); ax[1].legend(); ax[1].set_title('Vue B — signaux fixes')
    ax[2].plot(x,[r['R_delta'] for r in er['rows']],label='ΔRψ exact')
    ax[2].plot(x,[r['F_right'] for r in er['rows']],label='Rψ/√x au bord droit')
    ax[2].set_ylabel('résidu'); ax[2].set_xlabel('fenêtre de 5000 écarts'); ax[2].legend(); ax[2].set_title('Vue C — arithmétique exacte et échelle normalisée')
    fig.tight_layout(); fig.savefig(ROOT/'e364_e370_synchronized_views.png',dpi=150); plt.close(fig)
    return {'status':'generated','file':'e364_e370_synchronized_views.png'}
if __name__=='__main__': print(run())
