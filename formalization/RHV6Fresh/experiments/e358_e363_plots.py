#!/usr/bin/env python3
"""Graphiques de synthèse E358–E363."""
import json
from pathlib import Path
R=Path(__file__).resolve().parent
try:
 import matplotlib.pyplot as plt
 d=json.loads((R/'e358_results.json').read_text()); W=d['windows']; x=range(1,len(W)+1)
 fig,ax=plt.subplots(figsize=(11,5))
 for k in ('0','2','4'): ax.plot(x,[w['families'][k]/5000 for w in W],label='classe '+k)
 ax.set(xlabel='fenêtre fixe',ylabel='fréquence',title='E358 — familles canoniques par fenêtre'); ax.legend(); fig.tight_layout(); fig.savefig(R/'e358_family_frequencies.png',dpi=150); plt.close(fig)
 e=json.loads((R/'e360_results.json').read_text())
 fig,ax=plt.subplots(figsize=(6,5)); im=ax.imshow([[z['jaccard'] for z in row] for row in e['matrices']['patterns']],vmin=0,vmax=1,cmap='viridis'); fig.colorbar(im,label='Jaccard'); ax.set(title='E360 — supports de patterns',xlabel='fenêtre',ylabel='fenêtre'); fig.tight_layout(); fig.savefig(R/'e360_pattern_similarity.png',dpi=150); plt.close(fig)
 print('plots written')
except ImportError: print('matplotlib unavailable')
