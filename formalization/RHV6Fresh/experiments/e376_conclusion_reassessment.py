#!/usr/bin/env python3
import json
from e364_fixed_spectral_windows import ROOT
def run():
    out={'experiment':'E376','corrections':[
      ['grid points near one resonance','distinct zeros','cluster peaks and refine; unresolved frequencies remain estimates'],
      ['decimal beta different from .5','OFF zero','no OFF label without rigorous exclusion and zeta certification'],
      ['direct contact reconstruction','independent prime inversion','direct algebraic control only'],
      ['finite ON/OFF separation','constraint on zeta','synthetic identifiability only; complement omitted'],
      ['numerical dispersion','rigorous error bound','calibration diagnostic unless a theorem supplies the bound']],
      'final_status':'No independent arithmetic bound theta_* <= 1/2 was obtained; RH remains open.'}
    (ROOT/'e376_results.json').write_text(json.dumps(out,indent=2)+'\n')
    e372=json.loads((ROOT/'e372_results.json').read_text())
    lines=['# E371–E376 — table de rapprochement des références', '',
           'Les valeurs beta sont volontairement non estimées : le signal ON normalisé ne les identifie pas. Aucun OFF n’est donc attribué.', '']
    for n in (12,24,36):
        lines += [f'## N = {n}', '', '| Rang | T certifié | T estimé | Erreur T | beta estimé | Tolérance beta | Compatibilité ON | Statut |', '|---:|---:|---:|---:|---|---|---|---|']
        for i,row in enumerate(e372['results'][str(n)]['rows'],1):
            ref='—' if row['T_reference'] is None else f"{row['T_reference']:.9f}"
            de='—' if row['delta_T'] is None else f"{row['delta_T']:.6g}"
            lines.append(f"| {i} | {ref} | {row['T_estimated']:.9f} | {de} | — | — | {row['compatible_ON']} | {row['status']} |")
        lines.append('')
    (ROOT/'E371_E376_ZERO_MATCHING_TABLE.md').write_text('\n'.join(lines)+'\n')
    return out
if __name__=='__main__': run(); print('E376 written')
