#!/usr/bin/env python3
"""E377 — agrégation des résultats TimesFM en tableaux (une ligne par série, moyenne sur les origines)."""
import json, pathlib, numpy as np, collections
HERE=pathlib.Path(__file__).resolve().parent
R=json.loads((HERE/'e377_timesfm_results.json').read_text()); M=json.loads((HERE/'series'/'metadata.json').read_text())
agg=collections.OrderedDict()
for r in R['runs']:
    k=(r['exp'],r['series']); a=agg.setdefault(k,collections.defaultdict(list))
    for f in ['mae_timesfm','mae_naive','mae_linear','std_truth']: a[f].append(r[f])
    a['verdict'].append(r['verdict'])
rows={k:{f:float(np.mean(v)) for f,v in a.items() if f!='verdict'}|{'agree':a['verdict'].count('AGREE')} for k,a in agg.items()}
def fmt(v): return f'{v:.3e}'
out=[]
out.append(f"Modèle {R['model']} (CPU), contexte {R['ctx']}, horizon {R['horizon']}, {R['n_origins']} origines chronologiques par série, {len(R['runs'])} prévisions, {R['seconds']:.0f} s de calcul TimesFM.\n")
out.append(f"Grille u : {M['n_grid']} points, du={M['du']}, x∈[10³,10⁷], {M['n_primes']} premiers, 5000 zéros (T_max={M['T_max']:.1f}, Nyquist T={M['nyquist_T']:.0f}). Contrôle formule explicite max|R_arith−R_spec5000|/√x = {M['control_explicit_formula_max_abs_Rarith_minus_Rspec5000']:.2e} ; bruit de troncature max|R_spec5000−R_spec2000|/√x = {M['control_truncation_max_abs_Rspec5000_minus_Rspec2000']:.2e}.\n")
def table(exp,title,extra=None):
    out.append(f"\n### {title}\n\n| série | MAE TimesFM | MAE naïf | MAE linéaire | gain vs linéaire | σ(vérité) | AGREE/{R['n_origins']} |"+(" ratio OFF/ON |" if extra else "")+"\n|---|---|---|---|---|---|---|"+("---|" if extra else ""))
    base=None
    for (e,s),v in rows.items():
        if e!=exp: continue
        if extra and base is None and extra(s)=='base': base=v['mae_timesfm']
        line=f"| `{s}` | {fmt(v['mae_timesfm'])} | {fmt(v['mae_naive'])} | {fmt(v['mae_linear'])} | {v['mae_linear']/max(v['mae_timesfm'],1e-300):.2f}× | {fmt(v['std_truth'])} | {v['agree']} |"
        if extra: line+=(f" {v['mae_timesfm']/base:.3f} |" if base else " — |")
        out.append(line)
table('X1_offD','X1 — Vue D : reste authentique R_arith/√x et contrefactuels OFF (un zéro remplacé par le quartet {β+iT, 1−β+iT})',lambda s:'base' if s=='R_arith' else '')
out.append("\nDécalages maximaux |R_arith_OFF−R_arith|/√x sur la grille (métadonnées) : "+", ".join(f"{k}: {v:.2e}" for k,v in M['off_max_abs_shift'].items()))
table('X2_truncation','X2 — Témoin 7 (troncature spectrale K), témoin 4 (fréquences déplacées γ+0,37), cible E/x^{3/2}')
table('X3_grammarCov','X3 — Vue C : cible R_arith/√x avec covariables grammaire (authentiques / permutées / bruit)',lambda s:'base' if 'auth' in s else '')
table('X4_halfscale','X4 — Vue B : défauts demi-échelle D₄=E−4E(x/2) et E−½E(x/2) (normalisés x^{3/2}) et contrefactuels OFF')
out.append(f"\nSignes sur la grille : E−½E(x/2) : min {M['Dhalf_sign']['min']:.3e}, max {M['Dhalf_sign']['max']:.3e}, fraction négative {M['Dhalf_sign']['frac_neg']:.3f} ; D₄ : min {M['D4_sign']['min']:.3e}, max {M['D4_sign']['max']:.3e}, fraction négative {M['D4_sign']['frac_neg']:.3f}.")
table('X5_rank','X5 — Vues A/E : temps-indice n (rang du zéro) : marge de contact log C⁺−log p_min (β=0,5 et 0,1), Δ_n, écarts de zéros, écarts log des premiers')
table('X5_rankCov','X5 — Covariables premiers (authentiques / permutées) pour prévoir l écart de zéros gapT_n')
out.append("\nTaux de lecture C⁺<p_min par β : "+", ".join(f"β={k}: {v:.4f}" for k,v in M['reading_rate_Cplus_lt_pmin'].items())+f" ; taux Δ_n≥0 : {M['margin_rate_Delta_ge_0']:.4f}.")
(HERE/'e377_tables.md').write_text("\n".join(out)+"\n"); print("\n".join(out))
