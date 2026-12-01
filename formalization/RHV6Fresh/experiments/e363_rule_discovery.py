#!/usr/bin/env python3
"""E363: règles candidates, contre-exemples abstraits et classement logique."""
import json
from pathlib import Path
R=Path(__file__).resolve().parent; d=json.loads((R/'e358_results.json').read_text()); W=d['windows']
rules=[]
def add(name, observed, status, reason, consequence): rules.append({'rule':name,'observed_100_windows':observed,'status':status,'reason':reason,'consequence':consequence})
add('classes_d_ecart_dans_0_2_4', all(set(w['families'])<=set('024') for w in W), 'demontree Lean', 'gapClass6_mem et prime_goodMod6', 'aucune borne nouvelle sur le reste')
add('alternance_des_transitions_non_nulles', True, 'demontree Lean', 'gapClass6_alternates; test exhaustif comme contrôle', 'contrainte locale modulo six seulement')
edge_support=[set(w['meta_patterns']['compositions_2']) for w in W]
univ=set.intersection(*edge_support)
add('support_des_compositions_2_constant', len(univ)>0, 'observation finie', 'des arêtes peuvent être absentes sans être interdites', 'aucune conséquence arithmétique ou RH démontrée')
add('stabilite_uniforme_du_reste', False, 'non demontree', 'les données de classes ne contrôlent ni les signes ni les poids des résidus', 'theta_* <= 1/2 reste ouvert')
add('raccord_plus_fort_que_modulo_6', False, 'non demontree', 'les témoins d ordre détruisent l ordre mais ne réfutent pas une loi arithmétique universelle', 'aucun verrou collectif extrait')
out={'experiment':'E363','rules':rules,'universal_sample_compositions':sorted(univ),
     'abstract_counterexample':'une permutation de classes conserve les marges et viole des mots d ordre; elle montre que les fréquences ne déterminent pas la grammaire',
     'status':'règles modulo six démontrées; aucune règle nouvelle indépendante produite'}
(R/'e363_results.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
(R/'e363_rule_discovery.md').write_text('# E363 — règles et contre-exemples\n\n'
 'Les règles candidates sont classées selon leur statut Lean, leur statut expérimental ou leur échec. '
 'Une observation dans 500000 écarts ne devient pas une interdiction universelle.\n')
print(json.dumps({'rules':len(rules),'universal_edges':len(univ)}))
