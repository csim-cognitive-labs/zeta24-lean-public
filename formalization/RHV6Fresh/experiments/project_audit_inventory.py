"""Reproducible source inventory and kernel axiom audit; no theorem is changed.

Run from the Lake project directory: python3 experiments/project_audit_inventory.py
Generated probes live outside the library. Source counts are not proof counts.
"""
import collections
import json
import pathlib
import re
import subprocess

ROOT = pathlib.Path(__file__).resolve().parents[1]
OUT = ROOT / 'experiments' / 'project_audit'


def strip_comments(text):
    # Preserve line numbers, handle nested Lean block comments and strings.
    out, i, depth, string = [], 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith('/-', i): depth += 1; out.extend('  '); i += 2
            elif text.startswith('-/', i): depth -= 1; out.extend('  '); i += 2
            else: out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif string:
            if text[i] == '\\': out.extend('  '); i += 2
            elif text[i] == '"': string = False; out.append(' '); i += 1
            else: out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif text.startswith('/-', i): depth = 1; out.extend('  '); i += 2
        elif text.startswith('--', i):
            j = text.find('\n', i)
            if j < 0: j = len(text)
            out.extend(' ' * (j-i)); i = j
        elif text[i] == '"': string = True; out.append(' '); i += 1
        else: out.append(text[i]); i += 1
    return ''.join(out)


def run():
    OUT.mkdir(exist_ok=True)
    modules, rows = {}, []
    for path in sorted((ROOT / 'RHV6Fresh').rglob('*.lean')):
        source = strip_comments(path.read_text())
        mod = '.'.join(path.relative_to(ROOT).with_suffix('').parts)
        declarations = []
        for m in re.finditer(r'(?m)^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*(theorem|lemma|def|axiom|opaque|structure|inductive)\s+(\S+)', source):
            declarations.append({'kind': m[1], 'name': m[2], 'line': source[:m.start()].count('\n')+1})
        modules[mod] = re.findall(r'(?m)^import\s+(\S+)', source)
        rows.append({'module': mod, 'file': str(path.relative_to(ROOT)), 'declarations': declarations,
                     'sorry_admit_tokens': len(re.findall(r'\b(?:sorry|admit)\b', source)),
                     'olean_exists': (ROOT / '.lake/build/lib/lean' / path.relative_to(ROOT).with_suffix('.olean')).exists()})
    excluded = {'RHV6Fresh.Terminal.DemonstrationChain'}
    while True:
        expanded = excluded | {m for m, deps in modules.items() if set(deps) & excluded}
        if expanded == excluded: break
        excluded = expanded
    available = [r['module'] for r in rows if r['olean_exists'] and r['module'] not in excluded]
    counts = collections.Counter(d['kind'] for r in rows for d in r['declarations'])
    payload = {'commit': subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
               'counts': dict(counts), 'module_count': len(rows), 'excluded_failed_dependency': sorted(excluded),
               'missing_olean': [r['module'] for r in rows if not r['olean_exists']], 'modules': rows}
    (OUT/'source_inventory.json').write_text(json.dumps(payload,indent=2)+'\n')
    (OUT/'module_inventory.tsv').write_text('module\ttheorems_lemmas\tdefinitions\tsorry_admit_tokens\n' +
        ''.join(f"{r['module']}\t{sum(d['kind'] in ('theorem','lemma') for d in r['declarations'])}\t"
                f"{sum(d['kind'] == 'def' for d in r['declarations'])}\t{r['sorry_admit_tokens']}\n" for r in rows))
    # These individually compiled modules collide on windowProjection.
    # Keep both, but audit their environments separately instead of renaming code.
    separate = {'RHV6Fresh.Terminal.SpectralWindowProjection'}
    while True:
        expanded = separate | {m for m, deps in modules.items() if set(deps) & separate}
        if expanded == separate: break
        separate = expanded
    groups = [[m for m in available if m not in separate],
              [m for m in available if m in separate]]
    body = '''
import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Lean in
run_cmd do
  let env ← getEnv
  for idx in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[idx]!
    if mod.toString.startsWith "RHV6Fresh." then
      for info in env.header.moduleData[idx]!.constants do
        if let .thmInfo _ := info then
          let name := info.name
          let axs ← Lean.collectAxioms name
          IO.println s!"AUDIT|{mod}|{name}|{axs}"
'''
    results = []
    for i, group in enumerate(groups):
        probe_path = OUT / f'KernelInventory{i}.lean'
        probe_path.write_text('\n'.join('import '+m for m in group) + body)
        log_path = OUT / f'kernel_axioms_{i}.log'
        with log_path.open('w') as log:
            result = subprocess.run(['lake','env','lean',str(probe_path)],cwd=ROOT,text=True,stdout=log,stderr=subprocess.STDOUT)
        result.stdout = log_path.read_text()
        results.append(result)
    lines = sorted(set(line.split('AUDIT|',1)[1] for result in results for line in result.stdout.splitlines() if 'AUDIT|' in line))
    (OUT/'theorem_axioms.tsv').write_text('module\ttheorem\taxioms\n' + '\n'.join(line.replace('|','\t') for line in lines)+'\n')
    (OUT/'kernel_summary.json').write_text(json.dumps({'exit_codes':[r.returncode for r in results],'theorems':len(lines),
        'sorryAx':[line for line in lines if 'sorryAx' in line],
        'imports':len(available)},indent=2)+'\n')
    print(json.dumps({'counts':dict(counts),'modules':len(rows),'imports':len(available),
                      'kernel_exit':[r.returncode for r in results],'kernel_theorems':len(lines),'missing_olean':payload['missing_olean']}))


if __name__ == '__main__': run()
