"""Lexical audit of project Lean sources, including certification modules."""
from pathlib import Path
import json
import re


def code_only(source):
    result, i, depth, in_string = [], 0, 0, False
    while i < len(source):
        if depth:
            if source.startswith('/-', i):
                depth += 1
                i += 2
            elif source.startswith('-/', i):
                depth -= 1
                i += 2
            else:
                i += 1
        elif in_string:
            if source[i] == '\\':
                i += 2
            elif source[i] == '"':
                in_string = False
                i += 1
            else:
                i += 1
        elif source.startswith('/-', i):
            depth = 1
            i += 2
            result.append(' ')
        elif source.startswith('--', i):
            end = source.find('\n', i)
            i = len(source) if end < 0 else end
        elif source[i] == '"':
            in_string = True
            i += 1
            result.append(' ')
        else:
            result.append(source[i])
            i += 1
    return ''.join(result)


root = Path(__file__).resolve().parents[2]
folders = ['rhv4_lean/RHV4Lean', 'rhv4_lean/Certification', 'rhv4_lean/RHV4Certification',
           'rhv3_lean/RHV3Lean', 'rhv2_fresh/RHV2Fresh']
hits = {word: [] for word in ('sorry', 'admit', 'axiom')}
files = [root / 'rhv4_lean/RHV4Lean.lean']
for folder in folders:
    files.extend(sorted((root / folder).rglob('*.lean')))
for path in files:
    code = code_only(path.read_text())
    for word in hits:
        for match in re.finditer(r'\b' + word + r'\b', code):
            hits[word].append(str(path.relative_to(root)))
expected = 'rhv4_lean/RHV4Lean/Pending/ExperimentalInterMemberPiOverT.lean'
report = {'files': len(files), 'counts': {k: len(v) for k, v in hits.items()}, 'hits': hits}
print(json.dumps(report, indent=2))
assert not hits['sorry'] and not hits['admit']
assert hits['axiom'] == [expected], hits['axiom']
