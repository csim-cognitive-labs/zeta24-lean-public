from pathlib import Path
import re,json
root=Path('/opt/NeuroSymbolicModel/formalization')
def code_only(s):
    out=[]; i=0; depth=0; string=False
    while i<len(s):
        if depth:
            if s.startswith('/-',i): depth+=1; i+=2
            elif s.startswith('-/',i): depth-=1; i+=2
            else: i+=1
        elif string:
            if s[i]=='\\': i+=2
            elif s[i]=='"': string=False; i+=1
            else: i+=1
        elif s.startswith('/-',i): depth=1; i+=2; out.append(' ')
        elif s.startswith('--',i):
            j=s.find('\n',i); i=len(s) if j<0 else j
        elif s[i]=='"': string=True; i+=1; out.append(' ')
        else: out.append(s[i]); i+=1
    return ''.join(out)
result={}
for folder in ['rhv4_lean/RHV4Lean','rhv3_lean/RHV3Lean','rhv2_fresh/RHV2Fresh']:
    hits={k:[] for k in ['sorry','admit','axiom']}
    files=list((root/folder).rglob('*.lean'))
    for p in files:
        code=code_only(p.read_text())
        for k in hits:
            for m in re.finditer(r'\b'+k+r'\b',code): hits[k].append(str(p.relative_to(root)))
    result[folder]={'files':len(files),'counts':{k:len(v) for k,v in hits.items()},'hits':hits}
print(json.dumps(result,indent=2))
assert all(all(n==0 for n in item['counts'].values()) for item in result.values())
