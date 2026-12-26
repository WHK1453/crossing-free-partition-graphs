from pathlib import Path
import hashlib,zipfile,re,sys
root=Path(__file__).resolve().parent
def check(ok,name):
    if not ok:sys.exit('FAIL '+str(name))
def sha(data):return hashlib.sha256(data).hexdigest()
def read(name):
    with zipfile.ZipFile(root/name) as z:
        files={f:z.read(f) for f in z.namelist()}
        check(len(files)==len(z.namelist()),name)
    manifest=files.pop('SHA256SUMS').decode().splitlines()
    check(sorted(manifest)==sorted(sha(v)+'  '+k for k,v in files.items()),name)
    return files
if (root/'SHA256SUMS').is_file():
    for line in (root/'SHA256SUMS').read_text().splitlines():
        h,n=line.split('  ',1)
        check((root/n).resolve().is_relative_to(root) and (root/n).is_file() and sha((root/n).read_bytes())==h,n)
s=read('Lean-Source.zip')
e=read('Lean-Evidence.zip')
inputs=e['inputs'].decode().splitlines()
check('4.37.1' in inputs[0],inputs[0])
names=set()
for row in inputs[1:]:
    n,h=row.rsplit(' ',1)
    check(sha(s[n])==h,n)
    names.add(n)
check(names==set(s)-{'verification/cold-modules.tsv'},'Input coverage')
mods={n[:-5].replace('/','.') for n in names if n.endswith('.lean') and n!='RootReplay.lean'}
check(len(mods)==272 and len([x for x in mods if x.startswith('PartitionGraphs.')])==265,'Module count')
jobs=mods|{'@'+m for m in mods}
times=e['times.tsv'].decode().splitlines()
check(len(times)==544 and {t.split('\t')[0] for t in times}==jobs,'Timing rows')
check({f for f in e if f.startswith('logs/')}=={'logs/'+j+ext for j in jobs for ext in ('.log','.ok')},'Task files')
for m in sorted(mods):
    h=e['logs/'+m+'.ok']
    check(h==e['logs/@'+m+'.ok'] and re.fullmatch(rb'[a-f0-9]{64}(\r?\n[a-f0-9]{64})*',h),m)
    if m!='PartitionGraphs':
        check(('replaying '+m) in e['logs/@'+m+'.log'].decode().splitlines(),m)
check(b'replayFromImports '+bytes([96])+b'PartitionGraphs' in s['RootReplay.lean'],'Root')
check(e['PASS'].startswith(b'PASS full: 272 compiled and replayed.'),'PASS')
audit=e['logs/Audit.log'].decode().strip()
check(audit=='5656 theorem entries, axioms [Quot.sound, Classical.choice, propext]',audit)
for f,v in s.items():
    if f.endswith('.lean'):check(not re.search(rb'\b(sorry|admit|native_decide|axiom)\b',v.replace(b"Unexpected axiom {a}",b"")),f)
print(inputs[0],audit,e['PASS'].decode().strip(),sep='\n')
print('Archive consistency OK. To replay proofs, follow the README.')
