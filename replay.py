"""Adapted from Foubel/four-player-xor-games, tools/replay.py (Apache-2.0).
Adds optional compressed export preservation for independent replay.

Export selected complete proof terms and replay in strict mode.
Run from the repository root with build output and dependency search paths active.
All proof objects are generated in a new temporary directory.
"""
from pathlib import Path
import tempfile, hashlib, subprocess, json, os, time, sys, shutil, argparse, shlex, re
p=argparse.ArgumentParser()
p.add_argument('label')
p.add_argument('--mod',nargs='+',required=True)
p.add_argument('--thm',nargs='+',required=True)
p.add_argument('--work',type=Path,default=Path(os.environ.get("TMPDIR","/tmp")))
p.add_argument('--log',type=Path,default=Path('runs/replay'))
p.add_argument('--checkers',nargs='+',default=['leanchecker','con-ron','nanoda'])
p.add_argument('--jobs',type=int,default=2)
p.add_argument('--ram',action='store_true',help='Linux anonymous memory file instead of temporary disk space')
p.add_argument('--xz',action='store_true',help='Preserve a compressed copy of the exact term export')
a=p.parse_args()
a.log.mkdir(parents=True,exist_ok=True)
os.environ['LEAN_NUM_THREADS']=str(a.jobs)
base=a.log/a.label
def log(s):return Path(str(base)+'-'+s)
def run(name,cmd,out=None):
    f=log(name+'.log')
    start=time.monotonic()
    print(name,shlex.join(cmd),flush=True)
    with f.open("wb") as fd:
        proc=subprocess.run(cmd,stdout=fd if out is None else out,stderr=fd,pass_fds=passed)
    log(name+'.code').write_text(str(proc.returncode)+'\n')
    print(name,'status',proc.returncode,'seconds',round(time.monotonic()-start,1),flush=True)
    return proc.returncode
errors=[]
with tempfile.TemporaryDirectory(dir=a.work,prefix='lean-solution-') as td:
    dest=Path(td).resolve()/(a.label+'.ndjson')
    cf=dest.with_suffix(".json")
    passed=()
    if a.ram:
        ramfd=os.memfd_create('four-replay')
        passed=(ramfd,)
        dest=Path('/dev/fd')/str(ramfd)
    with dest.open('wb') as o:
        if run('export',['leanexport',*a.mod,'--',*a.thm],o)!=0:
            sys.exit('Export failed')
    with dest.open('rb') as i:
        h=hashlib.file_digest(i,'sha256').hexdigest()
    Path(str(base)+'.sha256').write_text(h+'  '+a.label+'.ndjson'+'\n')
    print('bytes',dest.stat().st_size,'sha256',h,flush=True)
    config=dict(export_file_path=str(dest),permitted_axioms=['propext','Classical.choice','Quot.sound'],
        unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True,
        pp_declars=a.thm,pp_to_stdout=True)
    cf.write_text(json.dumps(config))
    log('nanoda.json').write_text(json.dumps(dict(config,export_file_path=a.label+'.ndjson'),indent=2))
    cmds={'leanchecker':['leanchecker','--from-export',str(dest)],
          'con-ron':['con-ron','--verified','--jobs='+str(a.jobs),'--progress=10000',str(dest)],
          'nanoda':['nanoda_bin',str(cf)]}
    for t in a.checkers:
        if run(t,cmds[t])!=0:errors.append(t)
    if a.xz:
        import lzma
        with dest.open('rb') as src, lzma.open(str(base)+'.ndjson.xz', 'wb', preset=3) as out:
            shutil.copyfileobj(src,out)
        with lzma.open(str(base)+'.ndjson.xz','rb') as check:
            if hashlib.file_digest(check,'sha256').hexdigest()!=h:errors.append('export checksum')
    if a.ram: os.close(ramfd)
    if 'leanchecker' in a.checkers and 'Lean default kernel accepts the solution' not in log('leanchecker.log').read_text():
        errors.append('missing Lean acceptance')
    if 'con-ron' in a.checkers and not re.search(r'accepted \d+ declarations \(--verified\)',log('con-ron.log').read_text()):
        errors.append('missing Con-Ron acceptance in verified mode')
    if 'nanoda' in a.checkers:
        out=log('nanoda.log').read_text()
        printed=set(re.findall(r"^theorem (\S+)",out,re.M))
        printed={x.split('.{')[0] for x in printed}
        missing=set(a.thm)-printed
        extra=printed-set(a.thm)
        if missing or extra:
            errors.append('mismatch in printed roots: '+str(sorted(missing))+' / '+str(sorted(extra)))
        used={x.split('.{')[0] for x in re.findall(r"^axiom (\S+)",out,re.M)}
        if not used.issubset(set(config['permitted_axioms'])): errors.append('unexpected axioms')
        print('Nanoda printed',len(printed),'requested theorems and these axioms:',sorted(used),flush=True)
print('failures',errors,flush=True)
if errors:sys.exit(1)
