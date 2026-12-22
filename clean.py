"""Rebuild every project module from source, reusing only dependency oleans.
Called under 'lake env'. Inputs contain no Xor4 or Bits build artifacts.
"""
import os, subprocess as sp, re, time
from pathlib import Path
from graphlib import TopologicalSorter
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
lib=Path('.lake/build/lib/lean')
assert not lib.exists()
lib.mkdir(parents=True)
src=[Path(f'{n}.lean') for n in ('Xor4','Bits','Bridge','Decision4')]
for folder in ['Xor4','Bits']: src += sorted(Path(folder).rglob('*.lean'))
files={str(f.with_suffix('')).replace('/','.'): f for f in src}
deps={m: set(re.findall(r'^import ((?:Bits|Xor4|Bridge|Decision4)(?:\.\w+)*)\s*$',f.read_text(),re.M)) for m,f in files.items()}
assert all(ds <= set(files) for ds in deps.values())
for path in os.environ['LEAN_PATH'].split(os.pathsep):
    for stem in ('Bits','Xor4','Bridge','Decision4'):
        assert not (Path(path)/stem).exists() and not (Path(path)/(stem+'.olean')).exists(), path
print('Fresh project. Modules:',len(files),flush=True)
def build(module):
    f=files[module]
    obj=lib/f.with_suffix('.olean')
    obj.parent.mkdir(parents=True,exist_ok=True)
    t=time.monotonic()
    cmd=['lean','-j1','-R','.', '-o',str(obj),str(f)]
    r=sp.run(cmd,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    print(f'{module} {r.returncode} {time.monotonic()-t:.2f} s\n{r.stdout}',flush=True)
    r.check_returncode()
    assert obj.exists()
todo=TopologicalSorter(deps)
todo.prepare()
with ThreadPoolExecutor(max_workers=3) as pool:
    jobs={}
    while todo.is_active():
        for module in todo.get_ready():
            jobs[pool.submit(build,module)]=module
        done,_=wait(jobs,return_when=FIRST_COMPLETED)
        for task in done:
            task.result()
            todo.done(jobs.pop(task))
print('OK, fresh build:', len(files),'modules.',flush=True)
