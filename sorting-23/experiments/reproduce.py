"""Replay the representative-phase and two-early-comparison bounds in a fresh directory.
Requires Python with NumPy, and a C++20 compiler. The Lean project is independent.
"""
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory
import sys
from early_probe import trial

source=Path(__file__).resolve().parent
probes=(str(len(trial))+'\n'+''.join(f'{a} {b}\n' for (a,b),_ in trial)).encode()
with TemporaryDirectory(prefix='sorting23-') as path:
    temp=Path(path)
    for name in ('mixed','recheck','pair_stats','recheck_joint'):
        run(['g++','-std=c++20','-O3','-march=native',str(source/f'{name}.cpp'),'-o',str(temp/name)],check=True)
    ntypes=nwitnesses=nprofiles=0
    for k in range(2,12):
        for u in range(1+k//2):
            h=5 if (k,u) in ((11,2),(11,3)) else 3
            result=run([temp/'mixed',str(k),str(u),str(h)],cwd=temp,text=True,capture_output=True,check=True)
            assert result.stdout.rstrip().endswith(' EXCLUDED')
            parts=run([temp/'recheck',str(k),str(u)],cwd=temp,text=True,capture_output=True,check=True).stdout.split()
            assert parts[:3]==['verified',str(k),str(u)]
            nprofiles+=1;ntypes+=int(parts[4]);nwitnesses+=int(parts[6])
    assert (nprofiles,ntypes,nwitnesses)==(40,3193039,19361)
    print(f'{nprofiles} profiles excluded; {ntypes} rank patterns, {nwitnesses} independently rechecked obstructions.',flush=True)
    with (temp/'double_counts.bin').open('wb') as f:
        run([temp/'pair_stats'],input=probes,stdout=f,check=True)
    run([temp/'recheck_joint',temp/'double_counts.bin'],input=probes,check=True)
    for name in ('early_probe.py','double_probe.py','relaxed_recheck.py'):
        copyfile(source/name,temp/name)
    for name in ('double_probe.py','relaxed_recheck.py'):
        run([sys.executable,temp/name],cwd=temp,check=True)
