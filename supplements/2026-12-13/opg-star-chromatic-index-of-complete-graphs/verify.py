"""Check the density grid and the separated path obstruction on the pinned Mathlib checkout."""
from pathlib import Path
import tempfile, os, shutil, subprocess, sys
source=Path(__file__).resolve().parent
fc=Path.cwd()
oma=Path(sys.argv[1]).resolve()
def run(*cmd,cwd=fc,env=None):
 return subprocess.check_output(cmd,cwd=cwd,env=env,text=True).strip()
assert run('git','rev-parse','HEAD')=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
guard=oma/'tools/oma_guard.lean'
assert run('git','hash-object',str(guard))=='b706f59bb5a3532a0bbff16dc0ca4003d4095aa2'
lean=run('lake','env','which','lean')
assert 'version 4.33.1,' in run(lean,'--version')
deps=run('lake','env','printenv','LEAN_PATH').split(os.pathsep)
modules=['Density', 'Targets', 'Energy', 'Shift', 'Grid', 'Paths', 'Refute']
with tempfile.TemporaryDirectory(prefix='star-') as tmp:
 build=Path(tmp)
 shutil.copyfile(guard,build/'Guard.lean')
 for m in modules:shutil.copyfile(source/(m+'.lean'),build/(m+'.lean'))
 env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(build)]+[str((fc/p).resolve()) for p in deps if p]))
 def check(m,count=0):
  a=[lean,'-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-o',m+'.olean',m+'.lean']
  proc=subprocess.run(a,cwd=build,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
  out=proc.stdout.strip()
  if out: print(out,flush=True)
  assert proc.returncode==0 and out.count('OMA guard: ok')==count and 'sorryAx' not in out
  for line in out.splitlines():
   if 'depends on axioms:' in line:
    assert set(line.split('[',1)[1].split(']')[0].split(', ')) <= {'propext','Classical.choice','Quot.sound'}
  print('Checked',m,flush=True)
 check('Guard')
 for m in modules:check(m,2 if m=='Refute' else (1 if m=='Grid' else 0))
