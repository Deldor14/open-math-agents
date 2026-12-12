"""Recheck the signed recovery bound against the pinned formal-conjectures checkout. Run inside that checkout."""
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
modules=['Targets', 'StrongTargets', 'Moments', 'Cube', 'Ranks', 'Three', 'Energy', 'Telescope', 'Blocks', 'Sharp', 'Narrow', 'StrongCode', 'Strong', 'FiniteTargets', 'FiniteBounds']
with tempfile.TemporaryDirectory(prefix='recovery-') as tmp:
 build=Path(tmp)
 shutil.copyfile(guard,build/'Guard.lean')
 for m in modules:shutil.copyfile(source/(m+'.lean'),build/(m+'.lean'))
 env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(build)]+[str((fc/p).resolve()) for p in deps if p]))
 for m in ['Guard']+modules:
  out=run(lean,'-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-o',m+'.olean',m+'.lean',cwd=build,env=env)
  if m in ['StrongCode','Strong','FiniteBounds']:
   print(out)
   assert out.count('OMA guard: ok')==1 and 'sorryAx' not in out
  print('Checked',m,flush=True)
