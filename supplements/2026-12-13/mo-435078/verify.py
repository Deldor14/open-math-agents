"""Recheck the 32-cap reference covering against the pinned formal-conjectures checkout. Run inside that checkout."""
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
modules=['Targets','Coordinates','Mirror','Symmetry','Sites','Chamber','Gate','Cones','Upper','ExactTarget','ExactRadius']
with tempfile.TemporaryDirectory(prefix='caps-') as tmp:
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
 for m in modules[:-1]:check(m,2 if m=='Upper' else 0)
 if len(sys.argv)==2:
  print('Upper bound only. Pass the original R1 and R1.H1 source paths for the combined equality.')
  sys.exit(0)
 r1,lower=map(lambda s:Path(s).resolve(),sys.argv[2:4])
 assert run('git','hash-object',str(r1))=='63fb27cc0a8170a81ec38868214c577ed7d4bad6'
 assert run('git','hash-object',str(lower))=='b05fa9c1bc123ce4192f4cbd992ab31b23f6748d'
 # R1.H1 opens Sphere32. Use exactly the helper namespace and H1 declaration from R1.
 (build/'OMAReductions').mkdir()
 pre='import Targets\nimport Mathlib\n'+r1.read_text().split('\n',1)[1].split('def H2 : Prop')[0]
 (build/'OMAReductions/R_mo_435078_R1.lean').write_text(pre+'end OMA.R_mo_435078_R1\n')
 shutil.copyfile(lower,build/'Lower.lean')
 check('OMAReductions/R_mo_435078_R1')
 check('Lower')
 check('ExactRadius',1)
