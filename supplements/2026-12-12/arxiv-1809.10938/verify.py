"""Check the six tensor-spectral theorems against the pinned formal-conjectures checkout. Run inside that checkout."""
from pathlib import Path
import tempfile, os, shutil, subprocess, sys
source=Path(__file__).resolve().parent
fc=Path.cwd()
oma=Path(sys.argv[1]).resolve()
def run(*cmd,cwd=fc,env=None):
 return subprocess.check_output(cmd,cwd=cwd,env=env,text=True).strip()
assert run('git','rev-parse','HEAD')=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
stmt=oma/'statements/arxiv-1809.10938.lean'
guard=oma/'tools/oma_guard.lean'
assert run('git','hash-object',str(stmt))=='3d1e586bd943adadfdad6637a381af45e019e26c'
assert run('git','hash-object',str(guard))=='b706f59bb5a3532a0bbff16dc0ca4003d4095aa2'
lean=run('lake','env','which','lean')
assert 'version 4.33.1,' in run(lean,'--version')
deps=run('lake','env','printenv','LEAN_PATH').split(os.pathsep)
modules=['Targets','TensorSpectrum']
with tempfile.TemporaryDirectory(prefix='tensor-spectrum-') as tmp:
 build=Path(tmp)
 (build/'OMAStatements').mkdir()
 shutil.copyfile(stmt,build/'OMAStatements/S_arxiv_1809_10938.lean')
 shutil.copyfile(guard,build/'Guard.lean')
 for m in modules:shutil.copyfile(source/(m+'.lean'),build/(m+'.lean'))
 env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(build)]+[str((fc/p).resolve()) for p in deps if p]))
 for m in ['OMAStatements/S_arxiv_1809_10938','Guard']+modules:
  out=run(lean,'-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-o',m+'.olean',m+'.lean',cwd=build,env=env)
  if m=='TensorSpectrum':
   print(out)
   assert out.count('OMA guard: ok')==6 and 'sorryAx' not in out
   for name in ('rank_weight','nonpure_weight','minimum_iff_pure','pure_localization','balanced_density','sharp_gap'):
    line=next(l for l in out.splitlines() if l.startswith("'TensorClosure."+name+"' depends on axioms:"))
    assert set(line.split('[',1)[1].split(']')[0].split(', ')) <= {'propext','Classical.choice','Quot.sound'}
  print('Checked',m,flush=True)
