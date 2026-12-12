"""Check the five matching-count theorems against the pinned formal-conjectures checkout. Run inside that checkout."""
from pathlib import Path
import tempfile, os, shutil, subprocess, sys
source=Path(__file__).resolve().parent
fc=Path.cwd()
oma=Path(sys.argv[1]).resolve()
def run(*cmd,cwd=fc,env=None):
 return subprocess.check_output(cmd,cwd=cwd,env=env,text=True).strip()
assert run('git','rev-parse','HEAD')=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
stmt=oma/'statements/mo-401706.lean'
guard=oma/'tools/oma_guard.lean'
assert run('git','hash-object',str(stmt))=='db67e883dc2bb3be49f048c3bb35b412aa73b327'
assert run('git','hash-object',str(guard))=='b706f59bb5a3532a0bbff16dc0ca4003d4095aa2'
lean=run('lake','env','which','lean')
assert 'version 4.33.1,' in run(lean,'--version')
deps=run('lake','env','printenv','LEAN_PATH').split(os.pathsep)
modules=['Targets','MatchingCounts']
with tempfile.TemporaryDirectory(prefix='matching-counts-') as tmp:
 build=Path(tmp)
 (build/'OMAStatements').mkdir()
 shutil.copyfile(stmt,build/'OMAStatements/S_mo_401706.lean')
 shutil.copyfile(guard,build/'Guard.lean')
 for m in modules:shutil.copyfile(source/(m+'.lean'),build/(m+'.lean'))
 env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(build)]+[str((fc/p).resolve()) for p in deps if p]))
 for m in ['OMAStatements/S_mo_401706','Guard']+modules:
  out=run(lean,'-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-o',m+'.olean',m+'.lean',cwd=build,env=env)
  if m=='MatchingCounts':
   print(out)
   assert out.count('OMA guard: ok')==5 and 'sorryAx' not in out
   for name in ('range_fixed','one_column_bound','column_universal_iff','short_addition','compact_sum'):
    line=next(l for l in out.splitlines() if l.startswith("'MatchingBits."+name+"' depends on axioms:"))
    assert set(line.split('[',1)[1].split(']')[0].split(', ')) <= {'propext','Classical.choice','Quot.sound'}
  print('Checked',m,flush=True)
