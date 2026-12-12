"""Recheck the voltage tables against the pinned formal-conjectures checkout. Run inside that checkout."""
from pathlib import Path
import tempfile, os, shutil, subprocess, sys
source=Path(__file__).resolve().parent
fc=Path.cwd()
oma=Path(sys.argv[1]).resolve()
def run(*cmd,cwd=fc,env=None):
 return subprocess.check_output(cmd,cwd=cwd,env=env,text=True).strip()
assert run('git','rev-parse','HEAD')=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
stmt=oma/'statements/arxiv-1804.10336.lean'
guard=oma/'tools/oma_guard.lean'
assert run('git','hash-object',str(stmt))=='4426a3e7b148a97e43370d8128ca354cb506acde'
assert run('git','hash-object',str(guard))=='b706f59bb5a3532a0bbff16dc0ca4003d4095aa2'
lean=run('lake','env','which','lean')
assert 'version 4.33.1,' in run(lean,'--version')
deps=run('lake','env','printenv','LEAN_PATH').split(os.pathsep)
modules=['Plane','Book','VoltTables','V_pos_inj','V_distinct_ends','V_counts','V_left_inverse',
         'V_edge_compatible','VoltResult','VoltTarget','VoltAudit','TwelveAverage','TwelveCount','TwelvePairs','TwelveDrawing','TwelveTarget','TwelveAudit']
with tempfile.TemporaryDirectory(prefix='cubic-crossings-') as tmp:
 build=Path(tmp)
 (build/'OMAStatements').mkdir()
 shutil.copyfile(stmt,build/'OMAStatements/S_arxiv_1804_10336.lean')
 shutil.copyfile(guard,build/'Guard.lean')
 for m in modules:shutil.copyfile(source/(m+'.lean'),build/(m+'.lean'))
 env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(build)]+[str((fc/p).resolve()) for p in deps if p]))
 for m in ['OMAStatements/S_arxiv_1804_10336','Guard']+modules:
  out=run(lean,'-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-o',m+'.olean',m+'.lean',cwd=build,env=env)
  if m in ('VoltAudit','TwelveAudit'):
   print(out)
   assert out.count('OMA guard: ok')=={'VoltAudit':2,'TwelveAudit':1}[m] and 'sorryAx' not in out
  print('Checked',m,flush=True)
