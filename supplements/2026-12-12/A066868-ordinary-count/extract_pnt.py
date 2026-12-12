"""Reproduce the six source modules for WeakPNT_AP from the pinned PNT+ tree."""
import re,subprocess
from pathlib import Path
w=Path(__file__).parent.resolve()
r=w/'pnt'; sha='55270df807213fc3584523d09e0311d7dc073ff5'
seen=set();order=[]
def strip_blueprint(s):
    # Only the project documentation attributes and prose commands use Architect.
    def comment(i):
        depth=1;i+=2
        while depth:
            if s.startswith('/-',i):depth+=1;i+=2
            elif s.startswith('-/',i):depth-=1;i+=2
            else:i+=1
            if i>len(s):raise ValueError('unclosed comment')
        return i
    out=[];pos=0
    for hit in re.finditer(r'(?m)^(@\[blueprint\b|blueprint_comment\s+/--)',s):
        if hit.start()<pos:continue
        out.append(s[pos:hit.start()]);i=hit.end()
        if hit.group().startswith('blueprint_comment'):
            pos=comment(s.index('/--',hit.start()));continue
        depth=1
        while depth:
            if s.startswith('/-',i):i=comment(i)
            elif s[i]=='"':
                i+=1
                while s[i]!='"':i+=2 if s[i]=='\\' else 1
                i+=1
            else:
                depth+=int(s[i]=='[')-int(s[i]==']');i+=1
        pos=i
    return ''.join(out)+s[pos:]
def visit(m):
    if m in seen:return
    seen.add(m);path=m.replace('.','/')+'.lean'
    s=subprocess.check_output(['git','-C',r,'show',sha+':'+path],text=True)
    for n in re.findall(r'(?m)^import ([\w.]+)',s):
        if n.startswith('PrimeNumberTheoremAnd.'):visit(n)
    if m.endswith('.Wiener'):
        s=s[:s.index('blueprint_comment',s.index('theorem WeakPNT_AP {'))]
        i=s.index('@[blueprint "prelim-decay-2"');j=s.index('lemma decay_bounds_key',i)
        s=s[:i]+s[j:]
    s=strip_blueprint(s).replace('import Architect\n','import Mathlib\n')
    assert not re.search(r'\b(sorry|axiom)\b',s)
    s += '\n/- Modified by Deldor14 for the A066868 supplement. Blueprint documentation and Architect integration were removed; the Wiener extract retains the proof through WeakPNT_AP. See README.md and PNT-LICENSE. -/\n'
    f=w/path;f.parent.mkdir(exist_ok=True,parents=True);f.write_text(s)
    order.append(path)
visit('PrimeNumberTheoremAnd.Wiener')
(w/'build-order.txt').write_text('\n'.join(order)+'\n')
