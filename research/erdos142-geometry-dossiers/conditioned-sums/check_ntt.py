"""Enumerate every pair of occupied boxes, including both angular carry offsets."""
from pathlib import Path
from itertools import product
import subprocess
import numpy as np
root=Path(__file__).resolve().parent
def check(K,points):
    A=np.zeros((128,K,K),np.uint8)
    for p in points:A[tuple(p)]=1
    result=subprocess.run([root/'conditional',str(K)],input=A.tobytes(),stdout=subprocess.PIPE,check=True)
    got=np.frombuffer(result.stdout,np.uint8).reshape(64,K,K)
    expected=np.ones_like(got)
    points=np.argwhere(A).tolist()
    for a,b in product(points,repeat=2):
        z=a[0]+b[0]
        for p in (z,z+1):
            if p>=128:continue
            for s,t in product((0,1),repeat=2):
                expected[p//2,(a[1]+b[1]+s)%K,(a[2]+b[2]+t)%K]=0
    assert np.array_equal(expected,got)
    return len(points)**2
rng=np.random.default_rng(142)
total=0
for K in (4,8,16,32):
    for level in (0,1,7,29,96):
        p=rng.integers((0,0,0),(128,K,K),size=(level,3)).tolist()
        p.extend([[127,K-1,K-1],[0,K-1,0],[0,0,K-1],[2,1,1],[126,0,0]])
        total+=check(K,p)
print('20 complete masks against',total,'ordered native pairs, including boundary cases')
