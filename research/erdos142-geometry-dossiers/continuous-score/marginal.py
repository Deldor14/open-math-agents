from pathlib import Path
import sys
import numpy as np
root=Path(__file__).resolve().parent
src=root.parent/'fine-seed'
sys.path.insert(0,str(src))
from volume import weights
P,rho=weights(src/'seed-combined.bin',src/'projection-combined.txt',src/'cuts-combined.txt',256,1024)
assert str(rho)=='5109198809/51539607552'
np.savetxt(root/'marginal.txt',P,fmt='%d',header=f'{P.shape[0]} {P.shape[1]}',comments='')
