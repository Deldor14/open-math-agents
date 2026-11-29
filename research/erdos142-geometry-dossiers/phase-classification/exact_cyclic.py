"""Exact self-convolution on a cyclic group by radix packing."""
def convolution(x):
    n=len(x)
    width=((n*max(x)**2).bit_length()+7)//8
    packed=int.from_bytes(b''.join(t.to_bytes(width,'little') for t in x),'little')
    square=(packed*packed).to_bytes(2*n*width,'little')
    coeff=[int.from_bytes(square[j*width:(j+1)*width],'little') for j in range(2*n)]
    cyc=[a+b for a,b in zip(coeff[:n],coeff[n:])]
    assert sum(cyc)==sum(x)**2
    return cyc

