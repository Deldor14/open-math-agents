"""One boundary transition against the saved two-step intermediate weight per invocation."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import isqrt
from two_step_uniform import Linear, original, mesh, majorant, corrected_faces, endpoints, t_faces, w, x, q

boundary=Q(94751,95876)
old_outer=Q(335362525718,10**12)

def check(order):
    nodes=mesh(2)
    f=Linear(x,original)
    g=majorant(nodes,t_faces,f)  # regenerate only the definition of the saved weight
    source,target=(g,f) if order=='boundary-first' else (f,g)
    upper=Q(0)
    for l,r in zip(nodes,nodes[1:]):
        left,right=corrected_faces((l,r),t_faces,source,source,multiplier=boundary)
        upper=max(upper,left/target.evaluate(l),right/target.evaluate(r))
    product=upper if order=='boundary-first' else upper*old_outer
    print(order,'one-leg upper (rounded up, trillionths)',-((-upper.numerator*10**12)//upper.denominator))
    print('two-step ceiling per step (rounded up, billionths)',isqrt((product*10**18)//1)+1)
    if product<q*q:
        print('PASS')
        return
    for s in nodes:
        for t in t_faces:
            a,b,c,d=(boundary*z for z in endpoints(s,t))
            ratio=((source.primitive(b)-source.primitive(a))/(2*w)
                   +(source.primitive(d)-source.primitive(c))/(4*w))/(boundary*target.evaluate(s))
            if ratio*(1 if order=='boundary-first' else old_outer)>q*q:
                print('obstruction to stated factorization:',s,t,ratio)
                return
    print('inconclusive enclosure')

if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('order',choices=('boundary-first','one-first'))
    check(parser.parse_args().order)
