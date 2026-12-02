"""Directed survival margins with a certified logarithmic excess-density bound."""
from generic_prefix import Q,low_loss as B, r, bmax, large, small

def minus_log_upper(t):
    x=(1-t)/(1+t)
    assert 0<x<1
    terms=sum(2*x**(2*n+1)/(2*n+1) for n in range(6))
    return terms+2*x**13/(13*(1-x*x))

def bad_probability(k,t):
    # Two uniform state roles and one product of triangular densities.
    return (2+4*t)*k+1-4*t+3*t*t+2*t*t*minus_log_upper(t)

survival=Q(503,1000)
for name,epsilon,k,t in [('small',B/(r/2),Q(79,2000),Q(733,1000)),
                        ('high',B*bmax/(large-small),Q(1,10),Q(59,100))]:
    assert 0<epsilon<Q(1,2)
    raw_mass=(1-2*epsilon)**2
    p=bad_probability(k,t)
    required=survival if name=='small' else 0
    margin=survival*(raw_mass-required)-p
    assert margin>0
    print(name,'strict recurrence margin, lower millionths:',int(margin*10**6))
