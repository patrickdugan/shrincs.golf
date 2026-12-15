"""Independent finite rational recursion for the activation buckets at q=4."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, prod

from activation_bridge import gates
from coverage_transfer import coefficients, gated, schedules


def reference(laws, q, threshold):
    assert q<=4
    joint = {t:gated(t,q) for t in (4,5)}

    def exact(count):
        g = gates(q,count if count<threshold else 2*q)

        @cache
        def word(b,n,j,u,required):
            # Collapse internal slots by the exact action set, preserving
            # the off-action request at the next block boundary separately.
            t = 4 if b==9 else 5
            rows,den = coefficients(laws,t,n,j,u)
            if j<2:
                by = {0 if not j else 1<<u:[x for col in zip(*rows,strict=True) for x in col]}
            else:
                by = joint[t][n,j,u]
            size = len(rows)
            v = {}
            for mask,nums in by.items():
                if required and not mask&1:
                    continue
                for s in range(size):
                    w = prod((g[5*b+i].on if mask>>(i+1)&1 else g[5*b+i].off)
                             for i in range(t-1) if s>>i&1)
                    if not w:
                        continue
                    edge = g[5*b+4] if s&16 else None
                    factors = (edge.off,edge.on-edge.off) if edge else (1,)
                    for k,x in enumerate(nums[s::size]):
                        if x:
                            for carry,price in enumerate(factors):
                                v[k,carry] = v.get((k,carry),F())+price*w*F(x,den)
            return [(k,r,x) for (k,r),x in v.items() if x]

        @cache
        def go(b,n,a,d,c,required,hits):
            if b==10:
                return F(not required and not hits)
            t = 4 if b==9 else 5
            cold = q-n-a-d-c
            rate = 64 if b>=4 else 32

            @cache
            def part(j,u):
                rest = range(max(0,hits-j),hits+1) if hits==threshold else (hits-j,)
                return sum((x*go(b+1,k,n+j-k,a,min(d,q-n-a-j),r,h)
                            for k,r,x in word(b,n,j,u,required) for h in rest),F())

            total = F()
            for i,l,m in product(range(d+1),range(c+1),range(cold+1)):
                j = i+l+m
                if (b<2 and j) or (hits!=threshold and j>hits):
                    continue
                z = comb(d,i)*comb(c,l)*comb(cold,m)*F((3*t)**j*rate**i*32**l*15**m,65536**j)
                if not j:
                    total += z*part(0,-1)
                    continue
                if i:
                    choices,scale = schedules(2,2 if b>=4 else 1,t),rate
                elif l:
                    choices,scale = (*schedules(3,2,t),(15,)*t),32
                else:
                    choices,scale = [(15,)*t],15
                total += z*max(sum(x*part(j,u) for u,x in enumerate(row))
                               for row in choices)/(t*scale)
            return total

        ans = sum(F(comb(q,n),2**q)*go(0,n,q-n,0,0,0,count) for n in range(q+1))
        go.cache_clear()
        word.cache_clear()
        return ans

    return [exact(k) for k in range(threshold+1)]


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    from coverage_transfer import caps, kernels
    parts = reference(kernels(4),4,8)
    ratio = sum(parts)/caps()[4]
    assert 0<ratio<1
    print('q=4 exact ratio',ratio,float(ratio))
