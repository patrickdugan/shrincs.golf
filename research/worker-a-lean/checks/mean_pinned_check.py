"""Independent scalar recursion for the first three pinned mean rows."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb
import json
import sys
from mean_all30 import BASE,caps
from mean_rank import build,denomin
from water_slot_ages import schedules


def reference(q,kernels):
    @cache
    def go(b,n,a,d,c):
        if b==10:
            return 1
        t = 4 if b==9 else 5
        cold = q-n-a-d-c
        assert cold>=0
        rate = 64 if b>=4 else 32
        choices = (range(d+1),range(c+1),range(cold+1))
        v = F()
        @cache
        def part(j,pin):
            r = kernels[t][n,j,pin]
            return sum(x*go(b+1,k,n+j-k,a,min(d,q-n-a-j))
                       for k,x in enumerate(r))/F(denomin(t,n,j,pin))
        for i,l,m in product(*choices):
            j = i+l+m
            if b<2 and j:
                continue
            z = comb(d,i)*comb(c,l)*comb(cold,m)
            z *= F((3*t)**j * rate**i * 32**l * 15**m,65536**j)
            if j==1 or (2<=j<=4 and n+j<=8):
                if i:
                    h = schedules(2,2 if b>=4 else 1,t)
                    scale = rate
                elif l:
                    h = (*schedules(3,2,t),(15,)*t)
                    scale = 32
                else:
                    h = [(15,)*t]
                    scale = 15
                z *= max(sum(x*part(j,u) for u,x in enumerate(s)) for s in h)/(t*scale)
            else:
                z *= part(j,-1)
            v += z
        part.cache_clear()
        return v
    out = sum(comb(q,n)*go(0,n,q-n,0,0) for n in range(q+1))/2**q
    go.cache_clear()
    return out


def main():
    data = json.loads((BASE/'audit/mean_pinned.json').read_text())
    kernels = {t:build(t,11) for t in (4,5)}
    exact = []
    for item,q in zip(data,(4,8,11)):
        assert item['q']==q
        x = reference(q,kernels)
        y = F(item['direct_mean_upper'])
        assert x<=y<=x*F(100001,100000)
        exact.append(dict(q=q,expansion=str(x),expansion_ratio=str(x/caps()[q]),
                          relative_rounding=str(y/x-1)))
        print(q,"relative upward error",float(y/x-1),flush=True)
    assert len(data)==30 and all(0<F(x['ratio'])<1 for x in data)
    assert len(exact)==3
    if '--write' in sys.argv:
        (BASE/'audit/mean_pinned_exact.json').write_text(json.dumps(exact,indent=2)+'\n')
    print("All thirty direct coverage bounds below cap")


if __name__=='__main__':
    main()
