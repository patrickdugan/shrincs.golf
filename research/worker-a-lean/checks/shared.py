"""Independent tests of the local block formulas. No claim about aggregate load bounds."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import prod
from random import Random

words = [x for x in product(range(7), repeat=5) if sum(x) == 12]
assert len(words) == 1190
digits = tuple(range(5))

@lru_cache(None)
def by_sum(bounds):
    # Coefficient of x^12 in the product of the five bounded geometric series.
    a = [1] + [0]*12
    for bound in bounds:
        a = [sum(a[max(0, i-bound+1):i+1]) for i in range(13)]
    return a[-1]

def level(c,z):
    mask,readers = c
    return tuple(7 if i in mask else max((z[d][i]+1 for d in readers[i]), default=0)
                 for i in digits)

def limits(c,v,d):
    mask,readers = c
    return tuple(7 if i in mask or d not in readers[i] else v[i] for i in digits)

def joint(q,a,b,v,w):
    if any(v[i]<7 for i in a[0]) or any(w[i]<7 for i in b[0]):
        return 0
    return prod(by_sum(tuple(map(min, limits(a,v,d), limits(b,w,d)))) for d in range(q))

def delta(f,v):
    if not v:
        return f(())
    def reduced(x):
        return delta(lambda u:f((x,)+u),v[1:])
    hi = reduced(v[0])
    lo = reduced(v[0]-1) if v[0] else 0
    assert hi >= lo
    return hi-lo

def check_small():
    # The donor words are shared between both channels, including two overlapping coordinates.
    a = ({1,3},((0,),(),(1,),(),(0,1)))
    b = ({0,3},((),(0,1),(1,),(),(0,)))
    left = [level(a,(x,x)) for x in words]
    assert len(left) == 1190
    hist = Counter()
    for x in words:
        for y in words:
            u = (x[0]+1,7,y[2]+1,7,max(x[4],y[4])+1)
            v = (7,max(x[1],y[1])+1,y[2]+1,7,x[4]+1)
            hist[u,v] += 1
    assert sum(hist.values()) == 1190**2
    rng = Random(2748)
    samples = rng.sample(sorted(hist), 16)
    for _ in range(8):
        x,y = rng.choice(words),rng.choice(words)
        samples.append((level(a,(x,y)),level(b,(x,y))))
    samples.append(((7,)*5,(7,)*5))
    samples.append(((0,)*5,(0,)*5))
    for v,w in samples:
        direct = sum(n for (x,y),n in hist.items() if
                     all(x[i]<=v[i] and y[i]<=w[i] for i in digits))
        assert joint(2,a,b,v,w) == direct
        exact = delta(lambda t: joint(2,a,b,t[:5],t[5:]),v+w)
        assert exact == hist[v,w]
    print('q=2 histories',1190**2,'distinct joint heights',len(hist),'CDF and atom checks',len(samples))

def check_shared():
    # Same-coordinate overlap and a deterministic full cut, with eleven donors.
    a = ({1,3},(tuple(range(5)),(),tuple(range(2,10)),(),(9,10)))
    b = ({0,3},((),tuple(range(1,8)),tuple(range(3,10)),(),(9,10)))
    v,w = (6,7,6,7,6),(7,5,5,7,6)
    exact = joint(11,a,b,v,w)
    brute_per_donor = prod(sum(all((i in a[0] or d not in a[1][i] or x[i] < v[i]) and
                                    (i in b[0] or d not in b[1][i] or x[i] < w[i])
                                    for i in digits) for x in words) for d in range(11))
    assert exact == brute_per_donor
    separated = joint(11,a,a,v,v)*joint(11,b,b,w,w)
    assert exact*1190**11 != separated
    print('q=11 synthetic joint count',exact,'denominator',1190**11)

def check_chain():
    rng = Random(2748)
    cutoff = 370150608313519499900607
    def calc(x):
        return max(0,((1190**32)//x**32).bit_length()-1)
    def excess(i):
        lo,hi = 0,1190**10+1
        while hi-lo>1:
            m = (lo+hi)//2
            if (m**32<<i) <= (1190**10)**32:
                lo=m
            else: hi=m
        return max(0,lo-cutoff)
    for _ in range(4):
        rows = [[(rng.randrange(12,1191),rng.randrange(1,100)) for _ in range(2)] for _ in range(10)]
        rows[1][1] = (0,5)
        price = [excess(i) for i in range(764)]
        for row in reversed(rows):
            price = [sum(w*price[k+calc(x)] for x,w in row if x and k+calc(x)<764) for k in range(764)]
        direct = sum(prod(w for x,w in draws)*excess(sum(calc(x) for x,w in draws))
                     for draws in product(*rows) if all(x for x,w in draws))
        assert direct == price[0] and direct>0
    print('four ten-block test cases agree with exhaustive product sums')

if __name__ == '__main__':
    check_small()
    check_shared()
    check_chain()
