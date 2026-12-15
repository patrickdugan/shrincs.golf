"""Joint upper tails of terminal-labelled conditional word coverage."""
from bisect import bisect_left
from fractions import Fraction as F
from functools import cache
from math import isqrt

from mask_counts import GRID,units
from mean_all30 import sites,up
from reader_moments import WIDTH,POWERS,STARTS,moments
from reader_words import envelope as coarse
from reader_slots import envelope, LIMIT
import reader_blocks

# Round a positive conditional rank up to its next envelope value.
# Every (m,r) producing that rank still dominates the rounded value.
# Use the older 395 values only as an upward quantization grid.
LEVELS = sorted(set(coarse().values()))
ORD = [units(x) for x in LEVELS]
ROOT = [isqrt(x*GRID-1)+1 for x in ORD]
STEPS = [[x-y for x,y in zip(row,[0]+row)] for row in (ORD,ROOT)]


@cache
def projection(b):
    # b earlier coordinates are free masks. With m actual suffix
    # masks, exactly k nonterminal unmasked coordinates remain.
    # On positive histories each needs a read. In every touched
    # nonterminal block choose a primary with at least one such read.
    # The final primary is prescribed by the terminal label.
    out = []
    z = envelope()
    for m in range(50-b):
        k = 49-b-m
        primary = (max(0,k-4)+4)//5
        out.append([(bisect_left(LEVELS,z[b+m,r]),max(k,primary+r)) for r in range(LIMIT*k+1)])
    return out


def at_start(q,b):
    """Tail of the rounded suffix price times terminal multiplicity."""
    gain = max(0,WIDTH-max((sites(q)[j] for j in range(b+11,49)),default=0))
    rows = []
    for a,h in POWERS:
        x,c = moments()[b,a,h]
        # Conditional on the fixed target. Pick the terminal label
        # before drawing paths. No independence between M and R.
        rows.append((a*gain,h,units(q*c*x**(q-1))))
    base = min(v for _,_,v in rows)
    mass = [0]*len(LEVELS)
    for m,group in enumerate(projection(b)):
        # For one fixed mask count take a tail in r, not a sum over r.
        # Multiple thresholds may have the same read requirement.
        last = -1
        prev = None
        for j,reads in group:
            if reads!=last:
                bound = min(up(v,1<<((a*m+h*reads)//WIDTH)) for a,h,v in rows)
                last = reads
            mass[j] += bound
            # Remove this atom from the thresholds reached by the
            # previous r. Those already pay a superset of the event.
            if prev is not None:
                mass[prev] -= bound
            prev = j
    total = 0
    for i in reversed(range(len(mass))):
        total += mass[i]
        mass[i] = min(base,total)
    assert all(x>=y>=0 for x,y in zip(mass,mass[1:]))
    return mass


@cache
def tails(q):
    # The suffix score can only increase upon granting additional
    # masks at the beginning. Intersect at every later starting date.
    result = {}
    for b in reversed(STARTS):
        t = at_start(q,b)
        if b in reader_blocks.STARTS:
            t = list(map(min,t,reader_blocks.bounds(q,b,LEVELS)))
        if result:
            t = list(map(min,t,result[next_b]))
        result[b] = t
        next_b = b
    return result


def tail(q,i):
    return tails(q)[next(b for b in STARTS if b>=i)]


def integral(q,cap,i=0):
    u = units(cap)
    return F(sum(d*min(u,x) for d,x in zip(STEPS[0],tail(q,i),strict=True)),GRID**2)


@cache
def scaled(q,i,other):
    return [up(t*other.numerator,other.denominator) for t in tail(q,i)]


def both(q,cap,i,j,other_i,other_j):
    # Joint tail min(cap, H_j*T_i, H_i*T_j). No independent draws
    # of donor words or donor paths across the split.
    u = units(cap)
    l,r = scaled(q,i,other_i),scaled(q,j,other_j)
    d = STEPS[1]
    v = sum(a*min(u,t) for a,t in zip(d,r))
    k = flat = total = 0
    for a,t in zip(d,l):
        t = min(u,t)
        while k<len(r) and r[k]>=t:
            flat += d[k]
            v -= d[k]*min(u,r[k])
            k += 1
        total += a*(v+flat*t)
    return F(total,GRID**3)


def check():
    for q in (2,11,32,80):
        for b in STARTS:
            t = tail(q,b)
            assert all(x>=y>=0 for x,y in zip(t,t[1:]))
            cap = F(q)
            x = integral(q,cap,b)
            assert x==sum(F(p*(u-v),GRID**2) for p,u,v in zip(ORD,t,t[1:]+[0]))
            assert x<=q
        print(q,'terminal-weighted full word upper',float(integral(q,F(q))))
    for i,j in [(0,0),(10,35),(30,15),(48,48)]:
        a,b,c = F(1,37),F(1,87),F(1,10**12)
        x,y = scaled(2,i,a),scaled(2,j,b)
        brute = sum(d*e*min(units(c),s,t) for d,s in zip(STEPS[1],x)
                    for e,t in zip(STEPS[1],y))
        assert both(2,c,i,j,a,b)==F(brute,GRID**3)
    print(len(LEVELS),'levels and four literal split sums verified')


if __name__=='__main__':
    check()
