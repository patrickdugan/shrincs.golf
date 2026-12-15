"""A complementary joint tilt on masks and active donor-block pairs."""
from bisect import bisect_left
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import subprocess
import tempfile

from mean_all30 import sites,up
from mean_profile_screen import pay
from reader_moments import inc, M, S, WIDTH, score
from mask_counts import units

POWERS = [(a,h) for a in range(1,4) for h in range(1,5)]
STARTS = range(10,46,5)


def row(a,h):
    # The first active date in each word either starts on the path
    # or uses a half-ring contact. Count even silent half-ring hits.
    half = (M//2,M//2+1)
    return [inc(a*(score(i)+WIDTH*(i==1))+h*WIDTH*(i in half))
            for i in range(M)]+[inc(a*WIDTH),inc(h*WIDTH),inc(h*WIDTH)]


@cache
def moments():
    keys = [(s,a,b) for s in STARTS for a,b in POWERS]
    rewards = {(a,b):' '.join(map(str,row(a,b))) for a,b in POWERS}
    data = ''.join(f'{s} {rewards[a,b]}\n' for s,a,b in keys)
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/'contact'
        subprocess.run(['g++','-O3','-std=c++17',str(Path(__file__).with_name(
            'mask_kernel.cpp')),'-o',exe],check=True)
        out = subprocess.check_output([exe,'--blocks'],input=data,text=True).splitlines()
    result = {k:tuple(F(int(n),S) for n in line.split())
              for k,line in zip(keys,out,strict=True)}
    assert all(x>=1 and 0<c<=x for x,c in result.values())
    return result


@cache
def words(b):
    # Work backwards from the terminal block. Charge up to four
    # active labels per block, granting saturation only at four.
    if b==50:
        return {(0,0):F(1)}
    last = int(b==45)
    out = {}
    for m in range(6-last):
        for n in ([0] if m==5 else range(1,5)):
            z = pay(n,m,last) if 0<n<4 else pay(1,5-last,last)
            for (i,j),v in words(b+5).items():
                key = (m+i,n+j)
                out[key] = max(out.get(key,0),z*v)
    return out


@cache
def projection(b,levels):
    return [(m,n,bisect_left(levels,v)) for (m,n),v in words(b).items()]


def bounds(q,b,levels):
    gain = max(0,WIDTH-max((sites(q)[j] for j in range(b+11,49)),default=0))
    rows = []
    for a,h in POWERS:
        x,c = moments()[b,a,h]
        rows.append((a*gain,h,units(q*c*x**(q-1))))
    # Markov separately for each (m,n) then union. At any rank
    # threshold one can instead use just the least n for each m.
    groups = {}
    for m,n,j in projection(b,tuple(levels)):
        v = min(up(v,1<<((a*m)//WIDTH+h*n)) for a,h,v in rows)
        groups.setdefault(m,[]).append((n,j,v))
    cost = [0]*len(levels)
    for group in groups.values():
        last = -1
        for _,j,v in sorted(group):
            if j>last:
                cost[j] += v
                if last>=0:
                    cost[last] -= v
                last = j
    for i in reversed(range(len(cost)-1)):
        cost[i] += cost[i+1]
    return cost


if __name__=='__main__':
    # Exhaust every start and 4-bit donor continuation against two
    # terminal target suffixes. A terminal occupant always activates.
    for target in (0,9):
        for x in range(M):
            for y in range(16):
                d = x
                active = x==0
                reads = False
                for i in reversed(range(4)):
                    u,v = (target>>i)&1,(y>>i)&1
                    active |= d in (M//2,M//2+1)
                    reads |= (2*d+1-v)%M==1-u
                    d = (2*d+v-u)%M
                assert active or not (reads or d==0)
    for b in STARTS:
        assert words(b)[0,(50-b)//5]==F(1,1190**((50-b)//5))
        assert max(words(b).values())==pay(1,4,True)
    print(len(moments()),'joint block moments and terminal activation checks passed')
