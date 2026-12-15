"""Concurrent direct and virtual sibling charges, conditional on a fixed target."""
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import subprocess
import tempfile

from water_virtual_tail import score, M, WIDTH, upper_power, SCALE

S = 1<<50
POWERS = (1,2,3,4,5,6)
STARTS = (0,2,4,6,8,10,15,20,25,30,35,38,40,45,48)


def native(lines):
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d)/'mask'
        subprocess.run(['g++','-O3','-std=c++17',str(Path(__file__).with_suffix('.cpp')),
                        '-o',exe],check=True)
        data = ''.join(' '.join(map(str,row))+'\n' for row in lines)
        return subprocess.check_output([exe],input=data,text=True).splitlines()


def rewards(power):
    def inc(x):
        a = upper_power(power*x)
        v,r = divmod((a-SCALE)<<24,SCALE)
        assert not r
        return v
    return [inc(score(i)+WIDTH*(i==1)) for i in range(M)]+[inc(WIDTH)]


@cache
def moments():
    """Upper moments, unrestricted and with terminal equality."""
    laws = {r:rewards(r) for r in POWERS}
    keys = [(b,r) for b in STARTS for r in POWERS]
    out = native(([b,*laws[r]] for b,r in keys))
    v = {k:tuple(F(int(a),S) for a in z.split()) for k,z in zip(keys,out,strict=True)}
    assert all(0<t<=a and a>=1 for a,t in v.values())
    return v


def check():
    v = [(i*i*23+97*i+5)%1031 for i in range(M)]
    rows = native(([-g,*v] for g in range(1,11)))
    for g,row in enumerate(rows,1):
        n = 1<<g
        out = list(map(int,row.split()))
        inv = pow(n,-1,M)
        assert len(out)==M
        # Direct enumeration of the fresh suffix and both orientations.
        for t in (0,1,2,M//2,M-2,M-1):
            best = max(sum(v[(sign*inv*(t+z-i))%M] for i in range(n))
                       for sign in (1,-1) for z in range(0,n,2))
            assert out[t]==(best+n-1)//n
        # Direct hit to direct hit is impossible through ten new bits.
        for sign in (1,-1):
            for z in range(0,n,2):
                assert (1+z-sign*n)%M>=n
    print('Exact interval kernels and direct cooldown verified for gaps 1..10',flush=True)
    w = moments()
    for r in POWERS:
        assert w[48,r][0]>=1+F((1<<r)-1,M)
        assert w[48,r][1]==F((S+M-1)//M,S)
        print('anchored at 0, 4, 10, 38',*(float(w[b,r][1]) for b in (0,4,10,38)))
        print('power',r,'single-donor moments starting at 0, 4, 10, 38',
              *(float(w[b,r][0]) for b in (0,4,10,38)),flush=True)


if __name__=='__main__':
    check()
