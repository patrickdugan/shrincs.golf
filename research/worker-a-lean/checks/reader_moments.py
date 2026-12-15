"""Concurrent mask and reader-slot moments for an arbitrary fixed target."""
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import subprocess
import tempfile

from mask_kernel import M, S, WIDTH, SCALE, score, upper_power, moments as masks
from word_profiles import points, profile, sibling

# Reader powers in units of 1/1024 bit. At a stay the fair bit
# costs one bit. Do not tilt every stay past that threshold.
POWERS = [(a,b) for a in (0,1,2,3,4,5,6) for b in (0,512,832,960)
          if a<=4 or b==0]
STARTS = (0,5,10,15,20,25,30,35,40,45,48)


def inc(units):
    x,r = divmod((upper_power(units)-SCALE)<<24,SCALE)
    assert not r
    return x


def row(a,b):
    # With the last target bit oriented to zero a reader must land
    # at zero (stay) or two (off-path read). A join can overcount.
    # No off-path read is possible before the ring transition.
    return [inc(a*(score(i)+WIDTH*(i==1))+b*(i in (0,2))) for i in range(M)] + [
        inc(a*WIDTH),inc(b),inc(b),inc(b)]


@cache
def moments():
    keys = [(s,a,b) for s in STARTS for a,b in POWERS]
    rewards = {(a,b):' '.join(map(str,row(a,b))) for a,b in POWERS}
    data = ''.join(f'{s} {rewards[a,b]}\n' for s,a,b in keys)
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/'contact'
        subprocess.run(['g++','-O3','-std=c++17',str(Path(__file__).with_name(
            'mask_kernel.cpp')),'-o',exe],check=True)
        out = subprocess.check_output([exe,'--joint'],input=data,text=True).splitlines()
    result = {k:tuple(F(int(n),S) for n in line.split())
              for k,line in zip(keys,out,strict=True)}
    assert all(x>=1 and 0<c<=x for x,c in result.values())
    return result


def check():
    data = moments()
    old = masks()
    for (s,a,b),(v,t) in data.items():
        if b==0 and (s,a) in old:
            assert (v,t)==old[s,a]
        if a==b==0:
            assert v==1 and t==F((S+M-1)//M,S)
        if s==48:
            p = F((S+M-1)//M,S)
            assert t>=p*F(upper_power(b),SCALE)
            assert v>=1+p*(2**a-1+2*F(inc(b),1<<24))
    # Check orientation and the two possible next bits from EVERY
    # relative residue. A mask and a reader are different emissions.
    for x in range(M):
        for u in (0,1):
            for v in (0,1):
                dest = ((1-2*u)*(2*x+v-u))%M
                assert (dest==1)==((2*x+v)%M==1-u)
                if (2*x+1-v)%M==1-u:
                    assert dest in (0,2)
    for target in (0,2**50-1):
        donors = [target^x for x in (0,1102<<39,(1103<<39)+(1<<38))]
        paths = list(map(points,donors))
        t = points(target)
        for i,(_,readers) in enumerate(profile(target,donors)[:-1]):
            sign = 1-2*((target>>(48-i))&1)
            for j in readers:
                assert sibling(paths[j],i)==sibling(t,i)
                assert sign*(paths[j][i+1]-t[i+1])%M in (0,2)
    print(len(data),'joint kernels checked including all common mask-only projections')
    for s in (0,10,40,48):
        print(s,'mask power 2, reader power 13/16',*data[s,2,832])


if __name__=='__main__':
    check()
