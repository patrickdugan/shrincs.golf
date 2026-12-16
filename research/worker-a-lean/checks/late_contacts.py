"""Late partners of a direct positive endpoint, preserving its final word."""
from fractions import Fraction as F
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from mean_pinned import build, check, denomin, encode, schedules
from water_cohorts import weight, cut, R, S_ROOM, N
from water_windows import M
from word_profiles import profile, ranks, signature
from last_word_joint import joint_fee, joint_means, ROUND

AUDIT = Path(__file__).resolve().parents[1]/'audit'


def terminal_check():
    # From departure to layer 49, the last four target bits range
    # over a single interval of 16 consecutive integers. Translate by
    # the all-zero continuation of the target's departure position.
    for g in range(4,50):
        size = 1<<g
        if g>=10:
            assert ((size+M-1)//M)*1024<=size
            continue
        target = set(range(size))
        for delta in (-2,-1,1,2):
            assert target.isdisjoint((delta*size+i)%M for i in range(size))
    # Relative displacements at the partner. Before nine fresh
    # bits neither its position nor a site within seven of half
    # the modulus is reachable from a nonzero departure of size <=2.
    for g in range(50):
        if g<9:
            assert 3*(1<<g)-1 < M//2-7
        else:
            assert ((1<<g)+M-1)//M*512<=1<<g
    # Follow the zero-child ray from each possible virtual sibling.
    # A supplied child requires the parent displaced by -1/2.
    half = pow(2,-1,M)
    for y in range(16):
        for start in range(1,4):
            node = (y>>(4-start))^1
            for k in range(start,4):
                alt = (node-half)%M
                assert alt>=1<<k  # neither on label can supply it
                assert abs(alt-(y>>(4-k))-M//2)<=7
                node *= 2
    assert F(21,20)**16>=2


def solve():
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile(mode='w+') as f:
        exe = Path(tmp)/'late'
        subprocess.run(['g++','-std=c++17','-O3',str(Path(__file__).with_suffix('.cpp')),
                        '-o',exe],check=True)
        print(32,file=f)
        for t in (5,4):
            data = build(t,32)
            check(t,data)
            for age,radius in ((2,1),(2,2),(3,2)):
                for row in schedules(age,radius,t):
                    print(*row,file=f)
            for (n,j,u),v in data.items():
                den = denomin(t,n,j,u)
                print(n,j,u,*(encode(x,den) for x in v),file=f)
            print(-1,file=f)
        # Add back the equal tails to recover the full one-target
        # mean, independently computed from the pinned polynomial.
        same = ranks(*signature(profile(0,[0,0])[-5:]))
        diagonal = sum(x*p for x,p in same.items())/(R*256)
        assert joint_means()[1]+diagonal == F(data[2,0,-1][0],denomin(4,2,0,-1))
        for q in range(2,33):
            fee = joint_fee(q)
            print(encode(fee.numerator,fee.denominator),file=f)
        f.seek(0)
        lines = subprocess.check_output([exe],stdin=f,text=True).splitlines()
    assert len(lines)==31
    for q,line in enumerate(lines,2):
        i,x,e,y,k = map(int,line.split())
        assert q==i
        yield q,x*F(2)**e,y*F(2)**k


def ratio(q,m,rounding=F(21,20)):
    return weight(q)*rounding*F(cut,R**10)*m/(S_ROOM*N)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    terminal_check()
    base = {r['q']:F(r['direct']) for r in json.loads((AUDIT/'coverage_transfer.json').read_text())}
    rows = []
    for q,m,j in solve():
        old = min(q-1,15)*base[q]
        assert 0<m<=old*F(100001,100000)
        new = ratio(q,min(old,m))
        joint = ratio(q,min(old,m,j),ROUND)
        assert 0<joint<=new
        if q==16:
            assert joint<ratio(q,m,ROUND)<new<1<ratio(q,old)
        print(q,float(ratio(q,old)),float(new),float(joint))
        rows.append(dict(q=q,terminal_mean=str(m),direct_ratio=str(new),
                         previous_ratio=str(ratio(q,old)),joint_mean=str(j),
                         joint_fee=str(joint_fee(q)),joint_ratio=str(joint)))
    if '--write' in sys.argv:
        (AUDIT/'late_contacts.json').write_text(json.dumps(rows,indent=2)+'\n')


if __name__=='__main__':
    main()
