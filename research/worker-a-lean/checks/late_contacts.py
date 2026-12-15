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
        f.seek(0)
        lines = subprocess.check_output([exe],stdin=f,text=True).splitlines()
    assert len(lines)==31
    for q,line in enumerate(lines,2):
        i,x,e = map(int,line.split())
        assert q==i
        yield q,x*F(2)**e


def ratio(q,m):
    return weight(q)*F(21,20)*F(cut,R**10)*m/(S_ROOM*N)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    terminal_check()
    base = {r['q']:F(r['direct']) for r in json.loads((AUDIT/'coverage_transfer.json').read_text())}
    rows = []
    for q,m in solve():
        old = min(q-1,15)*base[q]
        assert 0<m<=old*F(100001,100000)
        new = ratio(q,min(old,m))
        if q==16:
            assert new<1<ratio(q,old)
        print(q,float(ratio(q,old)),float(new))
        rows.append(dict(q=q,terminal_mean=str(m),direct_ratio=str(new),
                         previous_ratio=str(ratio(q,old))))
    if '--write' in sys.argv:
        (AUDIT/'late_contacts.json').write_text(json.dumps(rows,indent=2)+'\n')


if __name__=='__main__':
    main()
