"""Exact-rational upper means of the ten-block direct coverage product."""
from fractions import Fraction as F
from pathlib import Path
import subprocess
import tempfile
import json
import sys

from mean_all30 import caps, BASE, up
from mean_rank import build, check, denomin
from water_slot_ages import schedules


def encode(n,d):
    if not n:
        return '0 0'
    e = n.bit_length()-d.bit_length()-29
    if (n<<max(0,-e)) < ((d<<max(0,e))<<29):
        e -= 1
    x = up(n<<max(0,-e),d<<max(0,e))
    assert 1<<29<=x<=1<<30 and (x-1)*F(2)**e<F(n,d)<=x*F(2)**e
    return f'{x} {e}'


def solve(limits,source=build):
    limit = max(limits)
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile(mode='w+') as f:
        exe = Path(tmp)/'mean'
        subprocess.run(['g++','-std=c++17','-O3',str(Path(__file__).with_suffix('.cpp')),
                        '-o',exe],check=True)
        print(limit,file=f)
        for t in (5,4):
            data = source(t,limit)
            check(t,data)
            for age,radius in ((2,1),(2,2),(3,2)):
                for row in schedules(age,radius,t):
                    print(*row,file=f)
            for (n,j,u),v in data.items():
                den = denomin(t,n,j,u)
                print(n,j,u,*(encode(x,den) for x in v),file=f)
            print(-1,file=f)
        print(*limits,file=f)
        f.seek(0)
        with subprocess.Popen([exe],stdin=f,stdout=subprocess.PIPE,text=True) as p:
            for line in p.stdout:
                q,x,e = map(int,line.split())
                yield q,x*F(2)**e
            assert p.wait()==0


def main(source=build):
    limits = caps()
    rows = []
    print("Positive direct histories only. No two-parent or split charges.")
    for q,v in solve(limits,source):
        ratio = v/limits[q]
        print(q,float(ratio),flush=True)
        assert 0<v<=1
        rows.append(dict(q=q,direct_mean_upper=str(v),ratio=str(ratio)))
    assert [x['q'] for x in rows]==list(limits)
    if '--write' in sys.argv:
        (BASE/'audit/mean_pinned.json').write_text(json.dumps(rows,indent=2)+'\n')


if __name__=='__main__':
    main()
