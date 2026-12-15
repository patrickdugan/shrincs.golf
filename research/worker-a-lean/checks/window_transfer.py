"""Reprice the complete load-eight transfer with adjacent blocks retained."""
from fractions import Fraction as F
from pathlib import Path
import json
import subprocess
import sys
import tempfile

from activation_sites import Q, window_price
from cohort_transfer import pack
from coverage_transfer import AUDIT, caps, kernels, write_laws


def solve():
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile(mode='w+') as f:
        exe = Path(tmp)/'transfer'
        subprocess.run(['g++','-std=c++17','-O3',str(Path(__file__).with_suffix('.cpp')),
                        '-o',exe],check=True)
        write_laws(f,kernels(Q),Q)
        for l in range(10):
            for d in range(Q+1):
                for r in range(Q-d+1):
                    for s in range(Q-r+1):
                        for c in range(s+1):
                            for sleep in range(min(2,Q-r-d)+1):
                                for i in range(5*l+1,min(5*l+6,49)):
                                    print(pack(*window_price(i,d,Q-r,s,c,sleep)),file=f)
            print('prepared block',l,flush=True)
        f.seek(0)
        data = subprocess.check_output([exe],text=True,stdin=f).splitlines()
    assert len(data)==2*Q+1
    parts = []
    for j,line in enumerate(data):
        a,*v = map(int,line.split())
        assert a==j and len(v)==6
        d,x,m = (z*F(2)**e for z,e in zip(v[::2],v[1::2],strict=True))
        parts.append(dict(direct=str(d),transfer=str(x),marked=str(m)))
    return parts


def totals(parts,baseline):
    assert len(parts)==len(baseline['parts'])==2*Q+1 and baseline['q']==Q
    for x,y in zip(parts,baseline['parts'],strict=True):
        assert 0<=F(x['direct'])<=F(x['transfer']) and F(x['marked'])>=0
        # The extra maxima can raise the direct endpoint slightly.
        assert F(y['direct'])*F(9999,10000)<=F(x['direct'])<=F(y['direct'])*F(101,100)
    total = sum(F(p['transfer']) for p in parts)
    marked = sum(F(p['marked']) for p in parts)
    assert 0<total<caps()[Q]<F(baseline['coverage'])
    return total,min(marked,total,F(baseline['marked']))


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    base = next(x for x in json.loads((AUDIT/'activation_transfer.json').read_text()) if x['q']==Q)
    parts = solve()
    total,marked = totals(parts,base)
    report = dict(q=Q,parts=parts,coverage=str(total),marked=str(marked),ratio=str(total/caps()[Q]))
    print('load',Q,'coverage',report['ratio'],float(total/caps()[Q]))
    if '--write' in sys.argv:
        (AUDIT/'window_transfer.json').write_text(json.dumps(report,indent=2)+'\n')


if __name__=='__main__':
    main()
