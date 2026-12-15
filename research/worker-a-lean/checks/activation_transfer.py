"""Refine the simultaneous gate by total off actions at small loads."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from fractions import Fraction as F

from activation_bridge import gates
import activation_sites
from coverage_transfer import AUDIT, caps, encode, kernels, write_laws

LOADS = range(2,12)


def threshold(q):
    return min(16,2*q)


def weights(q,count):
    assert 0<=count<=threshold(q)
    # The last bucket also includes higher counts. Allow every donor
    # to have both a previous and a subsequent activation there.
    return gates(q,2*q if count==threshold(q) else count)


def emit(f,q,count):
    conditioned = q==activation_sites.Q
    print(q,threshold(q),count,int(conditioned),file=f)
    if conditioned:
        for b in range(10):
            for n in range(q+1):
                for j in range(q-n+1):
                    for i in range(5*b+1,min(5*b+6,49)):
                        off,on = activation_sites.at(i)(n,j,count)
                        for v in (off,on-off):
                            print(encode(v.numerator,v.denominator),file=f)
    else:
        print(*(encode(v.numerator,v.denominator) for g in weights(q,count)
                for v in (g.off,g.on-g.off)),file=f)


def solve(laws,loads):
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile(mode='w+') as f:
        exe = Path(tmp)/'transfer'
        subprocess.run(['g++','-std=c++17','-O3',str(Path(__file__).with_suffix('.cpp')),
                        '-o',exe],check=True)
        write_laws(f,laws,max(loads))
        for q in loads:
            for count in range(threshold(q)+1):
                emit(f,q,count)
        f.seek(0)
        with subprocess.Popen([exe],stdin=f,stdout=subprocess.PIPE,text=True) as proc:
            for q in loads:
                parts = []
                for count in range(threshold(q)+1):
                    load,k,*v = map(int,proc.stdout.readline().split())
                    assert (load,k)==(q,count) and len(v)==6
                    d,z,m = (x*F(2)**e for x,e in zip(v[::2],v[1::2]))
                    assert 0<=d<=z and m>=0
                    parts.append(dict(direct=str(d),transfer=str(z),marked=str(m)))
                yield q,parts
            assert not proc.stdout.read() and proc.wait()==0


def totals(q,parts,baseline):
    assert len(parts)==threshold(q)+1 and baseline['q']==q
    total = sum(F(x['transfer']) for x in parts)
    marked = sum(F(x['marked']) for x in parts)
    assert all(0<=F(x['direct'])<=F(x['transfer']) and 0<=F(x['marked']) for x in parts)
    # A subset of histories with no virtual grants keeps the original
    # direct bound, avoiding separate schedule maxima for that term.
    coverage = min(F(baseline['coverage']),total,F(baseline['direct'])+marked)
    return coverage,min(F(baseline['marked']),coverage,marked)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    baseline = {r['q']:r for r in json.loads((AUDIT/'coverage_transfer.json').read_text())}
    laws = kernels(max(LOADS))
    rows = []
    for q,parts in solve(laws,LOADS):
        coverage,marked = totals(q,parts,baseline[q])
        data = dict(q=q,parts=parts,coverage=str(coverage),marked=str(marked))
        if q==4:
            from activation_check import reference
            exact = reference(laws,q,threshold(q))
            for x,row in zip(exact,parts,strict=True):
                assert x<=F(row['transfer'])<=x*F(100001,100000)
            assert sum(exact)<=coverage<caps()[q]
            data['exact_ratio'] = str(sum(exact)/caps()[q])
        rows.append(data)
        print(q,'coverage',float(coverage),'marked',float(marked),
              'ratio',float(coverage/caps()[q]) if q in caps() else '-',flush=True)
    if '--write' in sys.argv:
        (AUDIT/'activation_transfer.json').write_text(json.dumps(rows,indent=2)+'\n')


if __name__=='__main__':
    main()
