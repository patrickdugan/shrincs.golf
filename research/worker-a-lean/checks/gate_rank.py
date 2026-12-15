"""Joint counts of exact off-action slots and failed word coordinates."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from mean_rank import corners, eligible, failure_corners, failure_laws


def gated(t,limit=8):
    data = []
    x,_ = failure_corners()
    for line,row in zip(corners(t),x,strict=True):
        c,a,b,_,_,*pins = map(int,line.split())
        tests = sum(1<<i for i in range(eligible(t)) if row[i]!=7)
        data.append(' '.join(map(str,[tests,c,a,b,*pins])))
    with TemporaryDirectory() as temp:
        exe = Path(temp)/'gate'
        subprocess.run(['g++','-O3','-std=c++17',str(Path(__file__).with_suffix('.cpp')),
                        '-o',exe,'-lgmpxx','-lgmp'],check=True)
        result = subprocess.check_output([exe],input=f'{t} {limit}\n'+'\n'.join(data),text=True)
    out = {}
    for line in result.splitlines():
        n,j,u,m,*v = map(int,line.split())
        assert 0<m<1<<t and m.bit_count()<=j and (u==-1 or m>>u&1)
        assert len(v)==(1<<eligible(t))*(n+j+1 if t==5 else 1) and min(v)>=0
        assert m not in out.setdefault((n,j,u),{})
        out[n,j,u][m]=v
    return out


def check(t,limit,data,laws):
    count=0
    for n,j,u in laws[0]:
        if j<2 or n+j>limit or (j<=4 and u<0):
            continue
        v=data[n,j,u]
        total=[sum(col) for col in zip(*v.values(),strict=True)]
        expected=[x for col in zip(*(law[n,j,u] for law in laws),strict=True) for x in col]
        assert total==expected
        count+=1
    assert count==len(data)
    print(t,'action/failed-set marginals agree on all',count,'rows through',limit,flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    for t in (4,5):
        check(t,8,gated(t),failure_laws(t,8))
