"""Integer certificate for a cyclic upper interpolation of the two payoffs."""
from functools import cache
from math import comb
from pathlib import Path
from fractions import Fraction as F
import subprocess
import tempfile
import json
import sys

import water_cohorts as c
from water_cohorts import up,S,R,cut,weight,P_ROOM,S_ROOM,N
from water import path
from water_bin_kernel import distribution,pinned
from water_slot_ages import schedules

STEP = 8
SIZE = 96
PERIOD = STEP*SIZE
POWER = 13
UNIT = 1<<24


def down(h):
    a,i = divmod(h,STEP)
    return a%SIZE,(a+1)%SIZE,i


def guarantee(grid):
    # The unknown remainders can even be chosen adaptively. For the
    # final round, the exact total after rounding must be on the grid.
    lo = [((STEP-i)*grid[a]+i*grid[b])//STEP
          for a,b,i in map(down,range(PERIOD))]
    for _ in range(9):
        lo = [min(((STEP-i)*lo[h-i]+i*lo[(h-i+STEP)%PERIOD])//STEP
                  for i in range(STEP)) for h in range(PERIOD)]
    return lo


def cover(required):
    # Inflate only where a ten-round adverse rounding can lower payment.
    grid = required[::STEP]
    for _ in range(5):
        lower = guarantee(grid)
        for h,x in enumerate(required):
            if lower[h]<x:
                a,b,i = down(h)
                bump = (x-lower[h])//2
                grid[a] += bump*(STEP-i)//STEP
                grid[b] += bump*i//STEP
    err = max(0,max(a-b for a,b in zip(required,guarantee(grid))))
    grid = [x+err for x in grid]
    assert all(a<=b for a,b in zip(required,guarantee(grid)))
    return grid


def payoffs():
    p,d = [0]*PERIOD,[0]*PERIOD
    for h,v in enumerate(path[:3261]):
        if v==0:
            continue
        a,b = divmod(h,256)
        low = (c.score(POWER)[b]-1) >> (a*POWER)
        assert low>0
        j = h%PERIOD
        p[j] = max(p[j],up(S*S*max(v-cut,0),low*R**10))
        d[j] = max(d[j],up(S*S*min(v,cut)**2,low*R**20))
    return cover(p),cover(d)


def encode(v):
    # All data supplied to the native loop are dyadic upper endpoints.
    b = max(v).bit_length()-24
    assert b>=0
    w = [up(x,1<<b) for x in v]
    return ' '.join(map(str,[b-200]+w))


def transform(row):
    out = [0]*SIZE
    for h,(x,a) in enumerate(zip(row,c.score(POWER))):
        if x:
            i,j,r = down(h)
            out[i] += (STEP-r)*a*x
            out[j] += r*a*x
    return [up(x,STEP*S) for x in out]


def tables(stream,limit):
    print(SIZE,8,4,file=stream)
    for grid in payoffs():
        print(encode(grid),file=stream)
    for t in (5,4):
        for age,radius in ((2,1),(2,2),(3,2)):
            for h in schedules(age,radius,t):
                print(*h,file=stream)
        for total in range(limit+1):
            for j in range(total+1):
                n = total-j
                pin = 2<=j<=4 and total<=8
                for slot in range(t if j==1 or pin else 1):
                    if j==1:
                        rates = tuple(int(s==slot) for s in range(t))
                        law = distribution(n,1,rates,0,range(n+2) if t==5 else (0,),
                                           selected=True)
                    elif pin:
                        law = pinned(n,j,t,slot)
                    else:
                        law = c.selected(n,j,t)
                    for k,row in law.items():
                        if any(row):
                            print(n,j,slot,k,encode(transform(row)),file=stream)
        print(-1,file=stream)


def prepare():
    from concurrent.futures import ThreadPoolExecutor
    from water_bin_kernel import native
    native()
    def job(x):
        n,j,t = x
        if j!=1 and not (2<=j<=4 and n+j<=8):
            c.selected(n,j,t)
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(job, ((n,m-n,t) for m in reversed(range(33))
                            for n in range(m+1) for t in (5,4))))


def run():
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp)/"phase"
        subprocess.run(["g++","-O3","-march=native","-std=c++17",
                        str(Path(__file__).with_suffix(".cpp")),"-o",str(f)],check=True)
        prepare()
        with tempfile.TemporaryFile(mode="w+") as stream:
            tables(stream,32)
            stream.seek(0)
            data = subprocess.check_output([str(f),"2","32","7"],stdin=stream,text=True)
    yield 1,F(),F()
    for line in data.splitlines():
        q,a,b,x,y = map(int,line.split())
        yield q,weight(q)*a*F(2)**b/P_ROOM,weight(q)*x*F(2)**y/(N*S_ROOM)


def main():
    folder = Path(__file__).resolve().parents[1]/"audit"
    p = d = F()
    rows = []
    print("Direct histories only. Load, path / room, diagonal / room")
    for q,a,b in run():
        assert q==len(rows)+1 and a>=0 and b>=0
        p += a
        d += b
        print(q,float(a),float(b))
        rows.append(dict(q=q,path_ratio=str(a),diagonal_ratio=str(b)))
    assert len(rows)==32
    print("Direct totals",float(p),float(d))
    if "--write" in sys.argv:
        (folder/"water_phase.json").write_text(json.dumps(rows,indent=2)+"\n")
    return 0 if max(p,d)<F(4,5) else 1


if __name__=="__main__":
    sys.exit(main())
