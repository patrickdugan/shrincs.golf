"""First virtual sibling and two-ray restart bounds. All rounding is upward."""
from fractions import Fraction as F
from functools import cache
from math import comb
from pathlib import Path
import json
import sys

from water_cohorts import S, costs, score, up
from water_bin_kernel import distribution
from water_marked import partner_counts
from water_rays import charge

POWER = 13
AUDIT = Path(__file__).resolve().parents[1]/"audit"


def grid(v):
    return F(up(v.numerator*S,v.denominator),S)


@cache
def word(n,j,t):
    # Bin integral and five full-depth marginals. A large active
    # count keeps the unrestricted outgoing polynomial for this block.
    if n+j<=6:
        data = distribution(n,j,(1,)*t,0,range(n+j+1) if t==5 else (0,),
                            selected=True,splits=True)
        def moment(row):
            return up(sum(x*w for x,w in zip(row,score(POWER))),S)
        return tuple((k,tuple(map(moment,v))) for k,v in data.items() if any(v[0]))
    if t==4:
        return ((0,(S,)*6),)
    # A uniform off action joins and stays with probability 31/240.
    assert sum(2**i for i in range(5))==31
    row = [0]*(n+j+1)
    for a in range(n+1):
        for b in range(j+1):
            row[a+b] += comb(n,a)*31**(n-a)*comb(j,b)*31**b*209**(j-b)
    den = 32**n*240**j
    assert sum(row)==den
    return tuple((k,(up(x*S,den),)*6) for k,x in enumerate(row))


def evaluate(q,direct):
    if q==1:
        return (F(),)*3
    tail = partner_counts(q)
    # Early partners split at 0..45. A positive partner splitting
    # after the first bit needs a saturated coordinate in this target.
    late = F(65,2)  # diagonal plus 15 * 2 * 21/20
    assert len(tail)==46

    @cache
    def matrix(n,gap,t):
        rows = [[0]*6 for _ in range(q+1)]
        for j in range(q-n+1 if gap else 1):
            rate = up(S*comb(q-n,j)*(3*t)**j,1<<((gap+1)*j))
            for k,col in word(n,j,t):
                for u,x in enumerate(col):
                    rows[k][u] += x*rate
        return tuple((k,tuple(up(x,S) for x in col))
                     for k,col in enumerate(rows) if col[0])

    @cache
    def segment(gap,count,last):
        # gap=0 is the actual binary root. Other starts follow a
        # fixed history and gap independent bits. A later reset cannot
        # return within nine bits, including on the radius-two branch.
        if count==0:
            return [(comb(q,n)*(S>>q) if not gap else
                     up(S*comb(q,n),1<<(gap*n)),0) for n in range(q+1)]
        prev = segment(gap,count-1,False)
        u = 5*(count-1)
        # No ring action in the first ten binary slots. For the
        # restarted rows no partner columns are needed.
        g = (min(9 if u>=10 else 11,gap+u) if gap else
             0 if u<10 else 10 if u<20 else 9)
        row = [[0,0] for _ in range(q+1)]
        for n,(x,y) in enumerate(prev):
            if not x:
                continue
            for k,col in matrix(n,g,4 if last else 5):
                row[k][0] += x*col[0]
                if not gap:
                    row[k][1] += y*col[0]+x*sum(a*b for a,b in zip(tail[u+1:],col[1:]))
        return [(up(x,S),up(y,S)) for x,y in row]

    @cache
    def prefix(gap,count,last):
        row = segment(gap,count,last)
        return min(F(1),F(sum(x for x,y in row),S)),F(sum(y for x,y in row),S)

    remaining = {}
    @cache
    def marked(root,l):
        return grid(charge(q,root,l,remaining))

    def restart(l,start):
        gap = min(11,start-l) if l>=0 else 0
        candidates = [(l,F(1),F())]
        best = F(1)
        extra = early = F()
        for u in range(start,50,5):
            # The first non-direct block includes the mask at root-1.
            # Prefix factors end before either ray is inspected. Factors
            # crossing a witness interval are bounded by one.
            for root in range(u+1,min(u+6,49)):
                extra += min(x*marked(root,d) for d,x,y in candidates)
                if l<0:
                    early += min((y+x*sum(tail[max(1,d+1):]))*marked(root,d)
                                 for d,x,y in candidates)
            e = min(49,u+5)
            x,y = prefix(gap,(u-start)//5+1,u==45)
            if l>=0:
                best = min(best,extra+x*remaining[e])
            candidates.append((e,x,y))
            if l>=0 and extra>=best:
                break
        if l>=0:
            return grid(best)
        return extra,early,y

    for l in reversed(range(10,50)):
        # A new test starts strictly later than the previous exposure.
        remaining[l] = min([F(1)]+[restart(l,s) for s in range(5*(l//5+1),50,5)])
    extra,early,splits = restart(-1,0)
    p,d = costs(q,POWER,extra)
    p += F(direct['path_ratio'])
    d += F(direct['diagonal_ratio'])
    # For histories without a virtual sibling, also compare the
    # saturated marginal sum with the full direct diagonal envelope.
    e = min(costs(q,POWER,splits)[1],sum(tail[1:])*F(direct['diagonal_ratio']))
    pair = (late+tail[0])*d+e+costs(q,POWER,early)[1]
    assert 0<=d<=pair and p>=0
    marked.cache_clear()
    prefix.cache_clear()
    segment.cache_clear()
    matrix.cache_clear()
    return p,pair,d


def main():
    data = json.loads((AUDIT/'water_phase.json').read_text())
    assert [x["q"] for x in data]==list(range(1,33))
    rows = []
    path = pair = F()
    print(" q   path/room      pair/room      diagonal/room")
    for x in data:
        q = x['q']
        a,b,c = evaluate(q,x)
        print(f"{q:2}",*(f"{float(t):14.8g}" for t in (a,b,c)),flush=True)
        rows.append(dict(q=q,path_ratio=str(a),pair_ratio=str(b),diagonal_ratio=str(c)))
        path += a
        pair += b
    ok = max(path,pair)<1
    print("Sums / rooms",float(path),float(pair))
    print("Two-ray gate","PASS" if ok else "OPEN")
    if "--write" in sys.argv:
        (AUDIT/"water_renewal.json").write_text(json.dumps(rows,indent=2)+"\n")
    return 0 if ok else 1


if __name__=='__main__':
    sys.exit(main())
