"""Cross-check mask tails and quantify the limit of the all-reader envelope."""
from fractions import Fraction as F
from math import comb
import json
import sys

from mean_all30 import BASE,caps,sites
from mean_profile_screen import envelopes
from mask_kernel import WIDTH,M,score
from word_profiles import profile,points,sibling

AUDIT = BASE/'audit'


def prefix(q):
    # Ten disjoint first-difference classes, one for each possible
    # sibling in the binary part. The other 1025 prefixes miss them all.
    # A subset of classes admits 1025+mask prefixes out of 2048.
    z = [0]*11
    for mask in range(1024):
        n = mask.bit_count()
        ways = (1025+mask)**q
        for m in range(n,11):
            z[m] += (-1)**(m-n)*comb(10-n,m-n)*ways
    assert sum(z)==2048**q and min(z)>=0 and z[0]==1025**q
    assert not any(z[q+1:])
    return [F(sum(z[:m+1]),2048**q) for m in range(50)]


def overlap():
    # The same donor supplies the left child of an unoccupied sibling
    # at layer ten and masks the next slot directly.
    for target in (0,(1<<50)-1):
        donors = [x^target for x in (0,1102<<39,(1103<<39)+(1<<38))]
        paths = list(map(points,donors))
        x = points(target)
        cols = profile(target,donors)
        assert cols[9][0] and cols[10][0]
        assert all(p[10]!=sibling(x,9) for p in paths)
        assert paths[1][11]==sibling(x,10)
        k = sites(len(paths))
        for b in range(50):
            gain = WIDTH-max((k[j] for j in range(b+11,49)),default=0)
            direct = sum(WIDTH*(p[j]==sibling(x,j-1))
                         for p in paths for j in range(b+1,50))
            supplies = sum(score((p[j]-x[j])%M)
                           for p in paths for j in range(max(10,b+1),49))
            assert gain*sum(m for m,_ in cols[b:])<=direct+supplies
    print('Checked both orientations of overlapping witnesses at all 50 starts')


def main():
    overlap()
    data = json.loads((AUDIT/'mask_counts.json').read_text())
    scale = int(data['tail_denominator'])
    prices = {r['q']:r for r in json.loads((AUDIT/'mean_all30.json').read_text())}
    assert list(prices)==list(caps())
    rows = []
    print('q   prefix P(no direct mask)   integrated factor   best-case floor for this relaxation / cap')
    for row in data['rows']:
        q = row['q']
        b = [F(int(x),scale) for x in row['probability_tail']]+[F()]
        z = envelopes(q)
        assert len(b)==51 and b[0]==1
        cdf = prefix(q)
        assert all(1-cdf[m]<=b[m+1]<=b[m] for m in range(50))
        # Pointwise bounds need not sum to one. For integration, the
        # telescoping tail law is tighter and has mass exactly one.
        atoms = [min(cdf[m],b[m]) for m in range(50)]
        v = sum((b[m]-b[m+1])*z[m] for m in range(50))
        assert v==F(row['factor'])<=sum(x*y for x,y in zip(atoms,z))
        out = dict(q=q,mask_atom_upper=list(map(str,atoms)))
        floor = None
        if q in prices:
            r = prices[q]
            # Lower limit on the size of THIS SCREEN after changing
            # only its word factor. No lower bound on actual coverage.
            floor = (F(r['local_ratio'])+F(r['deep_ratio']))*z[0]/z[49]
            assert floor>1
            out['fixed_reader_floor_ratio'] = str(floor)
        rows.append(out)
        print(q,float(cdf[0]),float(v),float(floor) if floor else '-')
    assert [r['q'] for r in rows]==sorted(set(prices)|set(range(1,33)))
    if '--write' in sys.argv:
        (AUDIT/'mask_audit.json').write_text(json.dumps(rows,indent=2)+'\n')


if __name__=='__main__':
    main()
