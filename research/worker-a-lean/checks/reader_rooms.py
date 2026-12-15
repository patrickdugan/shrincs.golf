"""Apply the joint slot and block tails to the mean and both water rooms."""
from fractions import Fraction as F
from math import perm
import json
import sys

from mean_all30 import BASE, M, caps, first_live
from mean_profile_screen import counts
from quota_profiles import build
from reader_tail import both, integral
from mean_rank import build as kernel
from water_word_rays import row, A, C
from water_age import P_ROOM, weight

AUDIT = BASE/'audit'


def mean(q,shapes,old):
    deep_mass,local_mass = counts(q)
    local_mass[47] = counts(q,suffix=True)[48]
    # Compute the quota sum with one joint tail per assignment.
    # Separately, for actual coverage a union over certificates at
    # a fixed slot suffices, since one gain is payable at that slot.
    local = union = ring = F()
    for i in range(first_live(q),48):
        if i<8:
            names = ['quad']+4*['late']
        elif i==8:
            names = ['pair']
        elif i==9:
            names = ['layer10']
        elif i<47:
            names = [f'ordinary{min(48-i,9)}']
        else:
            names = []
        mass = local_mass[i]
        grouped = F()
        for name in names:
            for n,v in shapes[name].items():
                if n<=q:
                    w = v*perm(q,n)
                    local += w*integral(q,mass/2048**n)
                    grouped += w*mass/2048**n
        union += integral(q,grouped)
        # bdBit includes slots 10 through 47, including the last
        # possible two-parent hit, outside the ordinary shape sum.
        if i>=10:
            ring += integral(q,mass*q*(q-1)/2048**2)
    deep = 30*M*sum(v*perm(q,n)*integral(q,deep_mass/2048**n)
                    for n,v in shapes['deep'].items() if n<=q)
    local = min(local,F(old['local_upper']))
    deep = min(deep,F(old['deep_upper']))
    union = min(union,local)
    # No replacement of the Lean renewal expression by the pinned value.
    lean = F(old['direct_upper'])+local+deep
    coverage = F(old['pinned_upper'])+ring+union+deep
    return dict(local=local,deep=deep,ring=ring,union_local=union,
                row_price=lean,coverage=min(lean,coverage,integral(q,deep_mass)))


def main():
    shapes = build()['shape_counts']
    direct = json.loads((AUDIT/'water_phase.json').read_text())
    old = json.loads((AUDIT/'mean_all30.json').read_text())
    assert [x['q'] for x in direct]==list(range(1,33))
    assert [x['q'] for x in old]==list(caps())
    means = {}
    for x in old:
        q = x['q']
        v = mean(q,shapes,x)
        assert 0<=v['row_price']<=F(x['total_upper'])
        assert 0<=v['coverage']<=v['row_price']
        means[q] = v
        print('Mean',q,*(float(v[k]/F(x['cap'])) for k in ('row_price','coverage')),flush=True)
    water = []
    laws = kernel(5,32)
    for x in direct:
        q = x['q']
        p,s,h = row(q,x,laws,single=integral,shared=both)
        assert len(h)==46 and s>=sum(h)>=0 and p>=F(x['path_ratio'])
        virtual = (p-F(x['path_ratio']))*P_ROOM/(weight(q)*(A-C))
        if q in means:
            means[q]['coverage'] = min(means[q]['coverage'],
                F(next(z for z in old if z['q']==q)['pinned_upper'])+virtual)
        water.append(dict(q=q,path_ratio=str(p),pair_ratio=str(s),
                          virtual_mean=str(virtual),early_split_ratios=list(map(str,h))))
        print('Water',q,float(p),float(s),flush=True)
    if '--write' in sys.argv:
        report = dict(means=[dict(q=q,**{k:str(x) for k,x in v.items()})
                             for q,v in means.items()],water=water)
        (AUDIT/'reader_rooms.json').write_text(json.dumps(report,indent=2)+'\n')


if __name__=='__main__':
    main()
