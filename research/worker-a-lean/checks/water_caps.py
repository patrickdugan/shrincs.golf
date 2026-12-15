"""Independent complete-room and positive-rank caps for joint_rooms."""
from fractions import Fraction as F
from itertools import product
import json
import sys

from mean_all30 import BASE
from water_age_iid import transfer
from water_two import rooms as two
from water_three import rooms as three
from water_age import weight, C, P_ROOM, S_ROOM
from water_cohorts import cut, R
import water_cohorts as model


def main():
    assert C==F(cut,R**10) and P_ROOM==model.P_ROOM and S_ROOM==model.S_ROOM
    assert all(weight(q)==model.weight(q) for q in range(1,33))
    plans = [tuple(i for i in range(5,50,5) if i%10==0 or bits[i//10])
             for bits in product(range(2),repeat=5)]
    rows = []
    for q,run in [(2,two),(3,three)]:
        p,s = run()
        print(q,'full path and pair',float(p),float(s),flush=True)
        rows.append(dict(q=q,path=str(p),pair=str(s)))
    for q in range(4,33):
        # Raw rank is zero unless its digit constraints can be met.
        # Use both the mean rank and its support probability. Neither
        # one requires fresh donors for a second target.
        m,v = (min(transfer(q,charged,h) for h in plans) for charged in (True,False))
        assert 0<=m<=v<=1
        print(q,'mean and support',float(m),float(v),flush=True)
        rows.append(dict(q=q,mean=str(m),support=str(v)))
    if '--write' in sys.argv:
        (BASE/'audit/water_caps.json').write_text(json.dumps(rows,indent=2)+'\n')


if __name__=='__main__':
    main()
