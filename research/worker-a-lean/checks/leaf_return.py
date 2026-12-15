"""Regression for an immediate witness that later masks slot 29."""
from fractions import Fraction as F

from leaf_bridge import BASE, bridges
from water_fixed import after
from word_profiles import M, geometry, mean, points, profile, sibling


def check():
    # The near alternate parent at layer 10 supplies child 2. A
    # twenty-bit continuation takes that same label to 1 at layer 30.
    suffix = (1-(1102<<20)) % M
    near = ((1102<<20)+suffix)<<19
    far = 1103<<39
    donors = [0,1<<49,near,far]
    paths = list(map(points,donors))
    occ,known = geometry(paths)
    assert 1 in known[10]-occ[10]
    assert (paths[2][10],paths[3][10])==(1102,1103)
    supplied = {x[11] for x in paths[2:]} | {sibling(x,10) for x in paths[2:]}
    assert {2,3}<=supplied
    assert paths[2][30]==1 and all(x[30]!=1 for j,x in enumerate(paths) if j!=2)
    assert after(10,1102,30,1)==F(1+((1<<20)-1-suffix)//M,1<<20)
    # The last bit of this return is a direct mask action. Sum over
    # both possible parents to check the endpoint probability.
    assert after(10,1102,30,1)==(after(10,1102,29,0)+after(10,1102,29,1102))/2
    actual = profile(0,donors)
    direct = profile(0,donors,True)
    assert [i for i,(m,_) in enumerate(actual) if m]==[9,10,29]
    assert [i for i,(m,_) in enumerate(direct) if m]==[10,29]
    assert all(r==(0,) for _,r in actual)
    # Grant all three local slots and retain every actual reader.
    local = [(9<=i<=11,r) for i,(_,r) in enumerate(actual)]
    # The direct transfer retains the full suffix of each donor.
    retained = [(m or i==9,r) for i,(m,r) in enumerate(direct)]
    assert tuple(retained)==actual
    assert after(10,1103,29,1102)*F(1,2048)<=BASE*bridges()[0]
    ratio = mean(local)/mean(actual)
    assert F(1035,10000)<ratio<F(1036,10000)
    print("Donors",donors)
    print("Return probability",after(10,1102,30,1))
    print("Three local masks / full conditional mean",ratio)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    check()
