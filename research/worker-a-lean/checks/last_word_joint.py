"""Exact joint last-word kernel for two occupied donors at a common prefix.

Condition on their common 46 bits and integrate the two remaining
four-bit tails and both final donor words. The other nine word ranks
enter only through their product, as in WaterTotals.late.
"""
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import json
import sys

import numpy as np
from water_contact import words, unit, cut, N as R
from word_profiles import profile, signature, ranks, points

AUDIT = Path(__file__).resolve().parents[1]/'audit'


@cache
def pair_edge(x,y):
    assert 1<=x<=R and 1<=y<=R
    k = (R**32//(x*y)**16).bit_length()-1
    a,b = x*y,R**2+1
    while b-a>1:
        m = (a+b)//2
        if (m**16)<<k<=R**32:
            a = m
        else:
            b = m
    assert (a**16)<<k<=R**32<((a+1)**16)<<k
    assert 20*a<=21*x*y
    return a


def law(split):
    # Both donors read up to the split. At the split each child's
    # sibling is occupied. Afterwards only its own donor can read.
    # Within four layers no two continuations can wrap together.
    assert 0<=split<4
    a,b = (words+1).T[:,:,None],(words+1).T[:,None,:]
    head = [np.maximum(a[i],b[i]) for i in range(split)]+[7]
    left = unit[tuple(head+list(a[split+1:]))]
    right = unit[tuple(head+list(b[split+1:]))]
    idx = (R+1)*left.astype(np.int64)+right
    freq = np.bincount(idx.ravel(),minlength=(R+1)**2)
    assert np.array_equal(left,right.T)
    joint = {divmod(int(i),R+1):int(freq[i]) for i in np.flatnonzero(freq)}
    assert sum(joint.values())==R**2
    # Recompute the marginal by five-dimensional CDF inversion.
    cols = profile(0,[0,8>>split])[-5:]
    marginal = ranks(*signature(cols))
    assert {x:F(int(v),R**2) for x,v in enumerate(freq.reshape(R+1,R+1).sum(axis=1))
            if v}==marginal
    return joint


def clipped(joint,prefix):
    assert 0<=prefix<=R**9
    return F(sum(n*min(prefix**2*pair_edge(x,y),cut**2)
                 for (x,y),n in joint.items() if x*y),R**2)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    counts = [0]*4
    for x in range(16):
        for y in range(16):
            if x==y:
                continue
            h = 4-(x^y).bit_length()
            counts[h] += 1
            cols = [(False,(0,1))]*h+[(True,())]+[(False,(0,))]*(4-h)
            assert signature(profile(x,[x,y])[-5:])==signature(cols)
            assert points(x)[45]==points(y)[45] and points(x)[49]!=points(y)[49]
    assert counts==[128,64,32,16]
    rows = []
    for h,n in enumerate(counts):
        j = law(h)
        assert clipped(j,0)==0
        assert all(v==j[y,x] for (x,y),v in j.items())
        rows.append(dict(split=h,tail_count=n,
                         counts=[[x,y,v] for (x,y),v in j.items()]))
        print('split',h,'rank pairs',len(j),'ordered suffix draws',n)
    # The 16 equal tails cannot support two different endpoints.
    # Multiply by two for the two orders of every distinct pair.
    examples = {}
    for p in (R**5,R**6,R**7,R**8,R**9):
        z = sum(F(2*r['tail_count'],256)*clipped(
            {(x,y):v for x,y,v in r['counts']},p) for r in rows)
        assert 0<=z<=2*cut**2
        examples[str(p)] = str(z)
    if '--write' in sys.argv:
        (AUDIT/'last_word_joint.json').write_text(json.dumps(dict(
            denominator=R**2,laws=rows,ordered_examples=examples),separators=(',',':'))+'\n')



# For common prefix product p, min(p² edge,c²) <= p c sqrt(edge).
# Allocate the two orientations proportionally to the exact last ranks.
# Each charged endpoint then costs at most ROUND times its own rank.
ROUND = F(1022,1000)
assert ROUND**32 >= 2


@cache
def joint_means():
    """Average the clean joint fee and the full endpoint fee over distinct tails."""
    from math import isqrt
    saved = json.loads((AUDIT/'last_word_joint.json').read_text())
    assert saved['denominator']==R**2
    assert [row['split'] for row in saved['laws']]==list(range(4))
    clean = direct = 0
    scale = 1<<32
    for h,row in enumerate(saved['laws']):
        freq = law(h)
        assert row['counts']==[[x,y,n] for (x,y),n in freq.items()]
        count = row['tail_count']
        assert count==128>>h
        for (x,y),n in freq.items():
            assert n==freq[y,x] and x*y>0
            # By symmetry, averaging 2x/(x+y) times the rounded
            # square root gives exactly the unweighted average.
            v = pair_edge(x,y)*scale**2
            root = isqrt(v-1)+1
            assert (root-1)**2<v<=root**2
            clean += count*n*root
            direct += count*n*x
    den = 16*256*R**3  # target tail, two donor tails, words and rank
    # Either labelled donor may occupy the charged endpoint.
    return F(2*clean,den*scale)/ROUND,F(2*direct,den)


def joint_fee(q):
    # With n=2,j=0, only the other on label is treated here. A third
    # donor can interfere with the partner at its parent or either
    # alternate parent at each slot, at its terminal, or along a
    # fixed child ray of a virtual sibling at 46, 47 or 48.
    assert 2<=q<=32
    clean,direct = joint_means()
    bad = min(F(1),F((q-2)*(4*3+1+3+2+1),512))
    assert 0<=clean<=direct
    return clean+(direct-clean)*bad


if __name__=='__main__':
    main()
