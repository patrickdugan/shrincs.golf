"""A deterministic height cutoff for q <= 10, before taking any averages.

Use the actual tree that expands a child precisely when its alternate
parent is absent. If its height is at least q, descend along a longest
branch to a vertex whose subtree has height exactly q. All children
in that subtree terminate by level q and its frontier is nonempty at
each earlier level. The argument below starts at that vertex, which
need not itself be a target sibling.
"""
from functools import cache
from leaf_witness import M, shapes


@cache
def disjoint(depth):
    # Normalize by subtracting the all-zero continuation of the chosen
    # vertex. Earlier prefix levels have no alternate parent and hence
    # have fewer hits. At level j the alternate parents are x - 1/2.
    half = pow(2,-1,M)
    sites = [{(x-half)%M for x in range((1<<j)+1)} for j in range(depth)]
    for k,now in enumerate(sites):
        assert len(now)==(1<<k)+1
        for j in range(k):
            width = 1<<(k-j)
            if any((x*width+u)%M in now for x in sites[j] for u in range(width)):
                return False
    return True


@cache
def height(q):
    if q>10:
        return None
    assert 1<=q<=10 and disjoint(q)
    # Hits are distinct within each level, and disjoint() forbids
    # reuse across the q levels. With m labels left and n required
    # vertices, n>m can never close. At each nonempty level:
    #   hits >= 1 + n - next_n.
    # The sum over q levels is therefore >= q+1. Independently check
    # the finite relaxation allowing arbitrary fragmentation each time.
    states = {(1,q)}
    for k in range(q):
        frontier = set()
        for n,m in states:
            assert n<=m and m-n<=q-1-k
            for runs in range(1,n+1):
                for hits,left,_ in shapes(n,runs,m):
                    assert hits>=1+n-left
                    if k+1==q:
                        assert left>0
                    if 0<left<=m-hits:
                        frontier.add((left,m-hits))
        states = frontier
    assert not states
    return q-1


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    for q in range(1,11):
        print('load',q,'maximum virtual height <=',height(q))
    assert not disjoint(11) and height(11) is None
    print('Level 10 permits label reuse. No cutoff asserted above load 10.')
