"""Four-donor stress test for MeanPivotal.relaxed_le.
Use direct word comparisons and signed inclusion-exclusion with int64 exact
products. For q=4, 1190**5 < 2**52. All intermediate sums fit in int64.
"""
from functools import cache
from itertools import combinations_with_replacement, permutations
import json
from pathlib import Path
import numpy as np
from check_marginal import marked, ref

triples = {(r[0],tuple(r[1:-1])):r[-1] for r in json.loads(Path("gain_e3.json").read_text())["rows"]}
assert len(triples) == 562
words = np.array(ref.W, dtype=np.int16)
n = len(words)
assert n == 1190 and 16*n**5 < 2**63
less = np.zeros((n,n), dtype=np.uint8)
for i in range(5):
    less |= (words[None,:,i] < words[:,None,i]).astype(np.uint8) << i
L = [np.sum((less & s) == s, axis=1, dtype=np.int64) for s in range(32)]
perms = [tuple(sum(((x>>j)&1)<<i for i,j in enumerate(p)) for x in range(16))
         for p in permutations(range(4))]

@cache
def exact4(cols):
    masks = [sum(1<<i for i,y in enumerate(cols) if (y>>d)&1) for d in range(4)]
    num = 0
    for s in range(1, 1 << len(cols), 2):
        a,b,c,d = [L[s & m] for m in masks]
        num += (-1)**(s.bit_count()+1)*int(np.sum(a*b*c*d))
    assert 0 <= num <= n**5
    return num

def drop(y, d):
    return (y & ((1<<d)-1)) | ((y>>(d+1)) << d)

def projected(x, xs, d):
    keep = tuple(sorted(drop(y,d) for y in xs if not (y>>d)&1))
    return n*triples[marked(drop(x,d), keep)]

if __name__ == "__main__":
    checks = tight = count = 0
    for size in range(5):
        for xs in combinations_with_replacement(range(1,16), size):
            for x in range(16):
                key = min((p[x],*sorted(p[y] for y in xs)) for p in perms)
                actual = exact4(key)
                upper = [projected(x,xs,d) for d in range(4)]
                assert actual <= min(upper)
                tight += actual == min(upper)
                count += 1
                checks += len(upper)
    print(f"{count} profiles, {exact4.cache_info().currsize} orbits, {checks} valid bounds, {tight} tight best projections")
