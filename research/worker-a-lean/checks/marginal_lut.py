"""Exact integer upper bounds for the five-coordinate marginal.

Pass five bitsets of donor indices and the old five-bit cut mask.
Output is (numerator, selected donor indices) with denominator 1190**4.
The oracle does not estimate path frequencies or independence.
"""
from itertools import combinations, permutations
from functools import cache
from pathlib import Path
import json
import random

DEN = 1190**4
PERMS = [tuple(sum(((v >> j) & 1) << i for i,j in enumerate(p)) for v in range(8))
         for p in permutations(range(3))]

@cache
def key(mark, others):
    return min((p[mark],*(sum(p[v] == j for v in others) for j in range(1,8)))
               for p in PERMS)

def indices(bits):
    while bits:
        b = bits & -bits
        yield b.bit_length()-1
        bits ^= b

def candidates(q, masks, cut, u):
    # Guess the set of other coordinates retaining all donors. Add their
    # mandatory donors. Prefer donors on u for the remaining slots.
    # At most 16 tries, even at q = 80.
    required = {0}
    for j,mask in enumerate(masks):
        if j != u and not (cut >> j) & 1:
            required |= {r | mask for r in required if (r | mask).bit_count() <= 3}
    all_donors = (1 << q)-1
    choices = set()
    for r in required:
        for group in (masks[u], all_donors):
            for d in indices(group & ~r):
                if r.bit_count() == 3:
                    break
                r |= 1 << d
        choices.add(r)
    return choices

class Marginals:
    def __init__(self, path="gain_e3.json"):
        data = json.loads(Path(path).read_text())
        assert data["denominator"] == DEN and len(data["rows"]) == 562
        self.rows = {tuple(row[:-1]): row[-1] for row in data["rows"]}

    def evaluate(self, masks, cut, u, selected):
        # A cut on u makes the true marginal zero. Every other uncut
        # coordinate without any donor also forces it to zero.
        if (cut>>u)&1:
            return 0
        ids = tuple(indices(selected))
        assert len(ids) == 3
        def pat(y):
            return sum(((y>>d)&1) << i for i,d in enumerate(ids))
        xs = tuple(sorted(pat(y) for j,y in enumerate(masks)
                          if j != u and not ((cut>>j)&1) and not (y & ~selected)))
        if 0 in xs:
            return 0
        return self.rows[key(pat(masks[u]), xs)]

    def bound(self, q, masks, cut, u):
        assert 3 <= q <= 80 and 0 <= u < 5 and 0 <= cut < 32
        assert len(masks) == 5 and all(0 <= y < (1 << q) for y in masks)
        num, sel = min((self.evaluate(masks, cut, u, s),s)
                       for s in candidates(q, masks, cut, u))
        return num, tuple(indices(sel))

if __name__ == "__main__":
    lut = Marginals()
    rng = random.Random(2203)
    tested = 0
    for q in [3,4,5,8,11,15,16,20,24,32,48,64,80]:
        tries = 80 if q <= 11 else 12
        for t in range(tries):
            masks = [sum(1<<d for d in rng.sample(range(q),rng.randint(1, min(4,q))))
                     for j in range(5)]
            u = rng.randrange(5)
            cut = rng.randrange(32) & ~(1 << u)
            best, ids = lut.bound(q,masks,cut,u)
            assert len(ids) == 3 and 0 <= best <= DEN
            if q<=20 or t == 0:
                brute = min(lut.evaluate(masks,cut,u,sum(1<<d for d in ds))
                            for ds in combinations(range(q),3))
                assert brute == best
                tested += 1
    print(f"At most 16 choices matched exhaustive triple minima on {tested} seeded examples through q=80")
