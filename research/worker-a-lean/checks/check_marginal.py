"""Check MeanMarginal.singleIE on every three-donor mask and cut.
Requires the pinned verify_e3_ieterm.py and NumPy. All counts are integers.
"""
import contextlib
import io
from functools import cache
from itertools import permutations, product
import json
from pathlib import Path
import numpy as np

with contextlib.redirect_stdout(io.StringIO()):
    import verify_e3_ieterm as ref

CUT = 8
DEN = ref.NW ** 4
assert ref.NW == 1190 and len(ref.lt_tab) == 462 and len(ref.orbits) == 190
renamings = [tuple(sum(((x >> j) & 1) << i for i,j in enumerate(perm))
                   for x in range(8)) for perm in permutations(range(3))]

def counts(xs):
    return tuple(xs.count(j) for j in range(1,8))

@cache
def orbit(xs):
    return ref.canon_e3(counts(xs))

@cache
def marked(x, xs):
    return min((r[x], counts(tuple(r[y] for y in xs))) for r in renamings)

@cache
def coverage(xs):
    return 0 if 0 in xs else ref.e3_exact[orbit(xs)]

@cache
def signed(x, xs):
    # The distinguished column is present in every subset. Its inclusion
    # reverses the sign. A column with no donors imposes no miss constraints.
    return sum((-1)**s.bit_count() * ref.ie_term[orbit((x,) + tuple(
        y for i,y in enumerate(xs) if s >> i & 1))] for s in range(1 << len(xs)))

def enumerate_masks():
    lut = {}
    raw = cases = 0
    for codes in product(range(9), repeat=5):
        before = coverage(tuple(sorted(y for y in codes if y != CUT)))
        for u,x in enumerate(codes):
            cases += 1
            raw += 8**codes.count(CUT)
            xs = tuple(sorted(y for i,y in enumerate(codes) if i != u and y != CUT))
            diff = coverage(xs) - before
            assert 0 <= diff <= DEN
            if x == CUT:
                assert diff == 0
                continue
            assert diff == signed(x, xs)
            if 0 in xs:
                assert diff == 0
                continue
            key = marked(x, xs)
            assert lut.setdefault(key, diff) == diff
    assert cases == 5*9**5 and raw == 5*32**4
    print(f"{cases} collapsed cases represent {raw} raw cut, donor and coordinate choices")
    return lut

def positive_check(lut):
    # Count successful coordinates directly, without IE, the lt table or E3.
    # For each target word count the available hit masks of a single donor.
    words = np.array([a for a in product(range(7), repeat=5) if sum(a) == 12],
                     dtype=np.int16)
    n = len(words)
    assert n == 1190
    masks = np.zeros((n,n), dtype=np.uint8)
    for i in range(5):
        masks |= (words[:,None,i] <= words[None,:,i]).astype(np.uint8) << i
    hist = np.array([np.bincount(row, minlength=32) for row in masks], dtype=np.int64).T
    @cache
    def restricted(avail):
        d = {}
        for m, row in enumerate(hist):
            # All active donors must miss the distinguished bit, column 0.
            if m & avail & 1:
                continue
            new = m & avail
            d[new] = d.get(new, 0) + row
        return d
    for (x, cnt), exact in lut.items():
        pats = [x] + [j for j,c in enumerate(cnt,1) for _ in range(c)]
        avail = [sum(1<<u for u,y in enumerate(pats) if (y >> d) & 1) for d in range(3)]
        dp = {0: np.ones(n, dtype=np.int64)}
        for a in avail:
            nxt = {}
            for prev, v in dp.items():
                for mask, z in restricted(a).items():
                    nxt[prev | mask] = nxt.get(prev | mask, 0) + v*z
            dp = nxt
        measured = int(np.sum(dp.get((1 << len(pats))-2, 0)))
        assert measured == exact, (x, cnt, measured, exact)
    print(f"Direct hit-mask convolution matched {len(lut)} marked orbits, denominator {DEN}")

if __name__ == "__main__":
    table = enumerate_masks()
    positive_check(table)
    obj = {"denominator": DEN, "rows": [[x,*c,v] for (x,c),v in sorted(table.items())]}
    Path("gain_e3.json").write_text(json.dumps(obj, separators=(",",":")) + "\n")
