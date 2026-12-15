"""Cross-check mean_all30's seam, depth-word and mark kernels on small counts."""
from fractions import Fraction as F
from math import comb
import re

import numpy as np
from mean_all30 import (
    BASE, DEN, FAR, LIMIT, PMAX, R, S, WARM, WORDS, cohort, correlated, prefix_row, up, word_tables,
)


def check_schedule():
    text = (BASE / "CodeWMeanChain.lean").read_text()
    for name, mass in [("hMAX", PMAX), ("hW10", WARM), ("hFAR", FAR)]:
        m = re.search(rf"def {name}\s*: ℚ := (\d+) / 10 \^ 9", text)
        assert m and F(int(m[1]), 10**9) == F(2*mass, DEN)
    assert PMAX*1024 == DEN
    # Non-interacting seam states at the next three boundaries.
    end = dict(re.findall(r"\| \.ofR \.(\w+)\s*=> \.(\w+)", text.split(
        "def endState :", 1)[1].split("def isOn :", 1)[0]))
    for state in ["W2", "W1_a", "W1_b"]:
        assert end[end[state]] == "FAR" and end["FAR"] == "FAR"


def check_prefix():
    # Expand the random first bit as a binomial choice before the first
    # prefix word. Compare every survivor count with the absorbed version.
    for q in range(1, 10):
        x, den = prefix_row(q, True)
        for i, v in enumerate(x):
            expected = sum(F(comb(q, n), 2**q)*F(prefix_row(n, False)[0][i],
                                                  prefix_row(n, False)[1])
                           for n in range(i, q+1))
            assert expected == F(v, den)


def check_activations(last):
    # The old chain samples all steps, including the blanks preceding
    # the first interaction. The new kernel drops exactly those factors.
    steps = 4 if last else 5
    raw = correlated(1, last, word_tables()[0])
    table = cohort(last)[0]
    # A null reset is a blank in the old chain but an interaction in
    # the new one. Restore histories consisting only of these and blanks.
    reset = F(1021, 1024)**steps - F(1020, 1024)**steps
    for (a, b), row in raw.items():
        if max(a,b) > LIMIT:
            continue
        upper = table[a,b][0]
        assert len(row) == len(upper)
        for i, v in enumerate(upper):
            exact = sum(comb(b, t)*reset**(b-t)*
                        F(raw[a,t][i], R*(1024**steps*R**5)**(a+t))
                        for t in range(b+1) if i <= a+t)
            cost = F(4*steps, 1024)**b
            assert F(v-1, S)*cost*F(1020, 1024)**((steps-1)*b) <= exact
            assert exact <= F(v, S)*cost
            if not b:
                assert v == up(exact.numerator*S, exact.denominator)


def check_mark(last):
    # With no other emitters a single mark must cover coordinate zero.
    # Count all target/donor word pairs directly and enumerate paths
    # of the additional on donor over the remaining steps.
    words = np.array(WORDS, dtype=np.int8)
    ok = np.ones((R,R), dtype=bool)
    ways = [R*R]
    for i in range(5):
        ok &= words[:, None, i] >= words[None, :, i]
        ways.append(int(ok.sum()))
    assert ways[5] == R
    paths = [(1, 0, 1)]
    steps = 3 if last else 4
    for _ in range(steps):
        # A blank or join cannot cover the current coordinate.
        new = []
        for on, readers, w in paths:
            if on:
                new += [(1, readers+1, 512*w), (0, readers, 512*w)]
            else:
                new += [(0, readers+1, w), (0, readers, w)]
        paths = new
    out = [0,0]
    for on, readers, w in paths:
        if not last or on:
            out[on] += ways[readers+int(last)]*w
    assert cohort(last)[0][0,0][1] == [up(S*v, R*R*1024**steps) for v in out]


def check_two_marks(last):
    from mean_all30 import two_suffixes
    steps = 4 if last else 5
    slots = 3 if last else 5
    out = [0]*3
    for u in range(slots):
        for v in range(u+1,slots):
            laws = []
            for m in (u,v):
                # Explicit integer path counts. The promoted donor
                # starts on immediately following the marked slot.
                off,on = 0,S
                for _ in range(steps-1-m):
                    off,on = off*1023//1024+on//2,off//1024+on//2
                assert on+off == S
                laws.append((off,on))
            for i,x in enumerate(laws[0]):
                for j,y in enumerate(laws[1]):
                    assert x*y % S == 0
                    out[i+j] += x*y//S
    assert tuple(out) == two_suffixes(last)


def check_sleep():
    # Compare the full five-digit formula with the no-reactivation
    # enumeration for every count covered by both kernels.
    table = cohort(False,True)[0]
    for a in range(LIMIT+1):
        xs,den = prefix_row(a,False)
        assert [up(x*S,den) for x in xs] == table[a,0][0]
    chain = (BASE / "CodeWMeanChain.lean").read_text()
    bridge = (BASE / "CodeWMeanBridge.lean").read_text()
    end = chain.split("def endState :",1)[1].split("def isOn :",1)[0]
    hit = bridge.split("def hitHaz ",1)[1].split("theorem hitHaz_nonneg",1)[0]
    assert re.search(r"\.ofR \.ON_0\s*=> 0",hit)
    for k in ("a","b"):
        assert re.search(rf"\.C2_0{k}\s*=> \.S1_{k}",end)
        assert re.search(rf"\.ofR \.S1_{k}\s*=> \.W1_{k}",end)
        assert re.search(rf"\.C2_0{k}\s*=> 0",hit)
        assert re.search(rf"\.ofR \.S1_{k}\s*=> 0",hit)
        assert re.search(rf"def w1{k}Hi [^\n]*\n  \| ⟨0, _⟩ => 0",chain)


if __name__ == "__main__":
    check_schedule()
    check_prefix()
    check_sleep()
    for final in (False, True):
        check_activations(final)
        check_mark(final)
        check_two_marks(final)
    print("Prefix mixture, sleep states, activation intervals and both mark tests passed.")
