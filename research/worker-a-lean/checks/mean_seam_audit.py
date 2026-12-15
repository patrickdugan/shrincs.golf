"""Compare the unconditional early-exit mixture to its exact two-word law."""
from fractions import Fraction as F
import json
import sys

from mean_all30 import BASE, caps, exits, prefix_row


def conditional(q):
    # Select a fixed label by exchangeability. In each n-survivor
    # term, exits returns the numerator times the number of labels of
    # the specified class. The common denominator and q cancel.
    first, _ = exits(q)
    marked = [F() for i in range(4)]
    for n,v in enumerate(first):
        second, den = prefix_row(n,False)
        w = F(sum(second),den)
        for i in range(4):
            marked[i] += w*v[i+1]
    assert min(marked)>0
    return tuple(x/sum(marked) for x in marked)


def main():
    source = (BASE.parent/"worker-a-python/test_exact_seam_true_ages.py").read_text()
    assert "T_c_avg = (8/15)*T_d[9] + (4/15)*T_d[8] + (2/15)*T_d[7] + (1/15)*T_d[6]" in source
    assert "build_b0_group(T_c_avg, Pm_c_avg" in source
    prior = tuple(F(i,15) for i in (8,4,2,1))
    print("Fixed donor conditional on exit at 0..3 and two covered prefix words")
    print(" q     exit 0       exit 1       exit 2       exit 3        TV")
    rows = []
    for q in caps():
        p = conditional(q)
        tv = sum(abs(a-b) for a,b in zip(p,prior))/2
        assert sum(p)==1 and 0<tv<1
        print(f"{q:2}",*(f"{float(x):12.9f}" for x in (*p,tv)))
        rows.append(dict(q=q,conditional=list(map(str,p)),total_variation=str(tv)))
    if "--write" in sys.argv:
        data = dict(unconditional=list(map(str,prior)),rows=rows)
        (BASE/"audit/mean_seam_audit.json").write_text(json.dumps(data,indent=2)+"\n")


if __name__=="__main__":
    main()
