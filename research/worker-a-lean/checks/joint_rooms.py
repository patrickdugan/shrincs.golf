"""Combine the mean and two-ray water estimates on the same coverage ranks."""
from fractions import Fraction as F
from pathlib import Path
import csv
import json
import sys

from mean_all30 import caps
from activation_transfer import LOADS, totals
from water_cohorts import weight, cut, R, P_ROOM, S_ROOM, N
from water_marked import partner_counts
from water_bin_dp import check_gate, witness_bounds, M
import cohort_transfer
import window_transfer
from late_contacts import ratio as late_ratio
from interval_support import split_caps, interval, tails
from last_word_joint import ROUND, joint_fee

AUDIT = Path(__file__).resolve().parents[1]/"audit"


def write_ratios(report):
    def row(group,q,value):
        f = F(value)
        return group,q,str(f.numerator),str(f.denominator),format(float(f),'.10g'),f<1
    with (AUDIT/'joint_ratios.csv').open('w',newline='') as stream:
        out = csv.writer(stream,lineterminator='\n')
        out.writerow(('estimate','load','numerator','denominator','decimal','below_one'))
        for key in ('mean_ratios','coverage_ratios','witness_ratios','pinned_mean_ratios'):
            out.writerows(row(key,q,v) for q,v in report[key].items())
        for key in ('path_ratio','pair_ratio'):
            out.writerows(row(key,x['q'],x[key]) for x in report['loads'])
            out.writerow(row(key,'sum',report[key]))


def branch_caps(q):
    """Bound the two positive suffix counts on a single donor history.

    In a fixed prefix bucket let L,R be the numbers of positive paths in
    the two branches, X,Y their sums of fully clipped ten-word ranks.
    Both orientations together contribute 2XY. Since X<=cL and Y<=cR,
    2XY <= c sqrt(LR) (X+Y). The two sides use the SAME donor words.
    Bound sqrt(LR) by the individual caps and by half the parent cap.
    The prefix buckets partition X+Y at each split. Average only now.
    """
    whole,twice = split_caps(q)
    sides = [F(x,2) for x in twice]
    assert len(sides)==46 and all(x>=0 for x in sides)
    # Condition on occupied checkpoint prefixes in the two branches.
    # If there are l and r positive prefixes at j, their descendants
    # contribute at most l*T(j), r*T(j) paths. 2XY/(X+Y) increases
    # in each argument. At fixed l+r its maximum is at the even split.
    # A common prefix through h-1 reaches one translated interval at j.
    t = tails(q)
    for h in range(46):
        for j in range(h,50):
            k = min(1<<(j-h+1),interval(q,j,j-h+1))
            if j<10:
                # An empty binary prefix needs every seam descendant.
                # Occupied prefixes each consume at least one such site.
                seam = interval(q,10,11-h)
                a = min(q,seam)
                k = min(k,a+(seam-a)//(1<<(10-j)))
            assert k>0
            left = k//2
            sides[h] = min(sides[h],F(2*left*(k-left)*t[j],k))
    return whole,sides


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    prices = json.loads((AUDIT/"mean_all30.json").read_text())
    marked = json.loads((AUDIT/"water_word_rays.json").read_text())
    direct = json.loads((AUDIT/"water_phase.json").read_text())
    assert [x["q"] for x in direct]==list(range(1,33))
    extra = {x['q']:x for x in json.loads((AUDIT/'water_caps.json').read_text())}
    assert list(extra)==list(range(2,33))
    limits = caps()
    assert [x["q"] for x in prices] == list(limits)
    assert [x["q"] for x in marked] == list(range(1,33))
    table = json.loads((AUDIT/'coverage_transfer.json').read_text())
    assert [r['q'] for r in table]==sorted(set(limits)|set(range(2,33)))
    by_load = {r['q']:r for r in table}
    witness = {q:F(r['coverage']) for q,r in by_load.items()}
    for q,r in by_load.items():
        if q>32:  # Smaller loads are replayed inside witness_bounds.
            check_gate(r)
        assert 0<=F(r['marked'])<=witness[q]<=F(r['transfer'])
        assert witness[q]<=F(r['direct'])+F(r['marked'])
    # Intersect the new activation-stratified upper bounds only after
    # adding all their buckets. The same two totals feed both Water rooms.
    activation = json.loads((AUDIT/'activation_transfer.json').read_text())
    assert [r['q'] for r in activation]==list(LOADS)
    marked_upper = {q:F(r['marked']) for q,r in by_load.items()}
    for row in activation:
        q = row['q']
        m,v = totals(q,row['parts'],by_load[q])
        assert (m,v)==(F(row['coverage']),F(row['marked']))
        if q==4:
            exact = F(row['exact_ratio'])
            assert exact<=m/limits[q]<=exact*F(100001,100000)<1
        witness[q],marked_upper[q] = m,v
    window = json.loads((AUDIT/'window_transfer.json').read_text())
    q = window['q']
    m,v = window_transfer.totals(window['parts'],next(x for x in activation if x['q']==q))
    assert (m,v,m/limits[q])==tuple(F(window[k]) for k in ('coverage','marked','ratio'))
    witness[q],marked_upper[q] = m,v
    cohorts = json.loads((AUDIT/'cohort_transfer.json').read_text())
    assert [x['q'] for x in cohorts]==cohort_transfer.LOADS
    for row in cohorts:
        q = row['q']
        m,v = cohort_transfer.totals(list(map(F,row['parts'])),by_load[q])
        assert (m,v)==(F(row['coverage']),F(row['marked']))
        witness[q] = min(witness[q],m)
        marked_upper[q] = min(marked_upper[q],v,witness[q])
    assert [x['q'] for x in window['grouped']]==list(window_transfer.LOADS)
    cohort_base = {r['q']:r for r in cohorts}
    for row in window['grouped']:
        q = row['q']
        m,v = window_transfer.grouped_totals(list(map(F,row['parts'])),cohort_base[q])
        assert (m,v)==(F(row['coverage']),F(row['marked']))
        witness[q] = min(witness[q],m)
        marked_upper[q] = min(marked_upper[q],v,witness[q])
    terminal = json.loads((AUDIT/'late_contacts.json').read_text())
    assert [x['q'] for x in terminal]==list(range(2,33))
    for x in terminal:
        q = x['q']
        a0 = min(q-1,15)*F(by_load[q]['direct'])
        assert late_ratio(q,a0)==F(x['previous_ratio'])
        assert late_ratio(q,min(a0,F(x['terminal_mean'])))==F(x['direct_ratio'])
        assert F(x['joint_fee'])==joint_fee(q)
        assert late_ratio(q,min(a0,F(x['terminal_mean']),F(x['joint_mean'])),ROUND)==F(x['joint_ratio'])
        assert 0<F(x['joint_ratio'])<=F(x['direct_ratio'])
    mean = {}
    pinned = {}
    coverage = {}
    joint = json.loads((AUDIT/'reader_rooms.json').read_text())
    assert [r['q'] for r in joint['means']]==list(limits)
    assert [r['q'] for r in joint['water']]==list(range(1,33))
    # Both Lean expressions retain the two renewal charges verbatim.
    # Guard against accidentally treating a direct experiment as their
    # majorant. The source check alone proves no inequality between them.
    base = AUDIT.parent
    common = 'seamDirectExact q + ringCombBothDirectExact q + '
    assert 'def rowPrice (q : ℕ) : ℚ :=\n  '+common+'∑ i ∈ live q, splitPrice p q i' in (
        base/'MeanSeparated.lean').read_text()
    assert 'def quotaBound (q : ℕ) : ℚ :=\n  '+common+'avgPaths1 (fun y => quotaSum p y q)' in (
        base/'MeanQuota.lean').read_text()
    pinned_source = {x['q']:F(x['direct_mean_upper']) for x in
                     json.loads((AUDIT/'mean_pinned.json').read_text())}
    assert list(pinned_source)==list(limits)
    print(" q     pinned/cap    renewal/cap      local/cap       deep/cap      rowPrice/cap   coverage/cap")
    for x,y in zip(prices,joint['means'],strict=True):
        q = x["q"]
        m = sum(F(x[k+"_upper"]) for k in ("direct","local","deep"))
        assert m == F(x["total_upper"]) == limits[q]*F(x["total_ratio"])
        mean[q] = F(y['row_price'])
        coverage[q] = min(F(y['coverage']),witness[q])
        assert 0<=coverage[q]<=mean[q]<=m
        assert F(x['direct_upper'])+F(y['local'])+F(y['deep'])==mean[q]
        assert 0<=F(y['union_local'])<=F(y['local'])<=F(x['local_upper'])
        assert 0<=F(y['deep'])<=F(x['deep_upper']) and F(y['ring'])>=0
        pinned[q] = F(x["pinned_upper"])/limits[q]
        assert F(by_load[q]['direct'])<=F(x['pinned_upper'])
        assert pinned[q]==F(x["pinned_ratio"])==pinned_source[q]/limits[q]
        parts = (x['pinned_upper'],x['direct_upper'],y['local'],y['deep'],mean[q],coverage[q])
        print(f"{q:2}",*(f"{float(F(v)/limits[q]):14.8g}" for v in parts))
    # Ten path bins inflate the true rank product by at most 2^(10/32).
    # Late pair rounding costs at most 2^(1/16) on the last two words.
    A = F(5,4)
    B = ROUND
    c = F(cut,R**10)
    assert A**32 >= 2**10 and B**32 >= 2 and c<1
    assert len({i%M for i in range(16)})==16
    rows = []
    path = pair = F()
    print(" q   mean load      path/room       pair/room")
    dp = dd = rp = rs = F()
    for x,z,y in zip(marked,direct,joint['water'],strict=True):
        assert len(y['early_split_ratios'])==46
        assert all(F(v)>=0 for v in y['early_split_ratios'])
        assert sum(map(F,y['early_split_ratios']))<=F(y['pair_ratio'])
        assert F(y['path_ratio'])==F(z['path_ratio'])+weight(z['q'])*(A-c)*F(y['virtual_mean'])/P_ROOM
        a,b = F(z["path_ratio"]),F(z["diagonal_ratio"])
        assert 0<=a<=F(x["path_ratio"]) and 0<=b<=F(x["pair_ratio"])
        assert len(x['early_split_ratios'])==46
        assert sum(map(F,x['early_split_ratios']))<=F(x["pair_ratio"])
        rp += F(x['path_ratio'])
        rs += F(x['pair_ratio'])
        dp += a
        dd += b
        q = x["q"]
        wp,wd = witness_bounds(by_load.get(q),z,witness.get(q),marked_upper.get(q))
        # Couple independent histories by adding donors. Only the actual
        # single-target coverage is compared across different loads.
        m,k = min((m,k) for k,m in coverage.items() if k>=q)
        m *= weight(q)
        partners = sum(partner_counts(q))
        # The 16 tails of a fixed 46-bit prefix have distinct terminal
        # residues. A positive last word needs an occupied terminal,
        # so at most q-1 other tails can pair with a positive path.
        late = min(q-1,15)

        # Heavy uses max(A*r-c,0) <= (A-c)*r. A clipped diagonal costs
        # <= A*c*r. For early partners use x*y <= x*c and count positive
        # partners at each split. For late partners use capped AM-GM.
        p = min(wp,F(x["path_ratio"]),F(y["path_ratio"]),m*(A-c)/P_ROOM)
        s = min(F(x["pair_ratio"]),F(y["pair_ratio"]),m*c*(A+partners+late*B)/(S_ROOM*N))
        both_sides = []
        components = {}
        if q in (2,3):
            p = min(p,F(extra[q]['path']))
            s = min(s,F(extra[q]['pair']))
        elif q>=4:
            m = min(m,weight(q)*min(F(extra[q]['mean']),witness[q]))
            whole,branches = branch_caps(q)
            u = min(m,weight(q)*c*min(F(extra[q]["support"]),F(whole,N)))
            p = min(p,m*(A-c)/P_ROOM)
            cost = c*u/(S_ROOM*N)
            both_sides = [min(F(a0),F(a1),cost*cap) for a0,a1,cap in
                          zip(x['early_split_ratios'],y['early_split_ratios'],branches,strict=True)]
            # Also bound the disjoint union of partner classes at once.
            early = min(sum(both_sides),cost*(whole-1))
            diagonal = min(cost*A,wd)
            # Orient the symmetric late-pair AM-GM bound by its
            # charged endpoint. The other endpoint only needs a
            # terminal reader. Virtual histories retain the full
            # marked bound, including all subsequent activations.
            direct_late = F(terminal[q-2]['joint_ratio'])
            virtual_late = late_ratio(q,late*marked_upper[q],B)
            tails = min(cost*late*B,direct_late+virtual_late)
            components = dict(early=str(early),diagonal=str(diagonal),
                              late=str(tails),direct_late=str(direct_late),
                              dominant_split=both_sides.index(max(both_sides)),
                              marked_late=str(virtual_late),whole=str(whole))
            s = min(s,early+diagonal+tails)
        assert 0 <= p and 0 <= s
        rows.append(dict(q=q,mean_load=k,components=components,early_bounds=list(map(str,both_sides)),path_ratio=str(p),pair_ratio=str(s),
                         witness_path_ratio=str(wp),witness_diagonal_ratio=str(wd),
                         direct_path_ratio=str(a),direct_diagonal_ratio=str(b),
                         reader_path_ratio=y["path_ratio"],reader_pair_ratio=y["pair_ratio"],
                         ray_path_ratio=x["path_ratio"],ray_pair_ratio=x["pair_ratio"]))
        print(f"{q:2} {k:8} {float(p):16.9g} {float(s):16.9g}")
        path += p
        pair += s
    splits = [sum(F(r['early_bounds'][h]) for r in rows if r['early_bounds'])
              for h in range(46)]
    dominant = splits.index(max(splits))
    print("Largest early split before union cap",dominant,float(splits[dominant]))
    late16 = rows[15]['components']
    print("Load 16 late, direct and marked",*(float(F(late16[k])) for k in
                                             ('late','direct_late','marked_late')))
    water_ok = path < 1 and pair < 1
    mean_ok = sum(mean[q]<limits[q] for q in mean)
    print("Direct path and diagonal",float(dp),float(dd),"below 4/5",max(dp,dd)<F(4,5))
    print("Underlying direct means below cap",sum(v<1 for v in pinned.values()),"of",len(pinned))
    print("Witness transfer means below cap",sum(witness[q]<limits[q] for q in limits),"of",len(limits))
    print("Coverage means below cap",sum(coverage[q]<limits[q] for q in limits),"of",len(limits))
    print("Pinned upper covers renewal upper",sum(F(x['pinned_upper'])>=F(x['direct_upper'])
          for x in prices),"of",len(prices))
    print("Word-weighted ray estimates",float(rp),float(rs))
    print("Water sums / rooms",float(path),float(pair))
    print("Lean rowPrice upper bounds below cap",mean_ok,"of",len(mean))
    ok = water_ok and mean_ok==len(mean)
    print("Combined gate","PASS" if ok else "OPEN")
    if "--write" in sys.argv:
        report = dict(loads=rows,dominant_split=dominant,early_by_split=list(map(str,splits)),
                      pinned_mean_ratios={q:str(v) for q,v in pinned.items()},
                      witness_ratios={q:str(witness[q]/limits[q]) for q in limits},
                      coverage_ratios={q:str(coverage[q]/limits[q]) for q in limits},
                      ray_path_ratio=str(rp),ray_pair_ratio=str(rs),
                      direct_path_ratio=str(dp),direct_diagonal_ratio=str(dd),
                      direct_below_four_fifths=max(dp,dd)<F(4,5),path_ratio=str(path),pair_ratio=str(pair),
                      mean_ratios={q:str(mean[q]/limits[q]) for q in mean},passed=ok)
        write_ratios(report)
        (AUDIT/"joint_rooms.json").write_text(json.dumps(report,indent=2)+"\n")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
