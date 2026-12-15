"""Run on a patched copy of the Worker A pin. LEAN_PATH must include the
pin's prebuilt ShrincsGolfCandidate.Match.Tapered.CodeWMeanBridge and imports.
Usage: python3 replay.py /path/to/patched/repo /path/to/new/log/directory
"""
import json, os, re, resource, subprocess, sys, time
from pathlib import Path

root = Path(sys.argv[1]).resolve()
out = Path(sys.argv[2]).resolve()
out.mkdir(parents=True, exist_ok=False)
src = root/"research/worker-a-lean"
scripts = src/"checks"
os.environ["PYTHONPATH"] = str(root/"research/worker-a-python")
os.environ.update(LEAN_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1",
                  LEAN_PATH=f"{out}:"+os.environ["LEAN_PATH"])
swap = Path("/sys/fs/cgroup/memory.swap.current")

def check_swap():
    if swap.exists():
        assert int(swap.read_text()) == 0

def run(name, args, cwd=out, check_rss=False):
    start = time.monotonic()
    check_swap()
    with (out/(name+".log")).open("w") as log:
        child = subprocess.Popen(args, cwd=cwd, stdout=log, stderr=subprocess.STDOUT)
        _, code, usage = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(code)
    rss = usage.ru_maxrss
    print(f"{name}  exit={child.returncode}  seconds={time.monotonic()-start:.2f}  peak_KiB={rss}", flush=True)
    assert child.returncode == 0, name
    check_swap()
    if check_rss:
        assert rss < (3.0 if name == "WaterRoots" else 3.8)*1024**2, name
        assert not re.search(r"(error:|warning:|sorryAx)", (out/(name+".log")).read_text())

v = subprocess.check_output(["lean","--version"], text=True)
print(v.strip())
assert "4.33.1" in v
for mod in ["CodeWMeanExactCov","MeanWeighted","MeanBridgeBudget","MeanBudgetFloor",
            "MeanMarginal","MeanGainIE","MeanSupport","MeanGainNum","MeanPivotal",
            "MeanJoint","MeanFamilies","MeanCases","MeanZero","MeanWindow","MeanCapped","MeanExtent","MeanSeparated",
            "WaterRoots","WaterBudget","WaterScores","WaterEdges",
            "WaterJoint","WaterDiff","WaterCount","WaterTen","WaterTotals","WaterChain",
            "WaterDP","WaterPair","WaterRepeated","WaterCutoff","Audit"]:
    run(mod, ["lean","-j1","-M4550","-DautoImplicit=false","-R",str(src),
              "-o",str(out/(mod+".olean")),str(src/(mod+".lean"))], check_rss=True)

expected = set(re.findall(r"^#print axioms (.*)$", (src/"Audit.lean").read_text(), re.M))
audited = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",(out/"Audit.log").read_text())
independent = re.findall(r"'([^']+)' does not depend on any axioms", (out/"Audit.log").read_text())
audited.extend((name,"") for name in independent)
assert len(audited) == len(expected) == 329
assert {name for name,_ in audited} == expected
allowed = {"propext","Classical.choice","Quot.sound"}
assert all(set(a.replace(","," ").split()) <= allowed for _,a in audited)
print("Axiom allowlist passed for 329 declarations")
for name in ["bridge_obstruction","check_marginal","check_projection","marginal_lut","family_counts","water","shared"]:
    run(name, [sys.executable,"-B",str(scripts/(name+".py"))])
run("submission",[sys.executable,"-B","verifier/check_submission.py","submission"], root)
metadata = json.loads((out/"submission.log").read_text())
assert metadata["ok"] and metadata["files"] <= 1000 and metadata["bytes"] < 25*1024**2
print("Pinned submission layout check passed. The commit changes research files only.")
