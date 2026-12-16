"""Audit the unmodified local import closure against compiled candidate modules."""
import argparse
from pathlib import Path
import re
import tempfile

from read_linked import audit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--obstructions',action='store_true',
                        help='Only check the two local implications against SkelCodec')
    parser.add_argument('--exact-count', action='store_true',
                        help='Extend the full assembly audit with InputBudgetExact')
    args = parser.parse_args()
    if args.obstructions and args.exact_count:
        parser.error('--exact-count requires the full audit, not --obstructions')
    base = Path(__file__).resolve().parents[1]
    done = set()
    with tempfile.TemporaryDirectory() as tmp:
        def build(name):
            source = base / f"{name}.lean"
            if name in done or not source.exists():
                return 0
            code = source.read_text()
            count = sum(build(dep) for dep in re.findall(r"^import (\S+)",code,re.M))
            print("Checking",name,flush=True)
            count += audit(Path(tmp),name,code)
            done.add(name)
            return count

        if args.obstructions:
            source = (base/"CodeWLowerAdaptive.lean").read_text()
            start = source.index("/-- An option-valued replay")
            end = source.index("/-- Uniqueness is local",start)
            code = """import ShrincsGolfCandidate.Match.Tapered.SkelCodec
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
set_option Elab.async false
set_option maxHeartbeats 350000
""" + source[start:end]
            if audit(Path(tmp),"LocalImplications",code)!=2:
                raise RuntimeError("Expected two local checks")
            return
        checks = build("InputBudgetExact" if args.exact_count else "CodeWLowerAdaptive")
        if not {'CodeWLowerSplit','CodeWLowerAdaptive'} <= done:
            raise RuntimeError('Missing full replay import')
        print(len(done),"modules and",checks,"axiom checks passed")


if __name__ == '__main__':
    main()
