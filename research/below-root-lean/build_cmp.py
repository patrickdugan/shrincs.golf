import os, re, resource, subprocess, sys, time

ROOT = '/home/ubuntu/work-below'
DIR = ROOT + '/research/below-root-lean'
OLEANS = ROOT + '/.below_oleans'
TC = '/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.33.1/bin'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

def get_env():
    env = os.environ.copy()
    env['PATH'] = TC + ':/home/ubuntu/.elan/bin:/usr/bin:/bin'
    env['LEAN_NUM_THREADS'] = '1'
    lp = subprocess.check_output(['lake', '--offline', 'env', 'printenv', 'LEAN_PATH'], cwd=ROOT, env=env).decode().strip()
    env['LEAN_PATH'] = OLEANS + ':' + lp
    return env

def build(name, mem=3750, check_axioms=False):
    src = f'{DIR}/{name}.lean'
    out = f'{OLEANS}/{name}.olean'
    env = get_env()
    t0 = time.time()
    p = subprocess.run(
        ['/usr/bin/time', '-v', TC + '/lean', '-j1', f'-M{mem}', '-DautoImplicit=false', '-o', out, src],
        cwd=ROOT, env=env, capture_output=True, text=True
    )
    dt = time.time() - t0
    rss = 0
    nswap = 0
    for l in p.stderr.splitlines():
        if 'Maximum resident set size' in l:
            rss = int(l.split(':')[-1].strip())
        elif 'Swaps:' in l:
            nswap = int(l.split(':')[-1].strip())
    if p.stdout.strip():
        print(p.stdout.strip())
    if p.returncode != 0:
        for l in p.stderr.splitlines():
            if not l.startswith('	') and 'Command being timed' not in l:
                print(l)
        print(f'FAIL {name} rc={p.returncode} rss={rss} KiB ({rss/1024/1024:.3f} GiB) swap={nswap} time={dt:.1f}s')
        sys.exit(p.returncode)
    if rss >= 3.8 * 1024 * 1024 or nswap != 0:
        print(f'RESOURCE LIMIT EXCEEDED {name}: rss={rss} KiB swap={nswap}')
        sys.exit(2)
    if check_axioms:
        txt = open(src).read()
        axioms = re.findall(r'depends on axioms: \[([^\]]*)\]', p.stdout)
        cnt = len(axioms) + p.stdout.count('does not depend on any axioms')
        if cnt != txt.count('#print axioms') or 'sorryAx' in p.stdout:
            print('AXIOM CHECK FAILED')
            sys.exit(3)
        for g in axioms:
            if not set(map(str.strip, g.split(','))) <= ALLOWED_AXIOMS:
                print('DISALLOWED AXIOM:', g)
                sys.exit(3)
    print(f'OK {name} rss={rss} KiB ({rss/1024/1024:.3f} GiB) swap={nswap} time={dt:.1f}s')

if __name__ == '__main__':
    mem = 3750
    ca = False
    names = []
    for a in sys.argv[1:]:
        if a.startswith('-M'):
            mem = int(a[2:])
        elif a == '--axioms':
            ca = True
        else:
            names.append(a)
    for n in names:
        build(n, mem=mem, check_axioms=ca)
