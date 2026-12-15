"""Exact Python five-axis histogram with an optional GMP implementation."""
import ctypes as ct
from functools import cache
from math import comb
from pathlib import Path
import subprocess
import tempfile

import numpy as np
from water_contact import unit, block, delta, bin32

if not __debug__:
    raise RuntimeError("Enable assertions")

BITS = 200
S = 1 << BITS
R = 1190
BIN = np.array([bin32(r) if r else 327 for r in range(R+1)], dtype=np.int64)[unit.ravel()]


@cache
def native():
    src = Path(__file__).with_suffix('.cpp')
    with tempfile.TemporaryDirectory() as temp:
        lib = str(Path(temp) / 'hist.so')
        subprocess.run(['g++','-std=c++17','-O3','-fPIC','-shared',str(src),
                        '-o',lib,'-lgmpxx','-lgmp'],check=True)
        h = ct.CDLL(lib)
    assert ct.sizeof(ct.c_long) == 8
    h.dist.argtypes = [ct.c_void_p]*3+[ct.c_int]*3+[ct.c_ulong]*3+[ct.c_int,ct.c_void_p]
    h.dist.restype = None
    h.convolution.argtypes = [ct.c_void_p,ct.c_int,ct.c_void_p,ct.c_int,ct.c_void_p]
    h.convolution.restype = None
    return h


def hist(cdf, den):
    pm = delta(cdf)
    assert pm.min() >= 0 and pm.sum() == cdf.flat[-1]
    z = np.zeros(328, dtype=object)
    np.add.at(z, BIN, pm.ravel())
    return [(int(n)*S+den-1)//den for n in z[:-1]]


def packed(v):
    assert len(v) <= 3271 and all(0 <= x < 1 << 230 for x in v)
    return b''.join(x.to_bytes(60, 'little') for x in v)


def multiply(x, y):
    a, b = len(x)//60, len(y)//60
    assert 1 <= a <= 3271 and 1 <= b <= 327
    out = ct.create_string_buffer(60*(a+b-1))
    native().convolution(x,a,y,b,out)
    return int.from_bytes(out.raw, 'little')


def unroll(z, n):
    v = z.to_bytes(60*n, 'little')
    return [(int.from_bytes(v[i:i+60], 'little')+S-1) >> BITS for i in range(0,len(v),60)]


def point(i, v):
    return block(tuple(v if j==i else 0 for j in range(5)))


@cache
def streak(first, stop, terminal):
    steps = 4 if terminal else 5
    return block(tuple(0 if j<first else 1 if j<stop or stop==steps else
                       2 if j==stop else 0 for j in range(5)))


@cache
def primitives(rates, bonus):
    steps = len(rates)
    end = steps == 4
    assert steps in (4, 5) and 0 <= bonus <= 256
    # All side intensities scaled by 32768. The next bit is still fair.
    assert all(0 <= a <= 64 for a in rates)
    ed = R << steps
    fd = ed << 15
    e = sum(streak(0, i, end) << (steps-1-i) for i in range(steps))
    f = np.full(unit.shape, fd, dtype=np.int64)
    b = np.zeros_like(f)
    z = np.ones_like(f)
    for i, a in enumerate(rates):
        f += (a*(point(i,1)+point(i,2))) << (steps-1)
        for j in range(i+1, steps):
            f += (a*streak(i+1,j,end)) << (steps-1-(j-i))
        b += (a*streak(i+1,steps,end)) << i
        if bonus and not (end and i==3):
            z *= bonus+point(i,2)//R
    zd = bonus**(3 if end else 5) if bonus else 1
    return np.stack([e,unit,f,b,z],axis=-1),ed,fd,zd


def distribution(n, m, rates, bonus, states, reference=False, *, selected=False, splits=False, pin=None):
    """Column j collects outgoing counts through states[j], last uncapped."""
    x, ed, fd, zd = primitives(tuple(rates),bonus)
    if selected:
        # Exactly m off donors interact. Remove the silent term from each
        # factor before exponentiation. Normalize slot weights and choose a uniform action.
        assert sum(rates) > 0
        x = x.copy()
        x[...,2] -= fd
        fd = ed * (3 * sum(rates)) // 2
        assert sum(x[-1,-1,-1,-1,-1,2:4]) == fd
    if pin is not None:
        # Add one distinguished activation. For each fixed outgoing
        # indicator its CDF is an independent scalar multiplier.
        slot,end = pin
        assert selected and not bonus and end in (0,1) and 0<=slot<len(rates)
        u,_,silent,_ = primitives(tuple(int(i==slot) for i in range(len(rates))),0)
        x[...,4] = u[...,2+end] - (0 if end else silent)
        zd = ed*3//2
    assert 0 <= n <= 32 and 0 <= m <= 32 and 1 <= len(states) <= 33
    assert sorted(set(states)) == list(states) and states[-1] <= 32 and states[0] == 0
    if reference:
        e,a,f,b,z = [x[...,j].astype(object) for j in range(5)]
        def powers(x,y,m):
            return [comb(m,k)*(x**k)*(y**(m-k)) for k in range(m+1)]
        A,B = powers(a,e,n),powers(b,f,m)
        prev = -1
        out = {}
        for hi in states:
            c = sum(A[u]*B[v] for u in range(n+1) for v in range(m+1)
                    if prev < u+v and (hi == states[-1] or u+v <= hi))
            out[hi] = hist(c*z,ed**n*fd**m*zd)
            if splits:
                h = [out[hi]]
                for axis in range(5):
                    # Exclude the outcomes below the full-depth level
                    # on one axis, then difference the remaining CDF.
                    diff = np.zeros_like(c)
                    top = (slice(None),)*axis+(7,)
                    diff[top] = (c*z)[top] - (c*z)[(slice(None),)*axis+(6,)]
                    h.append(hist(diff,ed**n*fd**m*zd))
                out[hi] = h
            prev = hi
        return out
    which = np.array(states,dtype=np.int64)
    lanes = 6 if splits else 1
    out = ct.create_string_buffer(len(which)*lanes*327*32)
    assert x.flags.c_contiguous and BIN.flags.c_contiguous
    native().dist(x.ctypes.data,BIN.ctypes.data,which.ctypes.data,n,m,len(which),
                  ed,fd,zd,lanes,out)
    v = out.raw
    if splits:
        a = np.frombuffer(v,dtype="V32").reshape(len(which),6,327)
        return {int(u): [[int.from_bytes(x,"little") for x in row] for row in a[i]]
                for i,u in enumerate(which)}
    return {int(u): [int.from_bytes(v[k:k+32],'little')
                     for k in range(i*327*32,(i+1)*327*32,32)] for i,u in enumerate(which)}


def pinned(n,j,t,slot,reference=False):
    assert j>=1 and n+j<=32
    out = {}
    for end in range(2):
        law = distribution(n,j-1,(1,)*t,0,range(n+j) if t==5 else (0,),
                           reference,selected=True,pin=(slot,end))
        for k,v in law.items():
            h = k+end if t==5 else 0
            out[h] = [x+y for x,y in zip(out.get(h,[0]*327),v)]
    return out


def check():
    for n,m,rates,bonus,states in [
            (1,0,[0]*5,0,[0,1]), (3,2,[15,16,32,64,15],32,[0,1,2,3]),
            (1,2,[32]*4,64,[0]), (0,4,[64]*5,0,[0,1,2,4]),
            (5,1,[15]*5,0,[0,1,2,3,4,5]), (0,0,[0]*5,32,[0,1,3])]:
        got = distribution(n,m,rates,bonus,states)
        assert got == distribution(n,m,rates,bonus,states,True)
        if n==1 and m==0:
            assert got[1][326] == S//32 and sum(got[1]) == S//32
    # Reassemble the unpartitioned CDF from the selected-donor basis.
    # Rounding in each piece and the unsplit law is independent.
    for steps in (4, 5):
        n,m,h = 2,3,32
        states = [0] if steps == 4 else list(range(n+m+1))
        full = distribution(n,m,(h,)*steps,0,states)
        acc = {k: [0]*327 for k in states}
        den = 65536**m
        for j in range(m+1):
            d = distribution(n,j,(1,)*steps,0,states,selected=True)
            if j == 1:
                assert d == distribution(n,j,(1,)*steps,0,states,True,selected=True)
            w = comb(m,j)*(3*steps*h)**j*65536**(m-j)
            for k in states:
                acc[k] = [u+w*v for u,v in zip(acc[k],d[k])]
        for k in states:
            assert all(-den < u-den*v < (65536+3*steps*h)**m
                       for u,v in zip(acc[k],full[k]))
    print('Selected-donor expansion PASS')
    for steps in (4,5):
        args = (2,1,(1,)*steps,6,[0,1,2,3])
        d = distribution(*args,selected=True,splits=True)
        assert d == distribution(*args,True,selected=True,splits=True)
        assert all(all(x<=y for x,y in zip(w,a[0])) for a in d.values() for w in a[1:])
    print('Five split-slot marginals PASS')
    for h in ((0,0,32,16,16),(64,32,16,16)):
        args = (1,1,h,0,(0,1,2))
        a = distribution(*args,selected=True)
        assert a == distribution(*args,True,selected=True)
        slots = [distribution(1,1,tuple(int(i==j) for j in range(len(h))),0,
                              (0,1,2),selected=True) for i in range(len(h))]
        for k in a:
            for i,v in enumerate(a[k]):
                assert abs(sum(w*s[k][i] for w,s in zip(h,slots))-v*sum(h)) < sum(h)
    print('Nonuniform activation schedules PASS')
    for t in (4,5):
     for n,j in ((0,1),(2,2),(1,3)):
        v=distribution(n,j,(1,)*t,0,range(n+j+1) if t==5 else (0,),selected=True)
        r=[pinned(n,j,t,u) for u in range(t)]
        assert r[-1]==pinned(n,j,t,t-1,True)
        for k,row in v.items():
            for i,w in enumerate(row):
                d=sum(z[k][i] for z in r)-w*t
                assert -t<d<2*t
    print('Pinned activation CDFs and uniform averages PASS')
    v = [S//3,S,1,0,1]
    w = [S//7,S//2,0,S]
    c = unroll(multiply(packed(v),packed(w)),len(v)+len(w)-1)
    assert c == [(x+S-1)//S for x in np.convolve(v,w)]
    print('Six joint bin kernels and exact convolution PASS')


if __name__=='__main__':
    check()
