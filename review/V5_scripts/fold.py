import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import math, numpy as np
from math import exp, log
from lib import *

BLOCK = [3, 5, 7, 11, 13, 17, 19]
NB = len(BLOCK)


def phi(p):
    return p - 1


def Ftable(h):
    """F[sigma][E][par][k] for k=0..kcrit, E over 128 masks (bit i <-> BLOCK[i]); also A1 (u=1 coefficient) """
    cost = [int(math.ceil(math.log(p) / h - 1e-12)) for p in BLOCK]
    kcrit = 3 * max(cost) + sum(cost) + 2
    nm = 1 << NB
    phis = np.ones(nm)
    pr = np.ones(nm)
    for m in range(nm):
        for i in range(NB):
            if m >> i & 1:
                phis[m] *= phi(BLOCK[i])
                pr[m] *= BLOCK[i]
    sign = np.array([(-1) ** bin(m).count("1") for m in range(nm)], float)
    WE = np.zeros(nm)
    for E in range(nm):
        w = 1.0
        for i in range(NB):
            if not (E >> i & 1):
                w *= 1 - 1.0 / (BLOCK[i] - 1)
        WE[E] = w
    order = list(range(NB - 1, -1, -1))  # decreasing primes
    subset_of = np.zeros((nm, nm), bool)  # subset_of[E][c] = c subset of E
    for E in range(nm):
        for c in range(nm):
            subset_of[E, c] = (c & ~E) == 0
    F = {s: np.zeros((nm, 2, kcrit + 1)) for s in (0.0, 0.5, 1.0)}
    A1 = np.zeros((nm, 2, kcrit + 1))
    for par in (0, 1):
        for k in range(kcrit + 1):
            # accepted subsets
            acc = np.zeros(nm)

            def dfs(pos, mask, ln, cap):
                acc[mask] = sign[mask] / phis[mask]
                for idx in range(pos, NB):
                    i = order[idx]
                    j = cost[i]
                    if (par + ln) % 2 == 0:  # new length odd -> test
                        if not (cap > 3 * j):
                            continue
                    dfs(idx + 1, mask | (1 << i), ln + 1, cap - j)

            dfs(0, 0, 0, k)
            T = subset_of * acc[None, :]          # [E][c]
            A = T.copy()
            for i in range(NB):
                bit = 1 << i
                for m in range(nm):
                    if not (m & bit):
                        A[:, m] += A[:, m | bit]
            absA = np.abs(A)
            for s in (0.0, 0.5, 1.0):
                F[s][:, par, k] = WE * (absA * (phis * pr ** (-s))[None, :]).sum(axis=1)
            A1[:, par, k] = WE * absA[:, 0]
    return F, A1, kcrit


def forward_masses(h, K, Zs, jlow=None):
    """top-down masses of the large-prime prefix v (primes > 19) for the upper root with capacity K, bins Zs..jlow.
    returns M[sigma][par] arrays over k (normalized: Mhat = M * exp(-(1-sigma)(K-k)h))"""
    if jlow is None:
        jlow = int(math.ceil(math.log(23) / h - 1e-12))  # bin of 23
    n = K + 1
    ks = np.arange(n)
    M = {s: np.zeros((2, n)) for s in (0.0, 0.5, 1.0)}
    for s in M:
        M[s][0, K] = 1.0
    for j in range(Zs, jlow - 1, -1):
        bn = make_bin(j, h)
        if bn.table and bn.c == 0:
            continue
        # allowed r for each (par,k): loop steps
        rmaxk = 200
        # coefficients
        xr = np.zeros(rmaxk + 1)
        xr[0] = 1.0
        for r in range(1, rmaxk + 1):
            if bn.table and bn.c is not None and bn.c <= 2000:
                xr[r] = comb(bn.c, r) * exp(-r * j * h) if r <= bn.c else 0.0
            else:
                xr[r] = exp(r * log(bn.x1) - lgamma(r + 1)) if bn.x1 > 0 else 0.0
            if xr[r] < 1e-300 and r > 3:
                break
        newM = {s: np.zeros((2, n)) for s in M}
        for par in (0, 1):
            # Rallowed[k]
            Ra = np.zeros(n, int)
            for kk in range(n):
                r = 0
                cap = kk
                p = par
                while True:
                    # try add (r+1)-th prime
                    if p == 0:  # new length odd -> test
                        if not (cap > 3 * j):
                            break
                    r += 1
                    cap -= j
                    p ^= 1
                    if r >= 60:
                        break
                Ra[kk] = r
            for r in range(0, 61):
                if xr[r] == 0.0 and r > 0:
                    break
                sh = r * j
                if sh > K:
                    break
                src = ks[Ra >= r]
                src = src[src >= sh]
                if len(src) == 0:
                    continue
                for s in M:
                    y = xr[r] * exp(s * h * r)
                    newM[s][par ^ (r & 1), src - sh] += y * M[s][par, src]
        # truncated tail r>60 ignored only when x tiny (x1^61/61!): safe-guard add to r=60 bound not needed in practice
        M = newM
    return M


def fold_sums(M, F, A1, kcrit, K, h, a):
    """returns per E: (c0,ch,c1,d1)  c0=sum M0 F0 exp((K-k)h-a/2); ch=sum Mhat F exp((K-k)h/2) ; c1=sum M1 F1; d1=W_E|A1(0,K)|"""
    nm = F[0.0].shape[0]
    n = K + 1
    ks = np.arange(n)
    kk = np.minimum(ks, kcrit)
    out = []
    c0 = np.zeros(nm); ch = np.zeros(nm); c1 = np.zeros(nm)
    for par in (0, 1):
        w0 = M[0.0][par] * np.exp((K - ks) * h - a / 2)
        c0 += F[0.0][:, par, kk] @ w0
        wh = M[0.5][par] * np.exp((K - ks) * h / 2)
        ch += F[0.5][:, par, kk] @ wh
        c1 += F[1.0][:, par, kk] @ M[1.0][par]
    d1 = A1[:, 0, min(K, kcrit)]
    return c0, ch, c1, d1
