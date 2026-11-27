# V5 independent recomputation: library (own implementation from the paper formulas)
# numpy float64 with explicit outward inflation (not strictly directed rounding).
import math, numpy as np
from math import exp, log, sqrt, lgamma, comb

TABLOG = 19.0
_P = None
RCAP = 30
INFL = 1.0 + 1e-9   # outward inflation for float64 accumulations


def table():
    global _P
    if _P is None:
        lim = int(math.exp(TABLOG)) + 1
        n = (lim - 1) // 2
        sv = np.ones(n + 1, dtype=bool)
        sv[0] = False
        for i in range(1, int((math.isqrt(lim) - 1) // 2) + 1):
            if sv[i]:
                p = 2 * i + 1
                sv[(p * p - 1) // 2::p] = False
        idx = np.nonzero(sv)[0]
        _P = (2 * idx + 1).astype(np.int64)
    return _P


def rho(u):
    return 3 * u * exp(-u / 2) / 25.0


def shortbin_err(u, v):
    return (u * exp(-u / 2) + v * exp(-v / 2) + (v - u) * (u + 1) * exp(-u / 2)) / 25.0


def Hup(u, v):
    """upper bound for sum_{e^u<p<=e^v} 1/p  (u>=8)"""
    return log(v / u) + min(rho(u) + rho(v), shortbin_err(u, v))


def Hlo(u, v):
    return log(v / u) - min(rho(u) + rho(v), shortbin_err(u, v))


def theta_err(x_log):
    # sqrt(x) log^2 x / 25 relative to e^{x_log}: returns err * e^{-x_log}
    return exp(-x_log / 2) * x_log ** 2 / 25.0


def Plow(t):
    return (1 + 1 / (2 * t) + 1 / (2 * t * t)) / (2 * t) - t * exp(-t / 2) / 15 - 8e6 * exp(-2 * t)


def Pup(t):
    return (1 + 1 / (2 * t) + 13 / (20 * t * t)) / (2 * t) + t * exp(-t / 2) / 15 + 8e6 * exp(-2 * t)


class BinStat:
    __slots__ = ("j", "s", "W", "x1", "c", "e", "table")


def make_bin(j, h):
    P = table()
    u = (j - 1) * h
    v = j * h
    b = BinStat()
    b.j = j
    if v <= TABLOG + 1e-9:
        i0 = int(np.searchsorted(P, exp(u), side="right"))
        i1 = int(np.searchsorted(P, exp(v), side="right"))
        g = 1.0 / (P[i0:i1].astype(np.float64) - 1.0)
        c = i1 - i0
        b.c = c
        b.table = True
        b.s = float(np.sum(g)) * INFL if c else 0.0
        b.W = math.exp(float(np.sum(np.log1p(-g)))) / INFL if c else 1.0
        b.x1 = c * exp(-v)
        e = np.zeros(RCAP + 1)
        e[0] = 1.0
        if c == 0:
            pass
        elif c <= 4000:
            co = np.zeros(RCAP + 1)
            co[0] = 1.0
            for gi in g:
                co[1:] = co[1:] + gi * co[:-1]
            e = co * INFL
            e[0] = 1.0
        else:
            s = b.s
            for r in range(1, RCAP + 1):
                e[r] = exp(r * log(s) - lgamma(r + 1))
        b.e = e
    else:
        b.table = False
        b.c = None
        # prime count upper bound * e^{-v}
        b.x1 = ((1 - exp(-h)) + exp(-v / 2) * v * v / 25.0 + exp(-u / 2) * u * u / 25.0 * exp(-h)) / u
        # sum 1/p upper
        sp = log(v / u) + min(rho(u) + rho(v), shortbin_err(u, v))
        b.s = (sp + exp(-u) / (1 - exp(-u))) * INFL
        gmax = exp(-u) / (1.0 - exp(-u))
        b.W = exp(-b.s / (1 - gmax)) / INFL
        e = np.zeros(RCAP + 1)
        for r in range(RCAP + 1):
            e[r] = exp(r * log(b.s) - lgamma(r + 1)) if r else 1.0
        b.e = e
    return b


class DP:
    """Rosser-weight recursion in T-space + support counts/moments (normalized)."""

    def __init__(self, K, h):
        self.K = K
        self.h = h
        n = K + 1
        self.Tp = np.zeros(n)
        self.Tm = np.zeros(n)
        self.ks = np.arange(n)
        self.U = {s: np.exp(-(1 - s) * h * np.arange(n)) for s in (0.0, 0.5, 1.0)}
        self.L = {s: np.exp(-(1 - s) * h * np.arange(n)) for s in (0.0, 0.5, 1.0)}

    def advance(self, b):
        K, h, j = self.K, self.h, b.j
        ks = self.ks
        n = K + 1
        km1 = (ks - 1) // j
        Ru = np.where(ks > 3 * j, 2 * ((km1 - 3) // 2) + 2, 0)
        Rl = np.where(ks < j, 0, np.where(ks <= 4 * j, 1, 2 * ((km1 - 2) // 2) + 1))
        maxR = int(max(Ru.max(), Rl.max())) + 2
        # e_r table (upper bounds)
        etab = np.zeros(maxR + 2)
        nn = min(len(b.e), maxR + 2)
        etab[:nn] = b.e[:nn]
        s = b.s
        for r in range(len(b.e), maxR + 2):
            etab[r] = exp(r * log(s) - lgamma(r + 1)) if s > 0 else 0.0
        # count coefficients x_r (sigma=0): C(c,r) e^{-r j h}
        xr = np.zeros(maxR + 2)
        xr[0] = 1.0
        x1 = b.x1
        for r in range(1, maxR + 2):
            if b.table and b.c is not None and b.c <= 2000:
                if r <= b.c:
                    xr[r] = comb(b.c, r) * exp(-r * j * h)
                else:
                    xr[r] = 0.0
            else:
                xr[r] = exp(r * log(x1) - lgamma(r + 1)) if x1 > 0 else 0.0
            if xr[r] < 1e-300 and r > 3:
                xr[r:] = 0.0
                break
        # choose rm
        rm = 0
        for r in range(1, min(RCAP, maxR) + 1):
            if etab[r] > 1e-22 or xr[r] * (1 + h) ** r > 1e-22:
                rm = r
        Tp, Tm = self.Tp, self.Tm
        Tmax = max(Tp.max(), Tm.max())
        sp = np.zeros(n)
        sm = np.zeros(n)
        cnts = {}
        for sg in (0.0, 0.5, 1.0):
            cnts[sg] = [np.zeros(n), np.zeros(n)]
        for r in range(0, rm + 1):
            sh = r * j
            if sh > K:
                break
            maskU = (Ru[sh:] >= r)
            maskL = (Rl[sh:] >= r)
            Xu = Tp if r % 2 == 0 else Tm
            Xl = Tm if r % 2 == 0 else Tp
            sp[sh:] += np.where(maskU, etab[r] * Xu[:n - sh], 0.0)
            sm[sh:] += np.where(maskL, etab[r] * Xl[:n - sh], 0.0)
            for sg in (0.0, 0.5, 1.0):
                yr = xr[r] * exp(sg * h * r)
                Cu = self.U[sg] if r % 2 == 0 else self.L[sg]
                Cl = self.L[sg] if r % 2 == 0 else self.U[sg]
                cnts[sg][0][sh:] += np.where(maskU, yr * Cu[:n - sh], 0.0)
                cnts[sg][1][sh:] += np.where(maskL, yr * Cl[:n - sh], 0.0)
        # failing tails
        tailU = etab[Ru + 1]
        tailL = np.where(ks < j, 0.0, etab[Rl + 1])
        # truncation extras for r>rm
        cum = np.cumsum(etab)
        extU = np.where(Ru > rm, cum[np.minimum(Ru, len(cum) - 1)] - cum[rm], 0.0) * Tmax
        extL = np.where(Rl > rm, cum[np.minimum(Rl, len(cum) - 1)] - cum[rm], 0.0) * Tmax
        newTp = (sp + tailU + extU) / b.W
        newTm = (sm + tailL + extL) / b.W
        # counts truncation extras
        for sg in (0.0, 0.5, 1.0):
            cmax = max(self.U[sg].max(), self.L[sg].max())
            xs = np.array([xr[r] * exp(min(sg * h * r, 700.0)) for r in range(len(xr))])
            cx = np.cumsum(xs)
            eU = np.where(Ru > rm, cx[np.minimum(Ru, len(cx) - 1)] - cx[rm], 0.0) * cmax
            eL = np.where(Rl > rm, cx[np.minimum(Rl, len(cx) - 1)] - cx[rm], 0.0) * cmax
            self.U[sg] = cnts[sg][0] + eU
            self.L[sg] = cnts[sg][1] + eL
        self.Tp, self.Tm = newTp, newTm

    def snap(self):
        return dict(Tp=self.Tp.copy(), Tm=self.Tm.copy(),
                    U={s: a.copy() for s, a in self.U.items()},
                    L={s: a.copy() for s, a in self.L.items()})


def prog_cost(logmod, a, b, v):
    """(4): progression cost per modulus in units X V_N(z); logmod = upper bound of log modulus"""
    return 2 * exp(-a / 2) / v * (max(6.254, 0.5375 * logmod) + b / 800.0)


def vlo(logz):
    """lower bound for prod_{3<=p<=z}(1-1/(p-1))"""
    P = table()
    tl = TABLOG
    if logz <= tl:
        i1 = int(np.searchsorted(P, exp(logz), side="right"))
        g = 1.0 / (P[:i1].astype(np.float64) - 1.0)
        return exp(float(np.sum(np.log1p(-g)))) / INFL
    g = 1.0 / (P.astype(np.float64) - 1.0)
    ex = float(np.sum(np.log1p(-g)))
    Pm = int(P[-1])
    tail = Hup(tl, logz) + 1.0 / (Pm - 1) + 1.0 / Pm
    return exp(ex - tail) / INFL


B1 = 0.2614972128476428
_CS = None


def S_tab(x):
    """exact sum_{p<=e^x} 1/p (incl. p=2), x<=TABLOG"""
    global _CS
    P = table()
    if _CS is None:
        _CS = np.cumsum(1.0 / P.astype(np.float64))
    i = int(np.searchsorted(P, exp(x), side="right"))
    return 0.5 + (float(_CS[i - 1]) if i > 0 else 0.0)


def F_tab(x):
    return S_tab(x) - log(x) - B1
