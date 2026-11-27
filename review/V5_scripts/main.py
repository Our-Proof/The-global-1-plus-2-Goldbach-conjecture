import math, numpy as np
from math import exp, log, sqrt
from lib import *

DELTA = 1e-3
ETA = 1e-2


def Pup_v(t):
    return (1 + 1 / (2 * t) + 13 / (20 * t * t)) / (2 * t) + t * np.exp(-t / 2) / 15 + 8e6 * np.exp(-2 * t)


def Plow_v(t):
    return (1 + 1 / (2 * t) + 1 / (2 * t * t)) / (2 * t) - t * np.exp(-t / 2) / 15 - 8e6 * np.exp(-2 * t)


def rho_v(u):
    return 3 * u * np.exp(-u / 2) / 25.0


def Hup_v(u, v):
    lg = np.log(v / u)
    r1 = rho_v(u) + rho_v(v)
    r2 = (u * np.exp(-u / 2) + v * np.exp(-v / 2) + (v - u) * (u + 1) * np.exp(-u / 2)) / 25.0
    return lg + np.minimum(r1, r2)


def phi_bins(a, b, u, vq, rl, rh):
    """Phi_bin (incl. factor 2L): arrays rl,rh (r-bin log edges); q bin [u,vq]. upper bound.
    sup over L in [a,b]: 2a Pup(a+d-x_hi) - 2b Plow(rl) exp(4 rl + 2u - 2(b+d))"""
    d = DELTA
    thi = a + d - (vq + rh)
    ok = thi >= 8.0
    t = np.where(ok, thi, 8.0)
    first = 2 * a * Pup_v(t)
    sub = 2 * b * Plow_v(rl) * np.exp(4 * rl + 2 * u - 2 * (b + d))
    return np.where(ok, np.maximum(0.0, first - sub), 0.0)


def masses(a, b, Zl, Yl, wf):
    d = DELTA
    # one-medium
    nq = max(1, int(math.ceil((Yl - Zl) / wf - 1e-12)))
    qe = np.minimum(Zl + wf * np.arange(nq + 1), Yl)
    qe[-1] = Yl
    if Zl < TABLOG < Yl:
        qe = np.unique(np.append(qe, TABLOG))
    nq = len(qe) - 1
    G = np.zeros(nq)
    for i in range(nq):
        u, vq = qe[i], qe[i + 1]
        rmax = (b + d - u) / 2.0
        nr = int(math.ceil((rmax - Yl) / wf)) + 1
        if nr <= 0:
            continue
        re = Yl + wf * np.arange(nr + 1)
        rl, rh = re[:-1], re[1:]
        keep = rl < rmax
        rl, rh = rl[keep], rh[keep]
        ph = phi_bins(a, b, u, vq, rl, rh)
        Hr = Hup_v(rl, rh)
        G[i] = float(np.sum(Hr * ph))
    istab = qe[1:] <= TABLOG + 1e-12
    lw = np.array([(S_tab(qe[i + 1]) - S_tab(qe[i]) + 1e-11) if istab[i] else math.log(qe[i + 1] / qe[i]) for i in range(nq)])
    M1 = float(np.dot(G, lw))
    err = 0.0
    for i in range(nq):
        if istab[i]:
            continue
        if i == 0 or istab[i - 1]:
            if i > 0 and abs(qe[i] - TABLOG) < 1e-9:
                err += -G[i] * (F_tab(TABLOG) - 1e-9)
            else:
                err += rho(qe[i]) * G[i]
        else:
            err += rho(qe[i]) * abs(G[i] - G[i - 1])
        if i == nq - 1:
            err += rho(qe[i + 1]) * G[i]
    M1 += err
    # zero-medium
    top = (b + d) / 3.0
    m = int(math.ceil((top - Yl) / wf)) + 1
    e0 = Yl + wf * np.arange(m + 2)
    M0 = 0.0
    for i in range(m + 1):
        u, vq = e0[i], e0[i + 1]
        if u > top:
            break
        rmax = (b + d - u) / 2.0
        k_hi = int(math.ceil((rmax - Yl) / wf)) + 1
        idx = np.arange(i, min(k_hi, len(e0) - 1))
        if len(idx) == 0:
            continue
        rl = e0[idx]
        rh = e0[idx + 1]
        keep = rl < rmax
        rl, rh = rl[keep], rh[keep]
        if len(rl) == 0:
            continue
        ph = phi_bins(a, b, u, vq, rl, rh)
        Hr = Hup_v(rl, rh)
        Hq = float(Hup_v(np.array(u), np.array(vq)))
        w = np.ones(len(rl))
        w[0] = 0.5  # same bin
        M0 += Hq * float(np.sum(w * Hr * ph))
    return M1, M0, dict(nq=nq, err=err)


# ---------------- remainder -----------------
def kernel_consts():
    M = 2.0 / DELTA
    BM = log(M)
    I0 = 5.0 / 3 + BM
    I1 = (2.0 / 3) * log(5) + 0.5 * BM ** 2 + 4 * (1 - 1 / M) + BM + 1 + 2 / M
    return I0, I1


def zero_consts(A, U, r, ell, nmax=512):
    """A_*, B_*, m0, t for plateau [A,U] with ramps eta"""
    eta = ETA
    alpha = 0.7
    t = A - eta
    m0 = log((U + eta) / t)
    K2 = 4 / (eta * t) + 5 / (t * t)
    n = np.arange(1, nmax + 1)
    xn = r + (n - 1) * ell
    mn = np.minimum(np.minimum(m0, 2.0 / (A * xn)), K2 / xn ** 2)
    c_r = (alpha ** 2 + r ** 2) / (2 * alpha)
    c_l = (alpha ** 2 + (ell / 2) ** 2) / (2 * alpha)
    Astar = c_r * m0 + 2 * c_l * float(np.sum(mn))
    Bstar = 2 * c_l * float(np.sum(mn * np.log(1 + xn + ell / 2)))
    # tails n>nmax
    X0 = r + (nmax - 1) * ell
    Astar += 2 * c_l * K2 / (ell * X0)
    cc = 1 + ell / 2
    Bstar += 2 * c_l * (K2 / ell) * ((log(cc + X0) + 1) / X0)
    return Astar, Bstar, m0, t


_bz_cache = {}


def best_zero(A, U, b, kh):
    key = (round(A, 9), round(U, 9), round(b, 6), round(kh, 6))
    if key in _bz_cache:
        return _bz_cache[key]
    best = None
    I0, I1 = kernel_consts()
    for r in (0.5, 1, 2, 4, 8, 16):
        for ell in (0.5, 1, 2, 4, 8, 16, 32):
            As, Bs, m0, t = zero_consts(A, U, r, ell)
            E0 = m0 * exp(-t / 2) / (1 - exp(-2 * t)) + Hup(t / 2, (U + ETA) / 2) / 2 + 7 * exp(-t / 10) + b * exp(-t / 2) / t
            E1 = exp(-t / 2) / t
            f = exp(1.5 * DELTA) / 3.14
            T0 = f * ((12 * As + Bs + E0) * I0 + As * I1)
            T1 = f * (As + E1) * I0
            if best is None or T0 + kh * T1 < best[0]:
                best = (T0 + kh * T1, T0, T1, (r, ell))
    _bz_cache[key] = best
    return best


def ex(x):
    return exp(min(x, 700.0))


def rem_family(a, b, v, coef, H1, H2, lQ1, lQ2, plateau, kh, Cs):
    """Cs=(C0hat,Chalfhat,C1hat) normalized (incl d=1). remainder in units X V_N(z)"""
    tot, T0, T1, ch = best_zero(plateau[0], plateau[1], b, kh)
    C0h, Chh, C1h = Cs
    pref = coef * 2 * a / v * sqrt(H1 * H2)
    t0 = C0h * ex(kh - a / 2) - ex(-a / 2)
    sq1 = (ex(lQ1 / 2 + kh / 2 - a / 2) + ex(lQ2 / 2 + kh / 2 - a / 2)) / sqrt(2) * Chh         - (ex(lQ1 / 2 - a / 2) + ex(lQ2 / 2 - a / 2)) / sqrt(2)
    sq2 = ex((lQ1 + lQ2) / 2 - a / 2) / 2 * (C1h - 1.0)
    stuff = max(t0, 0) + max(sq1, 0) + max(sq2, 0)
    return pref * (T0 + T1 * kh) * stuff, ch


def rem_family_fold(a, b, v, coef, H1, H2, lQ1, lQ2, plateau, kh, fs):
    """fs=(c0,ch,c1,d1) numpy vectors over E. returns vector of remainders (units X V_N(z))"""
    tot, T0, T1, ch_ = best_zero(plateau[0], plateau[1], b, kh)
    c0, ch, c1, d1 = fs
    pref = coef * 2 * a / v * sqrt(H1 * H2)
    ea = exp(-a / 2)
    t0 = np.maximum(c0 - d1 * ea, 0.0)
    lch = np.log(np.maximum(ch, 1e-300))
    sq1 = np.zeros_like(c0)
    for i in range(len(c0)):
        x = (ex(lQ1 / 2 + lch[i] - a / 2) + ex(lQ2 / 2 + lch[i] - a / 2)) / sqrt(2) \
            - (ex(lQ1 / 2 - a / 2) + ex(lQ2 / 2 - a / 2)) / sqrt(2) * d1[i]
        sq1[i] = max(x, 0.0)
    sq2 = np.array([max(ex((lQ1 + lQ2) / 2 - a / 2) / 2 * (c1[i] - d1[i]), 0.0) for i in range(len(c0))])
    return pref * (T0 + T1 * kh) * (t0 + sq1 + sq2)


_bz2_cache = {}


def zero_pars(A, U, b, kh):
    """best (c, D, F) triple for Z(tau,d)=c + D*log d + F*log(|tau|+4)  (times the common f)"""
    key = (round(A, 9), round(U, 9), round(b, 6), round(kh, 6))
    if key in _bz2_cache:
        return _bz2_cache[key]
    best = None
    for r in (0.5, 1, 2, 4, 8, 16):
        for ell in (0.5, 1, 2, 4, 8, 16, 32):
            As, Bs, m0, t = zero_consts(A, U, r, ell)
            E0 = m0 * exp(-t / 2) / (1 - exp(-2 * t)) + Hup(t / 2, (U + ETA) / 2) / 2 + 7 * exp(-t / 10) + b * exp(-t / 2) / t
            E1 = exp(-t / 2) / t
            c = 12 * As + Bs + E0
            D = As + E1
            Fv = As
            val = c + D * kh + Fv * 8.0
            if best is None or val < best[0]:
                best = (val, c, D, Fv)
    _bz2_cache[key] = best
    return best


def rem_family_ds(a, b, v, coef, H1, lQ1, platR, platS, kh, fs):
    """double smooth: q sharp (H1,Q1), r and s smooth. fs=(c0,ch,c1,d1) vectors (c1 unused)"""
    I0, I1 = kernel_consts()
    Mm = 2.0 / DELTA
    BM = log(Mm)
    I2 = (2.0 / 3) * log(5) ** 2 + BM ** 3 / 3 + 16 + BM ** 2 + 2 * BM + 2 + (4 * BM + 2) / Mm + 16 / (3 * Mm * Mm)
    _, cr, Dr, Fr = zero_pars(platR[0], platR[1], b, kh)
    _, cs, Ds, Fs = zero_pars(platS[0], platS[1], b, kh)
    Ld = kh
    f = exp(1.5 * DELTA) / 3.14
    T2 = f * ((cr + Dr * Ld) * (cs + Ds * Ld) * I0 + (Fr * (cs + Ds * Ld) + Fs * (cr + Dr * Ld)) * I1 + Fr * Fs * I2)
    c0, ch, c1, d1 = fs
    pref = coef * 2 * a / v * sqrt(H1)
    ea = exp(-a / 2)
    t0 = np.maximum(c0 - d1 * ea, 0.0)
    lch = np.log(np.maximum(ch, 1e-300))
    sq1 = np.array([max(ex(lQ1 / 2 + lch[i] - a / 2) / sqrt(2) - ex(lQ1 / 2 - a / 2) / sqrt(2) * d1[i], 0.0) for i in range(len(c0))])
    return pref * T2 * (t0 + sq1)
