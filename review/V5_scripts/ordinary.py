import math, numpy as np
from fractions import Fraction
from math import exp, log
from lib import *


def run_dp(a, b, h, Z, Zs_list, K):
    """returns snapZ and list of snapshots at each Zs (dict by Zs)"""
    dp = DP(K, h)
    need = set(Zs_list)
    snapZ = None
    snaps = {}
    jmax = max([Z] + list(Zs_list))
    for j in range(1, jmax + 1):
        bn = make_bin(j, h)
        if bn.table and bn.c == 0:
            pass
        else:
            dp.advance(bn)
        if j == Z:
            snapZ = dp.snap()
        if j in need:
            snaps[j] = dp.snap()
    return snapZ, snaps


def ordinary(a, b, h, Z, Y, Km, snapZ, v):
    out = {}
    Tm = snapZ["Tm"]
    Tp = snapZ["Tp"]
    # lower
    Tlow = Tm[Km]
    Chat = snapZ["L"][0.0][Km]
    cost = Chat * exp(Km * h - a / 2) * 2 / v * (max(6.254, 0.5375 * Km * h) + b / 800.0)
    out["Tlow"] = Tlow
    out["lowcost"] = cost
    lower = 1 - Tlow * INFL - cost * INFL
    out["lower"] = lower
    # half-upper
    kcap = int(math.floor(0.6 * a / h + 1e-12))
    ws = []
    mains = []
    costs = []
    istab = []
    xcost = []
    for j in range(Z + 1, Y + 1):
        bn = make_bin(j, h)
        u = (j - 1) * h
        vv = j * h
        tab = bn.table
        mj = bn.s if tab else log(vv / u)
        best = None
        for kap in range(0, min(kcap - j, len(Tp) - 1) + 1):
            ct = bn.x1 * snapZ["U"][0.0][kap] * exp((kap + j) * h - a / 2) * 2 / v * (max(6.254, .5375 * (kap + j) * h) + b / 800.0)
            f = mj * (1 + Tp[kap]) + ct
            if best is None or f < best[0]:
                best = (f, kap, ct)
        ws.append(1 + Tp[best[1]])
        costs.append(best[2])
        mains.append(mj)
        istab.append(tab)
    ws = np.array(ws)
    tot = float(np.dot(ws, mains))
    # Abel error over analytic bins only
    err = 0.0
    n = len(ws)
    for i in range(n):
        if istab[i]:
            continue
        j = Z + 1 + i
        # start boundary of bin i
        if i == 0 or istab[i - 1]:
            xs = (j - 1) * h
            if abs(xs - TABLOG) < 1e-9 and i > 0:
                err += -ws[i] * (F_tab(TABLOG) - 1e-9)
            else:
                err += rho(xs) * ws[i]
        else:
            err += rho((j - 1) * h) * abs(ws[i] - ws[i - 1])
        if i == n - 1:
            err += rho(j * h) * ws[i]
    conv = sum(ws[i] * exp(-(Z + i) * h) / (1 - exp(-(Z + i) * h)) for i in range(n) if not istab[i])
    half = 0.5 * (tot + err + conv + sum(costs)) * INFL
    out["half"] = half
    out["half_parts"] = (tot, err, sum(costs))
    # squares
    Jq = int(math.floor(0.15 * a / h))
    sq = 0.0
    for j in range(Z + 1, Jq + 1):
        bn = make_bin(j, h)
        u = (j - 1) * h
        vv = j * h
        s2 = bn.x1 * exp(vv - 2 * u) / (1 - exp(-u))
        best = None
        for kap in range(0, min(kcap - 2 * j, len(Tp) - 1) + 1):
            ct = bn.x1 * snapZ["U"][0.0][kap] * exp((2 * j + kap) * h - a / 2) * 2 / v * (max(6.254, .5375 * (2 * j + kap) * h) + b / 800.0)
            f = s2 * (1 + Tp[kap]) + ct
            if best is None or f < best:
                best = f
        sq += best
    sq += exp(-Jq * h) / (2 * (1 - exp(-Jq * h)) * v)
    out["squares"] = sq * INFL
    out["end"] = 6 * b * exp(-a / 2) / v * INFL
    out["budget"] = lower - half - out["squares"] - out["end"]
    return out
