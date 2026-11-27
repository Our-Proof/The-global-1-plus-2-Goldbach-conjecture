import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import math, time
from fractions import Fraction
from math import exp, log, sqrt, floor
from lib import *
from ordinary import ordinary, run_dp
import main as M


def groups_for(splits, Zl, Yl):
    ed = [Zl] + [Zl + s * (Yl - Zl) for s in splits] + [Yl]
    return list(zip(ed[:-1], ed[1:]))


def charges(a, b, v, h, Zl, Yl, kp_info, splits, fs=None, ds=False, delta=M.DELTA, eta=M.ETA):
    """returns (extras_sum_unscaled, rem) for given grouping; extras in units before (1+T)R e^{2d} scaling,
    already includes fq"""
    kh, Cs = kp_info
    z = exp(min(Zl,700.0))
    fq = (z - 1) / (z - 2)
    grp = groups_for(splits, Zl, Yl)
    PY = Pup(Yl)
    ext = 0.0
    rem = 0.0
    B = b + delta
    for (u, w) in grp:
        H1 = Hup(u, w)
        lC = (B - u) / 2
        H2 = Hup(Yl, lC)
        ext += 0.25 * 2 * b * H1 * Hup(Yl - eta, Yl) * PY * fq
        ext += 0.5 * 2 * b * H1 * Hup(lC - eta, lC) * PY * fq
        ext += 0.25 * 2 * b * H1 * Hup(lC, lC + eta) * PY * fq
        if ds:
            r1 = M.rem_family_ds(a, b, v, 0.25, H1, w, (Yl, lC), (Yl, lC), kh, fs)
            r2 = M.rem_family_ds(a, b, v, 0.5, H1, w, (Yl, lC), (lC, B - u - Yl), kh, fs)
            # middle-strip extras (fin:6)
            Hs = Hup(Yl - eta, Yl) + Hup(lC, lC + eta)
            ext += 0.25 * 2 * b * H1 * Hs * Pup(Yl - eta) * fq + 0.5 * 2 * b * H1 * Hs * Pup(lC - eta) * fq
        elif fs is None:
            r1, _ = M.rem_family(a, b, v, 0.25, H1, H2, w, lC, (Yl, lC), kh, Cs)
            r2, _ = M.rem_family(a, b, v, 0.5, H1, H2, w, lC, (lC, B - u - Yl), kh, Cs)
        else:
            r1 = M.rem_family_fold(a, b, v, 0.25, H1, H2, w, lC, (Yl, lC), kh, fs)
            r2 = M.rem_family_fold(a, b, v, 0.5, H1, H2, w, lC, (lC, B - u - Yl), kh, fs)
        rem = rem + r1 + r2
    if B > 3 * Yl:
        lc0 = (B - Yl) / 2
        H0 = Hup(Yl, lc0)
        ext += 2 * b * H0 * H0 * (Hup(Yl - eta, Yl) / 6 + Hup(lc0, lc0 + eta) / 6 + Hup(lc0 - eta, lc0) / 2) * 3  # crude: no P(R) saving, factor 3 safety
        if ds:
            r1 = M.rem_family_ds(a, b, v, 1.0 / 6, H0, lc0, (Yl, lc0), (Yl, lc0), kh, fs)
            r2 = M.rem_family_ds(a, b, v, 0.5, H0, lc0, (Yl, lc0), (lc0, B - 2 * Yl), kh, fs)
        elif fs is None:
            r1, _ = M.rem_family(a, b, v, 1.0 / 6, H0, H0, lc0, lc0, (Yl, lc0), kh, Cs)
            r2, _ = M.rem_family(a, b, v, 0.5, H0, H0, lc0, lc0, (lc0, B - 2 * Yl), kh, Cs)
        else:
            r1 = M.rem_family_fold(a, b, v, 1.0 / 6, H0, H0, lc0, lc0, (Yl, lc0), kh, fs)
            r2 = M.rem_family_fold(a, b, v, 0.5, H0, H0, lc0, lc0, (lc0, B - 2 * Yl), kh, fs)
        rem = rem + r1 + r2
    if fs is not None:
        rem = float(np.max(rem))
    return ext, rem


def compute_cell(c, h, wf_rel=2e-4, splits_opts=((.54, .8), (), (.3, .54, .8)), fold=None, ds=False):
    a = float(Fraction(c['a'])); b = float(Fraction(c['b']))
    Zl, Yl = c['logz'], c['logy']
    Z = round(Zl / h); Y = round(Yl / h)
    th = []
    for t in c['th']:
        kp = int(floor(Fraction(t['theta']) * Fraction(c['a']) / Fraction(h).limit_denominator(1000)))
        Zs = (kp - 1) // 3
        th.append((t, kp, Zs))
    K = max(c['Km'], max(kp for _, kp, _ in th), int(0.6 * a / h) + 2)
    v = vlo(Zl)
    snapZ, snaps = run_dp(a, b, h, Z, [z for _, _, z in th], K)
    o = ordinary(a, b, h, Z, Y, c['Km'], snapZ, v)
    M1, M0, info = M.masses(a, b, Zl, Yl, wf_rel * a)
    res = dict(ord=o, v=v, M1=M1, M0=M0, th=[])
    z = exp(min(Zl,700.0))
    fq = (z - 1) / (z - 2)
    d = M.DELTA
    for (t, kp, Zs) in th:
        sn = snaps[Zs]
        Tps = sn['Tp'][kp]
        Cs = (sn['U'][0.0][kp], sn['U'][0.5][kp], sn['U'][1.0][kp])
        zs = Zs * h
        Rr = exp(-Hlo(Zl, zs)) * exp((b / Zl) / (z - 2))
        kh = kp * h
        best = None
        fs = None
        if fold is not None:
            import fold as FD
            Mm = FD.forward_masses(h, kp, Zs)
            fs = FD.fold_sums(Mm, fold[0], fold[1], fold[2], kp, h, a)
        for sp in splits_opts:
            ext, rem = charges(a, b, v, h, Zl, Yl, (kh, Cs), sp, fs, ds)
            if best is None or ext + rem < best[0]:
                best = (ext + rem, ext, rem, sp)
        _, ext, rem, sp = best
        fac = (1 + Tps) * Rr * exp(2 * d)
        mainv = fac * (0.5 * fq * M1 + M0 + ext) * INFL
        rep = fac * 6 * b * b * exp(-min(Yl, 700.0)) * 1.001
        mainv += rep
        # rem: remainder is a bound on error in (X V) units already; multiplied by upper sieve? the remainder is the
        # sum over d of |lambda_d| * char-sum bounds, (units XV) -> no extra factor
        endp = 2 * b * exp(zs - a) / v
        net = o['budget'] - mainv - rem * INFL - endp
        res['th'].append(dict(theta=t['theta'], kp=kp, Zs=Zs, cutoff=zs, cutoff_log=t['cutoff'], Tps=Tps, Rr=Rr, main=mainv, ext=ext*fac,
                              rem=rem * INFL, endp=endp, net=net, split=sp, C0=log(Cs[0]) + kh, log=t))
    return res


if __name__ == '__main__':
    from parselog import parse, cmd
    import re
    n = sys.argv[1]; idx = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    R = 'e:/code/chen/chen-claude-team/review_1plus2/rerun/'
    cells = parse(R + n + '.log'); c = cells[idx]; cm = cmd(R + n + '.log')
    gs = re.search(r'--grid-step ([\d.]+)', cm); h = float(gs.group(1)) if gs else .125
    t0 = time.time()
    r = compute_cell(c, h)
    o = r['ord']
    print(c['a'], c['b'], 'budget', o['budget'], 'log', c['budget'], 'M1', r['M1'], 'M0', r['M0'])
    for t in r['th']:
        L = t['log']
        print('   ext',t['ext'],'C0',t['C0']);print(' th', t['theta'], 'cut', t['cutoff'], L['cutoff'], 'Tps', t['Tps'], 'Rr', t['Rr'], 'main', t['main'], L['main'], 'rem', t['rem'], L['rem'], 'net', t['net'], L['net'], t['split'])
    print(time.time() - t0)
