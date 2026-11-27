"""Enclose the six full-set conductor moments in first-cell-proof.tex exactly.

The calculation expands the displayed generating expression over its 631
nontrivial squarefree conductors. All comparisons use rational arithmetic.
Run with Python 3.10+ and its standard library.
"""

from fractions import Fraction
from itertools import combinations
from math import isqrt, prod


HEAD = (3, 5, 7)
TAIL = (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
SCALE = 10**13


def quantize(lower, upper):
    return Fraction(lower*SCALE // 1, SCALE), Fraction(-(-upper*SCALE // 1), SCALE)


def reduced_log(value):
    """For 1 <= value <= 2 use the positive power series of 2*atanh(r)."""
    if not 1 <= value <= 2:
        raise ValueError("logarithm range")
    r = (value-1)/(value+1)
    lower = 2*sum(r**(2*j+1)/(2*j+1) for j in range(40))
    tail = 2*r**81/(81*(1-r*r))
    return lower, lower + tail


def log_bounds(p):
    m = p.bit_length()-1
    log2 = reduced_log(Fraction(2))
    reduced = reduced_log(Fraction(p, 2**m))
    return quantize(m*log2[0] + reduced[0], m*log2[1] + reduced[1])


def sqrt_bounds(value):
    numerator = isqrt(value.numerator * SCALE**2 // value.denominator)
    lo, hi = Fraction(numerator, SCALE), Fraction(numerator+1, SCALE)
    if not lo**2 <= value < hi**2:
        raise ArithmeticError("invalid square-root enclosure")
    return lo, hi


def compute():
    primes = HEAD + TAIL
    g = {p: Fraction(1, p-1) for p in primes}
    d = {p: 1-g[p] for p in primes}
    logs = {p: log_bounds(p) for p in primes}
    roots = {p: sqrt_bounds(Fraction(2*p-3, p*(p-2))) for p in primes}
    head_density = prod(d[p] for p in HEAD)
    tail_principal = 1-sum(g[p] for p in TAIL) + sum(g[p]*g[q] for p,q in combinations(TAIL, 2))
    tail_terms = [((), tail_principal)]
    tail_terms += [((p,), d[p]*(1 - sum(g[q] for q in TAIL if q != p))) for p in TAIL]
    tail_terms += [((p,q), d[p]*d[q]) for p,q in combinations(TAIL, 2)]
    # Reconstruct A_f directly from every signed sieve modulus before using
    # the short generating expression. This also checks its sign grouping.
    coefficients = {}
    for size in range(len(HEAD)+1):
        for head in combinations(HEAD, size):
            for tail, _ in tail_terms:
                modulus = head + tail
                term = Fraction((-1)**len(modulus), prod(p-1 for p in modulus))
                for length in range(len(modulus)+1):
                    for conductor in combinations(modulus, length):
                        f = prod(conductor)
                        coefficients[f] = coefficients.get(f, 0) + term
    moments = [[[Fraction(0) for _ in range(3)] for _ in range(2)] for _ in range(2)]
    conductors = set()
    for size in range(len(HEAD)+1):
        for head in combinations(HEAD, size):
            for tail, coefficient in tail_terms:
                selected = head + tail
                if not selected:
                    continue
                conductor = prod(selected)
                if conductor in conductors or coefficient <= 0:
                    raise ArithmeticError("nonpositive weight or duplicate conductor")
                conductors.add(conductor)
                if abs(coefficients[conductor])*prod(p-2 for p in selected) != head_density*coefficient:
                    raise ArithmeticError("coefficient disagrees with the signed sieve expansion")
                for side in range(2):
                    log_conductor = sum(logs[p][side] for p in selected)
                    sqrt_product = prod(roots[p][side] for p in selected)
                    for sigma, multiplier in enumerate((1, sqrt_product)):
                        weight = head_density*coefficient*multiplier
                        for k in range(3):
                            moments[side][sigma][k] += weight*log_conductor**k
    if len(conductors) != 631 or conductors | {1} != coefficients.keys():
        raise ArithmeticError("wrong number of conductors")
    limits = (("166.575", "1433.487", "12916.281"),
              ("11.3860", "80.7824", "637.8431"))
    print(f"{len(conductors)} nontrivial conductors. Rational enclosures with denominator {SCALE}:")
    for sigma, row in enumerate(limits):
        for k, limit in enumerate(row):
            lo, hi = quantize(moments[0][sigma][k], moments[1][sigma][k])
            if not lo <= hi < Fraction(limit):
                raise ArithmeticError(f"enclosure failed for row {sigma}, k={k}")
            print(f"sigma={('0','1/2')[sigma]}  k={k}  "
                  f"[{int(lo*SCALE)}, {int(hi*SCALE)}] / {SCALE} < {limit}")


if __name__ == "__main__":
    compute()
