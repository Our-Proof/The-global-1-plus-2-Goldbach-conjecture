"""Recompute the 14 first-power rows, 8 square rows and their endpoints.

Inputs and formulas are from first-cell-proof.tex at Overleaf ccdf086.
Run with Python 3.10 or newer. Every endpoint is rational. Each basic
operation rounds outwards to units of 10^-36. The logarithm and exponential
are enclosed by the two series and tail bounds in the manuscript.
This checks the numbers in the analytic bounds for the rows. The derivation
of those analytic bounds is a separate mathematical input.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import ceil, factorial, floor, isqrt, prod


SCALE = 10**36


@dataclass(frozen=True)
class Interval:
    lo: Fraction
    hi: Fraction

    @staticmethod
    def rounded(lo, hi):
        if lo > hi:
            raise ValueError("unordered interval endpoints")
        return Interval(Fraction(floor(lo * SCALE), SCALE),
                        Fraction(ceil(hi * SCALE), SCALE))

    def __add__(self, other):
        other = interval(other)
        return Interval.rounded(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-interval(other))

    def __rsub__(self, other):
        return interval(other) - self

    def __mul__(self, other):
        other = interval(other)
        ends = [x * y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval.rounded(min(ends), max(ends))

    __rmul__ = __mul__

    def reciprocal(self):
        if self.lo <= 0 <= self.hi:
            raise ZeroDivisionError("interval contains zero")
        return Interval.rounded(1 / self.hi, 1 / self.lo)

    def __truediv__(self, other):
        return self * interval(other).reciprocal()

    def __rtruediv__(self, other):
        return interval(other) * self.reciprocal()

    def __pow__(self, exponent):
        if type(exponent) is not int or exponent < 0:
            raise ValueError("expected a nonnegative integer exponent")
        if exponent == 0:
            return interval(1)
        half = self ** (exponent // 2)
        return half * half * (self if exponent % 2 else interval(1))

    def absolute(self):
        if self.lo >= 0:
            return self
        if self.hi <= 0:
            return -self
        return Interval(Fraction(0), max(-self.lo, self.hi))

    def positive_part(self):
        return Interval(max(Fraction(0), self.lo), max(Fraction(0), self.hi))


def interval(value):
    if isinstance(value, Interval):
        return value
    if not isinstance(value, (str, int, Fraction)):
        raise TypeError("use rational numbers or decimal strings")
    exact = Fraction(value)
    return Interval.rounded(exact, exact)


@cache
def exp_at(x):
    if x < 0:
        return exp_at(-x).reciprocal()
    if x > 43:
        raise ValueError("exp series here requires 0 <= |x| <= 43")
    reduced = interval(x) / 64
    term = total = interval(1)
    for n in range(1, 61):
        term = term * reduced / n
        total += term
    # At reduced argument <= 43/64, the positive remaining tail is <= 2/61!.
    total += Interval.rounded(0, Fraction(2, factorial(61)))
    return total ** 64


def exp(value):
    arg = interval(value)
    return Interval(exp_at(arg.lo).lo, exp_at(arg.hi).hi)


def log_reduced(x):
    if not 1 <= x <= 2:
        raise ValueError("log series requires 1 <= x <= 2")
    r = interval(x - 1) / interval(x + 1)
    square = r * r
    power = r
    total = interval(0)
    for j in range(40):
        total += 2 * power / (2*j + 1)
        power *= square
    tail = 2 * power / (81 * (1 - square))
    return Interval(total.lo, (total + tail).hi)


LOG_TWO = log_reduced(Fraction(2))


@cache
def log_at(x):
    if x <= 0:
        raise ValueError("log requires a positive argument")
    shift = 0
    while x >= 2:
        x /= 2
        shift += 1
    while x < 1:
        x *= 2
        shift -= 1
    return log_reduced(x) + shift * LOG_TWO


def log(value):
    arg = interval(value)
    return Interval(log_at(arg.lo).lo, log_at(arg.hi).hi)


def require_below(value, ceiling, label):
    if value.hi >= Fraction(ceiling):
        raise ArithmeticError(f"{label}: upper endpoint {value.hi} reaches {ceiling}")


def decimal_endpoint(value, digits, upper):
    scale = 10 ** digits
    integer = (ceil if upper else floor)(value * scale)
    sign = "-" if integer < 0 else ""
    whole, frac = divmod(abs(integer), scale)
    return f"{sign}{whole}.{frac:0{digits}d}"


def enclosure(value, digits=14):
    return "[" + decimal_endpoint(value.lo, digits, False) + ", " + decimal_endpoint(value.hi, digits, True) + "]"


SMALL_PRIMES = [p for p in range(3, 59) if all(p % d for d in range(2, isqrt(p)+1))]
SURVIVAL = prod((1 - interval(1)/(p-1) for p in SMALL_PRIMES), start=interval(1))


@dataclass(frozen=True)
class RowCoefficients:
    A: Interval
    C: Interval
    D: Interval

    def weight(self, j, t):
        principal = self.A / (exp(t) - 1)
        if j == 1:
            principal += self.A
        return principal + exp(t) * (self.C + self.D*t)

    def derivative(self, t):
        return exp(t)*(self.C + (t+1)*self.D) - self.A*exp(-t)/(1-exp(-t))**2

    def variation_primitive(self, t):
        return 2*exp(t/2)*((self.C+self.D)*(t-2) + self.D*(t**2-4*t+8))


def coefficients(k, m, j):
    if k is None:
        return RowCoefficients(43/(2*SURVIVAL), interval(0), interval(0))
    head, block = SMALL_PRIMES[:k], SMALL_PRIMES[k:m]
    density = {p: interval(1)/(p-1) for p in block}
    total_density = sum(density.values(), interval(0))
    require_below(total_density, 1, "second-block density")
    head_product = prod((1 - interval(1)/(p-1) for p in head), start=interval(1))
    c_one = 1 - total_density
    nontrivial_mass = log_mass = interval(0)
    for i, p in enumerate(block):
        c_p = (1 - density[p]) * (1 - total_density + density[p])
        nontrivial_mass += c_p
        log_mass += c_p * log(p)
        for q in block[:i]:
            c_one += density[p] * density[q]
            c_pq = (1 - density[p]) * (1 - density[q])
            nontrivial_mass += c_pq
            log_mass += c_pq * log(p*q)
    mass = c_one + nontrivial_mass
    K = 6 * exp(-interval("42.83")/2) * 2**k * head_product / SURVIVAL
    s = interval("50/193")
    A = head_product * c_one / SURVIVAL + interval("0.61")*K*mass
    C = K * (mass * (interval("-0.29")+interval("0.00001") +
                     s/2*sum((log(p) for p in head), interval(0))) + s*log_mass).positive_part()
    D = K * s * j * mass
    return RowCoefficients(A, C, D)


def rho(t):
    return 3*t*exp(-t/2)/25


def row_parts(j, u, w, row, previous):
    inverse_chord = interval(1)/(u*w)
    i_minus = exp(-u)*(1/u - inverse_chord) - exp(-w)*(1/w - inverse_chord)
    i_plus = exp(w)*(1/w + inverse_chord) - exp(u)*(1/u + inverse_chord)
    integral = (row.A*((log(w/u) if j == 1 else 0) + i_minus/(1-exp(-u))) +
                row.D*(exp(w)-exp(u)) + row.C*i_plus)
    variation = interval(0)
    signs = []
    if row.derivative(w).hi > 0:
        variation += 3*(row.variation_primitive(w)-row.variation_primitive(u))/25
        signs.append("+")
    if row.derivative(u).lo < 0:
        variation += rho(u)*row.A*(1/(exp(u)-1)-1/(exp(w)-1))
        signs.append("-")
    jump = interval(0) if previous is None else rho(u)*(row.weight(j,u)-previous.weight(j,u)).absolute()
    return integral, variation, jump, "".join(signs)


# Columns are left endpoint, size of complete sieve, total primes, printed bound.
FIRST_ROWS = [
    ("65/16",6,15,"0.2377666"), ("41/8",5,15,"0.2231419"), ("51/8",4,15,"0.1685666"),
    ("15/2",3,15,"0.1972488"), ("9",2,14,"0.0628002"), ("19/2",2,12,"0.0617422"),
    ("10",2,10,"0.0915072"), ("43/4",2,8,"0.0913098"), ("23/2",2,7,"0.0614721"),
    ("12",2,6,"0.0625158"), ("25/2",2,5,"0.0316416"), ("51/4",1,5,"0.0642538"),
    ("53/4",1,4,"0.1002641"), ("14",1,3,"0.1736711"),
]
SQUARE_ROWS = [
    ("65/16",3,15,"0.0027913"), ("19/4",2,10,"0.0014211"), ("11/2",2,7,"0.0006528"),
    ("25/4",1,4,"0.0004511"), ("15/2",0,2,"0.0001570"), ("17/2",0,1,"0.0002810"),
    ("41/4",None,None,"0.0004175"), ("14",None,None,"0.0000070"),
]


def verify_column(j, rows, end, left_ceiling, right_ceiling, total_ceiling):
    previous = None
    totals = interval(0)
    smallest_slack = None
    for i, (start,k,m,ceiling) in enumerate(rows):
        u = interval(start)
        w = interval(rows[i+1][0] if i+1 < len(rows) else end)
        row = coefficients(k,m,j)
        integral, variation, jump, signs = row_parts(j,u,w,row,previous)
        total = integral + variation + jump
        require_below(total, ceiling, f"j={j}, u={start}")
        if i == 0:
            left_correction = -row.weight(j,u) * (
                sum((interval(1)/p for p in [2]+SMALL_PRIMES), interval(0)) - log(u) - interval("0.26157"))
            if j == 1:
                require_below(integral, "0.23674787", "first example integral")
                require_below(variation, "0.00101866", "first example variation")
        slack = interval(ceiling) - total
        if smallest_slack is None or slack.lo < smallest_slack[0].lo:
            smallest_slack = (slack, start)
        print(f"j={j} u={start} k={k} m={m} derivative={signs} bound={ceiling}")
        print(f"  A={enclosure(row.A)} C={enclosure(row.C)} D={enclosure(row.D)}")
        print(f"  integral={enclosure(integral)} variation={enclosure(variation)} jump={enclosure(jump)}")
        print(f"  total={enclosure(total)}")
        totals += total
        previous = row
    right_correction = rho(w) * row.weight(j,w)
    require_below(left_correction, left_ceiling, f"j={j} left endpoint")
    require_below(right_correction, right_ceiling, f"j={j} right endpoint")
    totals += left_correction + right_correction
    if j == 1:
        totals /= 2
    require_below(totals, total_ceiling, f"j={j} column total")
    print(f"j={j} endpoints left={enclosure(left_correction)} right={enclosure(right_correction)}")
    print(f"j={j} total={enclosure(totals)} below {total_ceiling}")
    print(f"j={j} least printed-row slack at u={smallest_slack[1]}: {enclosure(smallest_slack[0], 18)}")


def verify_mertens_input():
    # Evaluate the manuscript's Euler--Maclaurin bound for gamma and the
    # zeta values. For zeta(2) use the elementary declining-function bound
    # sum_{n>512} 1/n^2 >= integral_{513}^infinity 1/x^2 dx.
    gamma_upper = sum((interval(1)/n for n in range(1,11)), interval(0)) - log(10)
    gamma_upper += interval("1/1200") - interval("1/20")
    require_below(gamma_upper, "0.577218", "gamma upper expression")
    zeta2_lower = sum((interval(1)/(n*n) for n in range(1,513)), interval("1/513"))
    upper = gamma_upper - log(zeta2_lower)/2
    for n, mobius in [(3,-1),(5,-1),(6,1),(7,-1),(10,1),(11,-1),(13,-1)]:
        integral = interval(1)/((n-1)*6**(n-1))
        lower = sum((interval(1)/k**n for k in range(1,6)), interval(0))
        lower += integral + interval(1)/(2*6**n)
        width = interval(n)/(12*6**(n+1))
        upper += mobius*log(lower if mobius < 0 else lower+width)/n
    upper += (1+interval("2/13"))/(14*2**13)
    require_below(upper, "0.261560", "Mertens constant upper expression")
    print(f"Mertens upper expression={enclosure(upper)} below 0.261560")


def main():
    verify_mertens_input()
    verify_column(1, FIRST_ROWS, "243/16", "-0.01754702", "0.00223075", "0.80630")
    verify_column(2, SQUARE_ROWS, "43/2", "-0.00031979", "0.00000001", "0.00586")
    sampling = 43/(4*SURVIVAL*(exp(interval("243/16"))-1))
    require_below(sampling, "0.000016", "remaining square sampling")
    print(f"remaining square sampling={enclosure(sampling)} below 0.000016")
    print("PASS: 22 rows, four outer endpoint corrections, both column totals and square sampling.")


if __name__ == "__main__":
    main()
