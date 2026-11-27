"""Directed rational enclosure of the sharp outer prime sum in §2.

Partition the q- and v-axes at steps of 1/32 in their logarithmic parameters.
If q is in bin i, log q >= 65/16+i/32.  If v is in bin j, v >= j/32.
On the positive support write x=(43-log(q)-2Y-v)/Y, Y=243/16.
Here Y*H(2Y+Y*x) <= x/(1+x), since
log(1+x) <= ((1+x)-1/(1+x))/2, and x/(1+x) is increasing.
Integrate the nonnegative F exactly on each full v-bin using its six
exponential coefficients and rational enclosures of exp(-1/32).
"""

from fractions import Fraction as Q
from math import factorial, gcd, isqrt, prod


SCALE = 10**13
STEP = 32
Y = Q(243,16)
MAX_BINS = 274
COEFF = (Q(1), Q(-44,43), Q(1,86), Q(1,258), Q(1,516), Q(1,172))


def up(x):
    return Q(-(-x*SCALE//1), SCALE)


def down(x):
    return Q(x*SCALE//1, SCALE)


def is_prime(n):
    return n >= 2 and all(n % p for p in range(2,isqrt(n)+1))


def audit():
    # exp(65/16)<59. Also exp(1/32) <= (1-1/512)^(-16).
    # This follows from 1-u <= exp(-u) by raising to power 16.
    ratio = Q(103178,100000)
    if not Q(512,511)**16 < ratio:
        raise ArithmeticError("invalid geometric step")
    endpoints = [Q(59)]
    for _ in range(MAX_BINS):
        endpoints.append(up(endpoints[-1]*ratio))
    starts = [-(-v//1) for v in endpoints]
    if not all(a<b for a,b in zip(starts,starts[1:])):
        raise ArithmeticError("overlapping cutoffs")
    # Enlarge to numbers with no prime factor <=200, while retaining the
    # exceptional primes <=200 themselves. Every genuine q in the range is included.
    small = {n for n in range(2,201) if is_prime(n)}
    primorial = prod(small)
    harmonic = []
    for a,b in zip(starts,starts[1:]):
        mass = sum((SCALE+q-1)//q for q in range(a,b)
                   if q in small or gcd(q,primorial)==1)
        harmonic.append(Q(mass,SCALE))

    # Alternating Taylor bounds, followed by outward fixed-point products.
    lo = sum(Q(-1,STEP)**k/factorial(k) for k in range(10))
    hi = lo+Q(-1,STEP)**10/factorial(10)
    lower, upper = [Q(1)], [Q(1)]
    for _ in range(7*MAX_BINS):
        lower.append(down(lower[-1]*lo))
        upper.append(up(upper[-1]*hi))
    fmass = []
    for j in range(MAX_BINS):
        mass = Q()
        for k,c in enumerate(COEFF,2):
            if c > 0:
                mass += c*(upper[k*j] - lower[k*(j+1)])/k
            else:
                mass += c*(lower[k*j] - upper[k*(j+1)])/k
        fmass.append(up(mass))

    envelope = [Q()]
    for k in range(1,MAX_BINS+1):
        x = Q(k,STEP)/Y
        envelope.append(up(x/(1+x)))
    total = Q()
    for i,h in enumerate(harmonic):
        inner = sum(fmass[j] * envelope[MAX_BINS-i-j] for j in range(MAX_BINS-i))
        total += h * up(Q(129,2)/Y*inner)
    upper_sum = up(total)
    if not upper_sum < Q(16261851,10**8):
        raise ArithmeticError(f"outer sum too large: {upper_sum}")
    print(f"{MAX_BINS} logarithmic bins, last exclusive q endpoint {starts[-1]}")
    print(f"Sharp outer sum <= {int(SCALE*upper_sum)}/{SCALE} < 0.16261851")


if __name__ == "__main__":
    audit()
