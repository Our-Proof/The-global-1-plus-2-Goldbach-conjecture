# Section 4. The computer-assisted sieve for $43\leq\log N\leq4600$

For every even integer $N$ in this range, the sieve gives a prime $p$ for which $N-p$ is prime or a product of two distinct primes. Section 2 of the paper reaches $\log N=43$ from below, and Section 3 treats $\log N\geq4600$. This folder contains the analytic bounds, numerical verifier, parameters, and recorded results for the intervening range. [Analytic bounds (PDF)](analytic-bounds.pdf) · [LaTeX source](analytic-bounds.tex)

## What the computation proves

Fix a closed interval $[a,b]$ for $\log N$. The ordinary sieve gives a lower bound for the weighted count of sifted complements $N-p$. It deducts repeated prime factors, proper prime powers in the first summand, and the unit complement. Some products of three distinct primes still have positive weight. A second sieve on $N-qrs$ bounds their contribution. The weight of the desired representations is bounded below by the ordinary budget minus three upper bounds: the switched principal term, the contribution from nonprincipal characters, and the small-prime endpoint term. A strictly positive difference gives a representation.

The estimates apply to every even $N$ in the closed interval. For example, a factor $N^{-1/2}$ in an upper error bound is at most $e^{-a/2}$ throughout the interval. The verifier constructs the interval endpoints from rational parameters. It encloses the numerical bounds on a grid of spacing $10^{-28}$ and rounds lower endpoints down and upper endpoints up. Several admissible sieve levels may be tested on one interval. A positive bound for any one admissible choice suffices. The lines labelled `mixed` use the choices for the individual prime ranges described in the analytic notes.

| Range of $\log N$ | Weight on the prime variable, $w(x)$ | Closed intervals | Smallest lower bound from the four printed terms |
|---|---|---:|---:|
| $[43,106]$ | $x(1-x)$ | 1,295 | 0.000011896 |
| $[106,4600]$ | $1-x$ | 724 | 0.000295718 |

The bounds are in units of $X V_N(z)$, where $X=N\int_0^1 w(x)\,dx$ and $V_N(z)$ is the positive sieve product. With the quadratic weight $X=N/6$, and with the linear weight $X=N/2$.

The [Lean supplement](lean/README.md) checks the 2,019 selected options against their source lines and proves coverage over the real interval, including both endpoints. It formalizes the ordinary score in (3), the loss from dropping proper prime powers and the unit complement, and the full or half charge for surviving triples. The [cell assembly](lean/CellSieveAssembly.lean) proves that a lower bound for the ordinary weighted sum and an upper bound for the switched triple sum, both for the same option, imply a positive count of eligible representations. The [progression lemmas](lean/OrdinaryProgression.lean) turn pointwise error bounds into normalized bounds on a cell under an explicit lower bound for the sieve volume. A [finite prime product](lean/WeakestCellVolume.lean) proves this volume bound for the smallest-margin cell in run 009 and 173 other records with the same parameters for this product.

The global theorem takes the finite binary verification and the Section 2 and 3 propositions as inputs. For the middle range, deriving the two weighted-sum estimates from the analytic argument and the verifier's numerical bounds remains open in this formalization. Run `section-4/lean/check.sh` from the repository root to compile the supplement.

## A worked interval

On $310\leq\log N\leq315$, the ordinary budget is at least $0.231056146$. At sieve level $\theta=0.460$, the principal, character, and endpoint terms are at most $0.229792140$, $0.000968287$, and $0.000000001$. Subtracting the printed upper bounds from the printed lower bound gives

$$
0.231056146-0.229792140-0.000968287-0.000000001=0.000295718>0.
$$

The verifier also prints `net>=0.000295720`. It obtains this bound by subtracting at full working precision before rounding the result down. The audit checks positivity both ways on all 2,019 intervals. [Run 095, first interval](runs/095.log)

## Reproduce the results

Use Python 3.12 or later with its standard library. Run these commands from the `section-4` directory with assertions enabled.

| Command | Result |
|---|---|
| `python -B verify.py` | Reads the 104 recorded runs, reconstructs all rational endpoints, checks that consecutive intervals meet, and checks a positive lower bound on each interval. |
| `python -B verify.py --replay 95` | Recomputes the eight intervals in run 095, including the example above, and compares every printed numerical row with the record. |
| `python -B verify.py --replay all` | Recomputes all 104 runs in sequence and checks their numerical rows against the records. |
| `python -B verifier/check_primitive.py` | Tests the character projectors, finite sieve weights, and prime-window identities on exact examples. |

Line $k$ of [commands.txt](commands.txt) gives the exact command for run $k$ in [runs/](runs/). To execute a line directly, use the [verifier directory](verifier/) as the working directory. The three-decimal endpoint labels in the logs are for display. The exact endpoints follow from `--cover` and `--width`.

For a code reading order, start with [ordinary.py](verifier/ordinary.py) for the ordinary budget, then [spectral.py](verifier/spectral.py) for the switched terms, the choice of sieve levels, and the positivity test. [bounds.py](verifier/bounds.py) implements directed arithmetic. The 104 records and these numerical modules come from the [archived verifier revision](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture/tree/4d065df1ba80dcb4da11e3fe37f21491be77203d).
