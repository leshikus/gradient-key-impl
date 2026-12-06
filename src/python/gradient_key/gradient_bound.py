r"""
The gradient key on random tables: bounds of ``the gradient-key article``.

A table is an `n \times m` binary matrix with distinct columns, uniform over
the set `\mathcal A_{n,m}`. The gradient key `G` tests, at each fork, the first
row of largest quality `\min(k, s-k)`, where `k` of the `s` columns at the fork
have a one in that row. The cost of a tree is its mean leaf depth.

The functions here fall into three groups.

- Exact values for small tables: :func:`gradient_cost`, :func:`exact_average`,
  :func:`path_formula`, :func:`complete_cost`, :func:`distinct_probability`,
  :func:`quality_le1_probability`.
- Exact probabilities of one row and the excess bound used in the checks:
  :func:`balanced_probability`, :func:`fail_probability`, :func:`theorem1_excess_bound`.
- :func:`crt_combine` for the output of the engine ``gradient_bound``.

AUTHORS:

- Written for the article on the gradient key (2026).

EXAMPLES::

    >>> from gradient_key.gradient_bound import exact_average, complete_cost
    >>> exact_average(3, 4)
    Fraction(71, 35)
    >>> complete_cost(4)
    Fraction(2, 1)
"""
# SPDX-License-Identifier: MIT
from __future__ import annotations

import itertools
import math
from fractions import Fraction
from math import comb

__all__ = [
    "gradient_cost",
    "exact_average",
    "path_formula",
    "path_formula_terms",
    "complete_cost",
    "complete_redundancy_sup",
    "distinct_probability",
    "quality_le1_probability",
    "balanced_probability",
    "fail_probability",
    "theorem1_excess_bound",
    "crt_combine",
]


# ---------------------------------------------------------------- exact small values


def _check_cell(n, m):
    """Raise ValueError unless n >= 1 and 1 <= m <= 2^n (otherwise no table has distinct columns)."""
    if not (isinstance(n, int) and isinstance(m, int) and n >= 1 and 1 <= m <= 2**n):
        raise ValueError(f"need integers n >= 1 and 1 <= m <= 2^n, got n={n}, m={m}")


def gradient_cost(columns, n):
    r"""
    Return the cost (mean leaf depth) of the gradient key on a set of columns.

    INPUT:

    - ``columns`` -- distinct integers in `[0, 2^n)`; bit `r` is row `r`
    - ``n`` -- number of rows

    OUTPUT: a ``Fraction``

    EXAMPLES:

    The words 000, 010, 110, 111 of the random-words chapter, written with the
    first position as bit 0 (so 110 is 3)::

        >>> gradient_cost([0b000, 0b010, 0b011, 0b111], 3)
        Fraction(2, 1)
        >>> gradient_cost([1, 2, 4], 3)
        Fraction(5, 3)
    """
    m = len(columns)
    if n < 1 or m < 1:
        raise ValueError(f"need n >= 1 and at least one column, got n={n}, m={m}")
    if any(not 0 <= c < 2**n for c in columns):
        raise ValueError("a column is not an n-bit word")

    def depth_sum(cols):
        s = len(cols)
        if s <= 1:
            return 0
        best, bestq = None, 0
        for r in range(n):
            k = sum((c >> r) & 1 for c in cols)
            q = min(k, s - k)
            if q > bestq:
                best, bestq = r, q
        if best is None:
            raise ValueError("columns are not distinct")
        one = [c for c in cols if (c >> best) & 1]
        zero = [c for c in cols if not (c >> best) & 1]
        return s + depth_sum(one) + depth_sum(zero)

    return Fraction(depth_sum(list(columns)), m)


def exact_average(n, m):
    r"""
    Return `C_avg(n,m;G)`, the average cost of the gradient search tree over `\mathcal A_{n,m}`.

    The cost does not depend on the order of the columns, so the average is
    taken over `m`-subsets of `\{0,1\}^n`. Brute force; the C++ engine
    ``gradient_bound exact`` does the same for larger cases.

    EXAMPLES:

    Agreement with the monograph's `t_{n,4}(G) = 2 + p_{n,4}/4`::

        >>> all(exact_average(n, 4) == 2 + quality_le1_probability(n, 4) / 4 for n in (2, 3, 4))
        True
        >>> exact_average(3, 5) == Fraction(12, 5) + Fraction(2, 5) * quality_le1_probability(3, 5)
        True
    """
    _check_cell(n, m)
    words = range(2**n)
    total = Fraction(0)
    count = 0
    for cols in itertools.combinations(words, m):
        total += gradient_cost(cols, n)
        count += 1
    return total / count


def _integer_partitions(a, top=None):
    top = a if top is None else top
    if a == 0:
        yield []
        return
    for v in range(min(a, top), 0, -1):
        for rest in _integer_partitions(a - v, v):
            yield [v] + rest


def _partition_weight(lam):
    a = sum(lam)
    c = math.factorial(a)
    for v in lam:
        c //= v
    for v in set(lam):
        c //= math.factorial(lam.count(v))
    return -c if (a - len(lam)) % 2 else c


def path_formula(n, m):
    r"""
    Return `C_avg(n,m;G)` from the path formula (Proposition S2.2 of docs/supplementary-exact-results.md; exact, slow reference version).

    The sum runs over chains `m = s_0 > \dots > s_d \ge 2` and one integer
    partition of each cell size; see ``src/cpp/gradient_bound.cpp`` for the fast
    version. No chain is pruned here. The terms are :func:`path_formula_terms`.

    EXAMPLES::

        >>> all(path_formula(n, m) == exact_average(n, m) for n in (2, 3, 4) for m in range(2, min(2**n, 6) + 1))
        True
        >>> path_formula(20, 3)
        Fraction(5, 3)
    """
    _check_cell(n, m)
    tables = math.prod(2**n - i for i in range(m))
    total = sum(mult * coef * fn for mult, coef, fn in path_formula_terms(n, m).values())
    return Fraction(total, tables)


def path_formula_terms(n, m):
    r"""
    Return the terms of the path formula: a dictionary from (chain, partitions of
    the cells) to the triple (`\prod_j\binom{s_j-1}{s_{j+1}-1}`, `\prod_j c(\lambda_j)`, `F_n`).

    No chain is pruned, so pruned chains appear with `F_n = 0`.

    EXAMPLES::

        >>> terms = path_formula_terms(3, 4)
        >>> sorted({c: sum(a * b * f for (cc, _), (a, b, f) in terms.items() if cc == c) for c, _ in terms}.items())
        [((4,), 1680), ((4, 2), 1488), ((4, 3), 144), ((4, 3, 2), 96)]
    """

    def chains(s):
        yield [s]
        for nxt in range(2, s[-1] if isinstance(s, list) else s):
            for rest in chains(nxt):
                yield [s] + rest

    def count(cells, q, strict, inner):
        """Assignments with the given polynomial on the innermost set, then outward."""
        poly = inner
        for lam, qj, st in zip(reversed(cells), reversed(q), reversed(strict)):
            for v in lam:
                new = [0] * (len(poly) + v)
                for k, c in enumerate(poly):
                    new[k] += c
                    new[k + v] += c
                poly = new
            size = len(poly) - 1
            poly = [c if min(k, size - k) <= qj - st else 0 for k, c in enumerate(poly)]
        return sum(poly)

    terms = {}
    for s in chains(m):
        d = len(s) - 1
        a = [s[j] - s[j + 1] for j in range(d)]
        q = [min(a[j], s[j + 1]) for j in range(d)]
        mult = math.prod(comb(s[j] - 1, s[j + 1] - 1) for j in range(d))
        for lams in itertools.product(*[list(_integer_partitions(x)) for x in a + [s[-1]]]):
            coef = math.prod(_partition_weight(lam) for lam in lams)
            base = [1]
            for v in lams[d]:
                new = [0] * (len(base) + v)
                for k, c in enumerate(base):
                    new[k] += c
                    new[k + v] += c
                base = new
            f = {0: 1}
            for _ in range(n):
                g = {}
                for mask, val in f.items():
                    strict = [0 if mask >> j & 1 else 1 for j in range(d)]
                    w = count(lams[:d], q, strict, base)
                    g[mask] = g.get(mask, 0) + val * w
                    for j in range(d):
                        if mask >> j & 1:
                            continue
                        own = [0] * (s[j] + 1)
                        own[s[j + 1]] += 1
                        own[a[j]] += 1
                        w = count(lams[:j], q[:j], strict[:j], own)
                        g[mask | 1 << j] = g.get(mask | 1 << j, 0) + val * w
                f = g
            terms[tuple(s), tuple(map(tuple, lams))] = (mult, coef, f.get((1 << d) - 1, 0))
    return terms


def complete_cost(m):
    r"""
    Return `C_min(m) = l + 2 - 2^{l+1}/m`, the minimum cost of a binary tree with `m` leaves, `l = \lfloor\log_2 m\rfloor`.

    EXAMPLES::

        >>> [complete_cost(m) for m in (1, 2, 3, 5, 8)]
        [Fraction(0, 1), Fraction(1, 1), Fraction(5, 3), Fraction(12, 5), Fraction(3, 1)]
    """
    if m == 1:
        return Fraction(0)
    l = m.bit_length() - 1
    return Fraction(l + 2) - Fraction(2 ** (l + 1), m)


def complete_redundancy_sup():
    r"""
    Return `\gamma = 2 - 1/\ln 2 - \log(2\ln 2)`, the supremum of `C_min(m) - \log_2 m`.

    EXAMPLES::

        >>> round(complete_redundancy_sup(), 6)
        0.086071
    """
    return 2 - 1 / math.log(2) - math.log2(2 * math.log(2))


def distinct_probability(n, m):
    r"""
    Return the probability that `m` independent uniform words of length `n` are distinct.

    EXAMPLES::

        >>> distinct_probability(2, 2)
        Fraction(3, 4)
        >>> distinct_probability(3, 9)
        Fraction(0, 1)
    """
    p = Fraction(1)
    for i in range(m):
        p *= Fraction(2**n - i, 2**n)
    return p


def quality_le1_probability(n, m):
    r"""
    Return `p_{n,m}`, the probability that a matrix of `\mathcal A_{n,m}` has
    quality at most 1 (the monograph's lemma on quality, `m \ge 3`).

    EXAMPLES::

        >>> quality_le1_probability(3, 4)
        Fraction(4, 35)
    """
    num = (m + 1) ** n - sum((-1) ** i * (i - 1) * comb(m, i) * (m - i + 1) ** n for i in range(2, m + 1))
    den = 1
    for i in range(m):
        den *= 2**n - i
    return Fraction(2**n * num, den)


# ---------------------------------------------------------------- one row on s columns


def balanced_probability(s):
    r"""
    Return `\beta_s`, the probability that a uniform row on `s` columns has
    quality `\lfloor s/2\rfloor`.

    EXAMPLES::

        >>> [balanced_probability(s) for s in (2, 3, 4, 5, 6)]
        [Fraction(1, 2), Fraction(3, 4), Fraction(3, 8), Fraction(5, 8), Fraction(5, 16)]
        >>> all(balanced_probability(s) >= 1 / math.sqrt(2 * s) for s in range(2, 200))
        True
    """
    return 1 - fail_probability(s, s // 2)


def fail_probability(s, k):
    r"""
    Return `f_k(s)`, the probability that a uniform row on `s` columns has quality
    less than `k`, for `1 \le k \le \lfloor s/2\rfloor`.

    EXAMPLES::

        >>> fail_probability(4, 2), fail_probability(4, 1)
        (Fraction(5, 8), Fraction(1, 8))

    The second value is the probability that the row is constant::

        >>> fail_probability(6, 3) == 1 - balanced_probability(6)
        True
    """
    if not 1 <= k <= s // 2:
        raise ValueError("need 1 <= k <= s//2")
    return Fraction(2 * sum(comb(s, j) for j in range(k)), 2**s)


def theorem1_excess_bound(n, m):
    r"""
    Return the bound of Theorem 1 on `t_{n,m}(G) - C(m)`:

    .. MATH::

        \Bigl(\frac{m+1}2 - \frac1m - C(m)\Bigr)\frac{\sum_{s=4}^m \binom ms (1-\beta_s)^n}{P(D)} .

    EXAMPLES:

    For `m = 4` the bound is close to the exact excess `p_{n,4}/4`::

        >>> n = 10
        >>> exact = quality_le1_probability(n, 4) / 4
        >>> bound = theorem1_excess_bound(n, 4)
        >>> exact <= bound, float(bound / exact) < 1.04
        (True, True)
        >>> theorem1_excess_bound(10, 3)
        Fraction(0, 1)
    """
    cmax = Fraction(m + 1, 2) - Fraction(1, m)
    fail = sum(comb(m, s) * (1 - balanced_probability(s)) ** n for s in range(4, m + 1))
    return (cmax - complete_cost(m)) * fail / distinct_probability(n, m)


def _h(x):
    if x <= 0 or x >= 1:
        return 0.0
    return -x * math.log2(x) - (1 - x) * math.log2(1 - x)


def crt_combine(line):
    r"""
    Return ``(n, m, T)`` from one ``formula`` line of the engine ``gradient_bound``: ``n,m,a,b,p1:r1,...,pk:rk``.

    The residues modulo all primes but the last are combined by Chinese remainders; the last prime is a check of
    the arithmetic. ``T = (2^n)_m C_avg(n,m;G)`` must satisfy ``(2^n)_m <= T <= (m-1)(2^n)_m < modulus``. Every
    check raises ``ValueError`` (not ``assert``, which ``python -O`` removes).

    EXAMPLES::

        >>> crt_combine("3,4,4,14,4611686018427387847:3408,4611686018427387817:3408")
        (3, 4, 3408)
        >>> crt_combine("3,4,4,14,4611686018427387847:3408,4611686018427387817:3409")
        Traceback (most recent call last):
        ...
        ValueError: spare prime disagrees at n=3, m=4
    """
    fields = line.strip().split(",")
    if len(fields) < 6:
        raise ValueError(f"need n,m,a,b and at least two residues: {line!r}")
    try:
        n, m = int(fields[0]), int(fields[1])
        pairs = []
        for x in fields[4:]:
            p_, r_ = x.split(":")
            pairs.append((int(p_), int(r_)))
    except ValueError as e:
        raise ValueError(f"malformed engine line {line!r}") from e
    if not (n >= 1 and 2 <= m <= 2**n):
        raise ValueError(f"cell out of range: n={n}, m={m}")
    primes = [q for q, _ in pairs]
    for i, (q, r) in enumerate(pairs):
        if q < 2 or not 0 <= r < q:
            raise ValueError(f"bad residue {r} mod {q}")
        for q2 in primes[:i]:
            if math.gcd(q, q2) != 1:
                raise ValueError(f"moduli {q2} and {q} are not coprime")
    value, modulus = 0, 1
    for prime, residue in pairs[:-1]:
        value += modulus * (((residue - value) * pow(modulus, -1, prime)) % prime)
        modulus *= prime
    if value % pairs[-1][0] != pairs[-1][1]:
        raise ValueError(f"spare prime disagrees at n={n}, m={m}")
    tables = 1
    for i in range(m):
        tables *= 2**n - i
    if not tables <= value <= (m - 1) * tables < modulus:
        raise ValueError(f"reconstruction out of range at n={n}, m={m}")
    return n, m, value
