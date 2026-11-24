#!/usr/bin/env python3
"""Regenerate the exact values of the gradient-key article in data/gradient-bound/ and its constants.tex.

    .venv/bin/python scripts/gradient_bound_data.py exact <threads>   # exact.csv, exact_formula.csv
    .venv/bin/python scripts/gradient_bound_data.py tex               # constants.tex for article.tex

Every value is exact; nothing is sampled.
"""
# SPDX-License-Identifier: MIT
from __future__ import annotations

import csv
import math
import os
import subprocess
import sys
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src" / "python"))

from gradient_key.gradient_bound import crt_combine  # noqa: E402

DATA = Path(__file__).resolve().parents[1] / "data" / "gradient-bound"


ENGINE = Path(__file__).resolve().parents[1] / "build" / "cpp" / "gradient_bound"
TUPLE_CAP = 10**9


def partitions_table(size: int) -> list[int]:
    p = [1] + [0] * size
    for k in range(1, size + 1):
        for i in range(k, size + 1):
            p[i] += p[i - k]
    return p


def tuple_count(n: int, m: int) -> int:
    """Number of (chain, integer partitions per cell) pairs the engine visits."""
    p = partitions_table(m)

    @lru_cache(None)
    def go(j: int, s: int) -> int:
        total = p[s]
        for nxt in range(2, s):
            a, q, b = s - nxt, min(s - nxt, nxt), n - j - 1
            if n - j > 0 and q * (n - j) >= s - 1 and (b >= 40 or (a <= 2**b and nxt <= 2**b)):
                total += p[a] * go(j + 1, nxt)
        return total

    return go(0, m)


# Largest n of the path formula for 17 <= m <= 32 (every n >= ceil(log m) up to it).
FORMULA_TOPS = {17: 24, 18: 24, 19: 24, 20: 16, 21: 14, 22: 13, 23: 12, 24: 12, 25: 12, 26: 12, 27: 12,
                28: 10, 29: 9, 30: 9, 31: 8, 32: 7}


def formula_grid() -> list[tuple[int, int]]:
    """The cells of exact_formula.csv, cheapest first."""
    cells = set()
    for m in range(2, 33):
        lo = (m - 1).bit_length()
        hi = 24 if m <= 16 else math.ceil(2 * math.log2(m))
        for n in range(max(lo, 1), hi + 1):
            if tuple_count(n, m) <= TUPLE_CAP or (n, m) == (7, 32):
                cells.add((n, m))
    for m in range(4, 13):  # the range of the non-asymptotic form of the fixed-m theorem
        cells.add((math.isqrt(2 * m**3 - 1) + 1, m))  # ceil(sqrt(2) m^(3/2)), in integers
    for n in range(4, 7):  # Result (2) of the article: every m > 12 for n <= 6; closed forms give m >= 2^n - n - 2
        for m in range(13, 2**n - n - 2):
            cells.add((n, m))
    for m, last in FORMULA_TOPS.items():
        cells.update((n, m) for n in range((m - 1).bit_length(), last + 1))
    return sorted(cells, key=lambda c: (tuple_count(*c) * c[0], c))


def combine(line: str) -> tuple[int, int, Fraction]:
    """Chinese remainders for one engine line, with the spare prime as a check (strict: raises ValueError)."""
    n, m, value = crt_combine(line)
    tables = 1
    for i in range(m):
        tables *= 2**n - i
    return n, m, Fraction(value, tables)


def exact(threads: str) -> None:
    DATA.mkdir(parents=True, exist_ok=True)
    run = lambda *a: subprocess.run([str(ENGINE), *map(str, a)], capture_output=True, text=True, check=True).stdout
    path = DATA / "exact.csv"
    if not path.exists():
        with open(path, "w") as f:
            f.write("n,m,numerator,denominator\n")
            for n, top in ((1, 2), (2, 4), (3, 8), (4, 16), (5, 12), (6, 8), (7, 5)):
                for m in range(2, top + 1):
                    f.write(run("exact", n, m))
    path = DATA / "exact_formula.csv"
    done = set()
    if path.exists():
        done = {(int(r["n"]), int(r["m"])) for r in csv.DictReader(open(path))}
    else:
        path.write_text("n,m,numerator,denominator\n")
    for n, m in formula_grid():
        if (n, m) in done:
            continue
        _, _, value = combine(run("formula", n, m, threads))
        with open(path, "a") as f:
            f.write(f"{n},{m},{value.numerator},{value.denominator}\n")


def exact_value(x) -> Fraction:
    """An exact rational from a Fraction, an int or a decimal string."""
    if isinstance(x, float):
        raise TypeError("a float may already be rounded below the bound; pass an exact value")
    return Fraction(x)


def up(v, digits: int) -> str:
    """The least decimal with ``digits`` places that is >= v, for an exact v (see :func:`exact_value`).

        >>> up(Fraction(10000000000005, 10**13), 3), up("1.000", 3), up(Fraction(-1, 3), 2)
        ('1.001', '1.000', '-0.33')
    """
    q = math.ceil(exact_value(v) * 10**digits)
    sign = "-" if q < 0 else ""
    s = str(abs(q)).rjust(digits + 1, "0")
    return f"{sign}{s[:-digits]}.{s[-digits:]}" if digits else f"{sign}{s}"


def log2_lower(m: int) -> Fraction:
    """An exact lower bound of log2 m (exact for powers of two), from mpmath interval arithmetic."""
    if m & (m - 1) == 0:
        return Fraction(m.bit_length() - 1)
    from mpmath import iv, libmp

    iv.prec = 120
    return Fraction(*libmp.to_rational((iv.log(iv.mpf(m)) / iv.log(2))._mpi_[0]))


def tex() -> None:
    art = Path(os.environ.get("ARTICLE_DIR", Path(__file__).resolve().parents[1].parent / "gradient-key")) 
    lines = ["% Generated by scripts/gradient_bound_data.py tex; do not edit."]
    t = {}
    for r in csv.DictReader(open(DATA / "exact_formula.csv")):
        t[int(r["n"]), int(r["m"])] = Fraction(int(r["numerator"]), int(r["denominator"]))
    red = {k: v - log2_lower(k[1]) for k, v in t.items()}  # exact upper bounds of t - log m
    worst = max(red, key=red.get)
    lines.append(rf"\newcommand{{\exactcells}}{{{len(t)}}}")
    lines.append(rf"\newcommand{{\exactmaxred}}{{{up(red[worst], 4)}}}")
    lines.append(rf"\newcommand{{\exactmaxat}}{{({worst[0]},{worst[1]})}}")
    (art / "constants.tex").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    if sys.argv[1:] == ["tex"]:
        tex()
    elif sys.argv[1:2] == ["exact"] and len(sys.argv) == 3:
        exact(sys.argv[2])
    else:
        print(__doc__)
        sys.exit(2)
