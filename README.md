# gradient-key-impl

Code, tests and data of the article *The gradient key on random tables* (private repository `leshikus/gradient-key`, checked out next to this one). MIT licence.
The code was moved here from `leshikus/keytrees`; the history is there.

- `src/cpp/`: engines in C++23. `gradient_bound`: the path formula modulo 62-bit primes (`formula`; `formula-all` gives
  every `n <= nmax` in one parallel pass) and brute force (`exact`); `gradient_complement`: enumeration of the missing
  words; `gradient_enum`: an independent enumeration of all `n x m` matrices.
- `src/python/gradient_key/`: the Python path formula, brute force and Chinese remainders (`gradient_bound.py`) and the
  exact formulas for small `m` (`small_formulas.py`), with doctests.
- `scripts/`: regenerate the data (`gradient_bound_data.py`, `small_formulas_data.py`, `complement_data.py`) and
  `constants.tex`; `check_uniform_recursion.py` checks the per-table inequality of Section 4 on small tables.
- `tests/`: checks of the numbers in the article. `data/`: the data behind every table (`SHA256SUMS` for
  `data/gradient-bound/`).

```sh
python3 -m venv .venv && .venv/bin/pip install -r requirements.txt -e '.[dev]'
cmake -S src/cpp -B build/cpp -G Ninja -DCMAKE_CXX_COMPILER=clang++ && cmake --build build/cpp
.venv/bin/python -m pytest -q
```

Generated TeX goes to `$ARTICLE_DIR` (default `../gradient-key`). `requirements.txt` pins the Python versions used.

## What the article rests on

Every value is exact; nothing is estimated by sampling.

| Article | Code and data | Checks |
|---|---|---|
| Exact formulas for `m <= 13` (Proposition 3.3, Table 1) | `small_formulas.py`, `data/small/formula_m*.json`, `formulas.md` | fit checked on 6 to 8 extra `n` per `m`; `m = 4` also from the ordered tuples of row types; `tests/test_small_formulas.py` |
| Exact values, all `m` for `n <= 6` (Propositions 3.2, 3.5, 3.6; Table 2) | `gradient_bound formula` (Chinese remainders with a spare prime as a check, range check `N <= T <= (m-1)N`), `gradient_complement`, `data/gradient-bound/exact_formula.csv`, `exact_complement.csv`, `data/small/exact_values.md`, `fixed_n.csv` | brute force on all 48 pairs of `exact.csv`; Python path formula on small pairs; the two engines agree where both run |
| Theorem 4.4 (uniform bound) | proof; no computation | `scripts/check_uniform_recursion.py` |

The interval-arithmetic constants, the table `t^+` and the analytic working notes of earlier versions of the article
were removed from this repository; they are in its history (commit `417c2c1` and before).

Toolchain used for the data: x86_64, GCC 15.2.0 / Clang, glibc 2.43, CMake >= 3.28, Python 3.14.4.
