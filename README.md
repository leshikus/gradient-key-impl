# gradient-key-impl

Code, tests and data of the article *The Average Cost of Gradient Search Trees on Random Binary Words* (private repository
`leshikus/gradient-key`, checked out next to this one), and its supplement
[Supplementary exact results](docs/supplementary-exact-results.md): the path formula, dense and near-dense tables and the
exact computations, with proofs and the map to the Lean formalization. MIT licence.
The code was moved here from `leshikus/keytrees`; the history is there.

- `src/cpp/`: engines in C++23. `gradient_bound`: the path formula modulo 62-bit primes (`formula`; `formula-all` gives
  every `n <= nmax` in one parallel pass) and brute force (`exact`); `gradient_complement`: enumeration of the missing
  words (the reduction to the sets that contain the word `0`, by complementing rows, is Lemma S4.4 of the supplement, proved
  also in its header and in `Section3/Translation.lean` of gradient-key-lean); `gradient_enum`: an independent enumeration of all `n x m` matrices.
- `src/python/gradient_key/`: the Python path formula, brute force and Chinese remainders (`gradient_bound.py`) and the
  exact formulas for small `m` (`small_formulas.py`), with doctests.
- `scripts/`: regenerate the data (`gradient_bound_data.py`, `small_formulas_data.py`, `complement_data.py`) and
  `constants.tex`; `check_uniform_recursion.py` checks the per-table inequality of Section 3 on small tables.
- `tests/`: checks of the numbers in the article. `data/`: the data behind the computations (`SHA256SUMS` for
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
| Exact formulas for `m <= 13` (Proposition 4.1, Corollary 4.2; supplement, Section 4) | `small_formulas.py`, `data/small/formula_m*.json`, `formulas.md` | fit checked on 6 to 8 extra `n` per `m`; `m = 4` also from the ordered tuples of row types; `tests/test_small_formulas.py` |
| Exact values of `C_avg(n,m;G)`, all `m` for `n <= 6` (supplement: path formula, Proposition S2.2; Propositions S3.1, S3.2) | `gradient_bound formula` (Chinese remainders with a spare prime as a check, range check `(2^n)_m <= T <= (m-1)(2^n)_m`), `gradient_complement`, `data/gradient-bound/exact_formula.csv`, `exact_complement.csv`, `data/small/exact_values.md`, `fixed_n.csv` | brute force on all 48 pairs of `exact.csv`; Python path formula on small pairs; the two engines agree where both run |
| Theorem 3.4 (uniform bounds) | proof; no computation | `scripts/check_uniform_recursion.py` |

Notation as in the article: `C(K)` cost of a tree, `C_min(m)` minimum cost, `C_avg(n,m;G)` average cost,
`X_avg = C_avg - C_min` average excess. Older files and the history use `t_{n,m}(G)` for `C_avg` and `C(m)` for `C_min`.

The interval-arithmetic constants, the table `t^+` and the analytic working notes of earlier versions of the article
were removed from this repository; they are in its history (commit `417c2c1` and before).

Toolchain used for the data: x86_64, GCC 15.2.0 / Clang, glibc 2.43, CMake >= 3.28, Python 3.14.4.
