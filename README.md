# Ultraproduct Clopenness and the Second-Order Quantifier-Alternation Hierarchy (MathOverflow 496557)

This repository contains a self-contained Lean 4 resolution in ZFC of both questions from [MathOverflow question 496557](https://mathoverflow.net/questions/496557) (posed by Noah Schweber on June 22, 2025; edited August 21, 2025), together with the companion 18-page AMS paper in [`paper/mathoverflow_496557.pdf`](paper/mathoverflow_496557.pdf) ([LaTeX source](paper/mathoverflow_496557.tex)).

## Mathematical summary

For a sequence $\mathfrak{A} = (A_i)_{i \in \mathbb{N}}$ of nonempty structures in a first-order language $L$, call a sentence $\varphi$ of full finitary second-order logic (with standard Henkin-free semantics) *$\mathfrak{L}$-clopen* with respect to $\mathfrak{A}$ if its ultraproduct truth set $\{u \in \beta\mathbb{N} : \prod_u A_i \models \varphi\}$ is clopen in the Stone-Cech compactification $\beta\mathbb{N}$, and *nonprincipally $\mathfrak{L}$-clopen* if its restriction to the nonprincipal ultrafilters $\beta\mathbb{N} \setminus \mathbb{N}$ is clopen in the subspace topology. MathOverflow question 496557 asks whether for every $n \in \mathbb{N}$ there exists a sequence $\mathfrak{A}$ for which every $\Sigma^1_n$ sentence is $\mathfrak{L}$-clopen while some $\Sigma^1_{n+1}$ sentence is not, and whether the same holds on $\beta\mathbb{N} \setminus \mathbb{N}$.

Over five Mathlib imports (`Mathlib.ModelTheory.Ultraproducts`, `Mathlib.SetTheory.Cardinal.Finite`, `Mathlib.Topology.Compactification.StoneCech`, `Mathlib.ModelTheory.Skolem`, and `Mathlib.SetTheory.Cardinal.Regular`), we prove:

1. **Affirmative simultaneous separation across all languages and levels** (`Mathoverflow496557.mathoverflow_496557_simultaneous_every_language`, `Mathoverflow496557.mathoverflow_496557`, `Mathoverflow496557.mathoverflow_496557_nonprincipal`): For every first-order language $L$ and every $n \in \mathbb{N}$, a single sequence $\mathfrak{B} = (B_i)_{i \in \mathbb{N}}$ of nonempty $L$-structures makes every sentence in the Boolean closure of generalized $\Sigma^1_n$ simultaneously $\mathfrak{L}$-clopen on $\beta\mathbb{N}$ and nonprincipally $\mathfrak{L}$-clopen on $\beta\mathbb{N} \setminus \mathbb{N}$, while admitting a strict prenex positive-arity pure-equality $\Sigma^1_{n+1}$ sentence with closed non-open truth sets on both spaces and a strict prenex positive-arity pure-equality $\Pi^1_{n+1}$ sentence with open non-closed truth sets on both spaces.
2. **All-level principal vs. nonprincipal separation and baselines** (`Mathoverflow496557.principal_vs_nonprincipal_all_levels`, `Mathoverflow496557.firstOrder_isLClopen`, `Mathoverflow496557.subsingleton_isLClopen`, `Mathoverflow496557.finiteLinearOrder_wellOrder_separation`): For every $L$ and every $n \in \mathbb{N}$, an unpartitioned sequence separates $\Sigma^1_n$ from $\Sigma^1_{n+1}$ on $\beta\mathbb{N}$ while rendering every full second-order sentence nonprincipally $\mathfrak{L}$-clopen on $\beta\mathbb{N} \setminus \mathbb{N}$, generalizing the finite linear-order well-ordering separation at $n = 0$.
3. **Factor-cardinality phase transitions** (`Mathoverflow496557.countable_witness_rank_one`, `Mathoverflow496557.finite_factors_collapse`, `Mathoverflow496557.countable_factors_collapse`, `Mathoverflow496557.continuum_pure_set_collapse_nonprincipal`): On $\beta\mathbb{N}$, finite factors separate $n = 0$ and collapse to eventually bounded size and full second-order Los transfer at $n = 1$; countable factors separate $n = 1$ and collapse to eventually bounded finite size and full second-order Los transfer at $n = 2$ (so every $n \ge 2$ requires infinitely many uncountable factors). On $\beta\mathbb{N} \setminus \mathbb{N}$, pure-set sequences with $|A_i| \le 2^{\aleph_0}$ collapse unconditionally in ZFC at $n = 1$.

## Repository layout

- `Mathoverflow496557.lean` (8,709 lines): Self-contained Lean 4 formalization (namespace `Mathoverflow496557`: 26 tactic-free public definitions, 11 exported theorems, 421 private declarations) over five Mathlib imports, using only `propext`, `Classical.choice`, and `Quot.sound`.
- `Challenge.lean` (327 lines), `Solution.lean` (3 lines), `comparator.json`: Challenge/solution interface verifying all eleven exported theorems via [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/mathoverflow_496557.tex`, `paper/mathoverflow_496557.pdf`: Companion 18-page AMS paper aligned with `Mathoverflow496557.lean`.
- `formalization.yaml`: Palomar `v0.4` formalization manifest.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Lean `v4.35.0-rc2` and Mathlib configuration.

## Building and verifying

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and license

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the [Apache License 2.0](LICENSE).
