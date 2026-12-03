# Segre–Polytope Quadratic Upper Bounds for $2 \times 2 \times n$ Nash Equilibria and Formal Bounds for $2 \times 2 \times 4$

**Author:** Ivan Besevic (`ESIEE-IT, Pontoise, France`, ORCID [`0009-0004-4124-1465`](https://orcid.org/0009-0004-4124-1465))

This repository contains the complete paper, **Lean 4.36.0** formal verification library (`zero sorry`, `zero native_decide`), exact symbolic + 260-digit Python certifier, and standalone zero-dependency Rust certifier establishing four main results on the maximal number $\mu(d_1, d_2, n)$ of regular Nash equilibria in generic three-player normal-form games:

1. **Breaking the Cubic Barrier for All $2 \times 2 \times n$ Games ($n \ge 5$):**
   $$\mu(2, 2, n) \le \left\lfloor \frac{11n^2 - 5n}{4} \right\rfloor \qquad (\text{rounded down to the nearest odd integer})$$
   (first improving Vidūnas's $\Theta(n^3)$ bound $V(2,2,n) = (n^3+6n^2+8n)/3$ and the cubic subgame bound $(n^3+14n)/3$ down to $3n^2 - 2n$ via convex geometry alone, then to $2.75\,n^2 - 1.25\,n$ via the Hyperbolic-Paraboloid Ray Theorem).
2. **Universal Segre–McMullen Exponent Drop for $d_1 \times d_2 \times n$:**
   Lifting Player 2's $n$ payoff matrices to points $p_1,\dots,p_n \in \mathbb{R}^{d_1 d_2}$ maps active supports to exposed faces of a simplicial $(d_1 d_2)$-polytope $Q = \mathrm{conv}(p_1,\dots,p_n)$, yielding $\mu(d_1, d_2, n) = O(n^{\lfloor d_1 d_2 / 2 \rfloor})$ — strictly dropping Vidūnas's exponent $\Theta(n^{d_1+d_2-1})$ on every $2 \times d \times n$ ($d \ge 2$) and on $3 \times 3 \times n$, with explicit cyclic-polytope bounds $f_3(C_6(n)) = n(n^2 - 8n + 17)/2$ and $f_4(C_9(n)) = (n^4 - 20n^3 + 165n^2 - 650n + 1008)/4$.
3. **Hyperbolic-Paraboloid Ray Theorem ($\max n_{(2,2,3)}(2,2,4) = 7$, Sharp):**
   Five-line linear-algebraic proof over $\mathbb{R}$ showing that any generic $2 \times 2 \times 4$ game has at most $7$ active triple-indifference points ($< 2\binom{4}{3} = 8$), paired with an explicit full $2 \times 2 \times 4$ integer game $G_{\mathrm{ray7}}$ formally certified in Lean 4 (`RaySharpness7.lean`) to realize all **$7$ strictly regular $(2,2,3)$ Nash equilibria**.
4. **Sharp Narrowing $29 \le \mu(2, 2, 4) \le 33$ and Cascade Corollaries ($\mu(2,2,5) \le 57$, $\mu(2,2,6) \le 91$):**
   - **Lower bound $\ge 29$:** explicit small-integer game $G_{29}$ ($\max|\text{entry}| = 39$), all $29$ strictly regular equilibria in exact quadratic radicals $\mathbb{Q}(\sqrt{D})$, exact Shapley index sum $+1$ ($15$ positive, $14$ negative).
   - **Upper bound $\le 33$:** pure-kernel Lean 4 `decide` certificate over all $24^4 \cdot 2^{16} = 21{,}743{,}271{,}936$ generic $2 \times 2 \times 4$ sign patterns modulo $S_4 \times D_4$.

---

## Comparison with Prior Upper Bounds

| $n$ | Vidūnas $V(2,2,n)$ | Prior (`nash-exact-223`) | Polytope $3n^2-2n$ (odd) | Unified $\lfloor(11n^2-5n)/4\rfloor$ (odd) | Best Bound (This Paper) |
|---:|---:|---:|---:|---:|---:|
| 3 | 35 | 17 (exact) | — | — | 17 (exact) |
| 4 | 64 | 35 | — | — | **33** ($\ge 29$) |
| 5 | 105 | 63 | 65 | 61 | **57** |
| 6 | 160 | 99 | 95 | 91 | **91** |
| 7 | 231 | 147 | 133 | 125 | **125** |
| 8 | 320 | 207 | 175 | 165 | **165** |
| 10 | 560 | 379 | 279 | 261 | **261** |
| 20 | 3520 | 2759 | 1159 | 1075 | **1075** |

---

## Repository Structure

- `paper/nash_22n_quadratic.tex` & `paper/nash_22n_quadratic.pdf` — Complete AMS LaTeX paper.
- `lean/Nash22n/` — Formal Lean 4.36.0 proofs (`zero sorry`, `zero native_decide`):
  - `Game224.lean` — First-principles $2 \times 2 \times 4$ game definitions, quasi-strict regularity, exact support Jacobian $\det(-J)$, and $G_{29}$.
  - `PolytopeBounds.lean` — 4D Euler–Simplicial bound, quadratic bounds $3n^2-2n$ and $\lfloor(11n^2-5n)/4\rfloor$, cyclic-polytope inequalities for $2\times 3\times n$ and $3\times 3\times n$, Hyperbolic-Paraboloid Ray Theorem over $\mathbb{R}$, Strictly-Monotone 1D Upper-Envelope Lemma, and cascade bounds $\mu(2,2,5) \le 57$, $\mu(2,2,6) \le 91$.
  - `LowerBound29.lean` — First-principles proof of `G29_has_29_regular_nash_equilibria` and `G29_shapley_index_signs` ($15$ positive, $14$ negative).
  - `RaySharpness7.lean` — First-principles proof of `G_ray7_has_7_regular_223_equilibria`, establishing exact game-theoretic sharpness $\max n_{(2,2,3)}(2,2,4) = 7$.
  - `UpperBound224.lean` — Pure-kernel `decide` proof of `all_13824_ords_pruned_or_in_76`, `all_76_orbits_le_34`, and `upper_bound_224_33` covering all $21{,}743{,}271{,}936$ sign patterns.
- `verify_260digits.py` & `exact29_data.json` — Independent exact `SymPy` + 260-digit `mpmath` certifier for $G_{29}$.
- `src/main.rs` & `Cargo.toml` — Standalone zero-dependency Rust certifier checking $G_{29}$ across all 135 supports, all 21.7B sign patterns ($0.005\,\mathrm{s}$), and the 7-triple-point Ray sharpness witness.

---

## Independent Verification

### 1. Lean 4.36.0 Formal Proof
```bash
cd lean
lake exe cache get
lake build Nash22n
```
Scope note: Connecting the formally certified combinatorial and geometric theorems to an arbitrary generic game cites four classical external theorems: Wilson's oddness theorem (1971), Shapley's index sum $+1$ on $2\times 2\times 2$ subgames (1974), McKelvey–McLennan's mixed-volume bounds (1997), and McMullen's Upper Bound Theorem (1970, used only for $D \ge 6$; in $D = 4$ the proof is self-contained via Euler's formula).

### 2. Standalone Rust Certifier (`~0.005s`)
```bash
cargo run --release
```

### 3. Exact Symbolic + 260-Digit Python Certifier
```bash
python3 verify_260digits.py
```

---

## Companion Preprints
- `nash-exact-45` ($\mu(2,2,2,2) = 45$): [doi:10.5281/zenodo.24729824](https://doi.org/10.5281/zenodo.24729824)
- `nash-exact-223` ($\mu(2,2,3) = 17$): [doi:10.5281/zenodo.24763823](https://doi.org/10.5281/zenodo.24763823)
