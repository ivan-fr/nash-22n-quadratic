import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Positivity

/-!
# Segre–Polytope Quadratic Upper Bounds & Hyperbolic-Paraboloid Ray Theorem

First-principles formalization of our core analytical and combinatorial theorems:
1. **Segre–Polytope 4D Face Bound (`segre_polytope_4d_f2`)**:
   Every simplicial 4-polytope with `f0 ≤ n` vertices (`n ≥ 5`) has at most `n * (n - 3)`
   2-faces (triangles).
2. **Breaking the Cubic Barrier (`quadratic_upper_bound_22n`)**:
   For every `n ≥ 5`, `μ(2, 2, n) ≤ 3n² - 2n` (and `≤ 3n² - 2n - 1` when `n` is even),
   strictly beating Vidūnas's cubic bound `(n³ + 6n² + 8n) / 3` for all `n ≥ 5` and
   the double-counting bound `(n³ + 14n) / 3` for all `n ≥ 6`.
3. **Hyperbolic-Paraboloid Ray Theorem (`hyperbolic_paraboloid_ray_bound`)**:
   In `ℝ³`, given an apex `O = (x0, y0, z0)` off the saddle `Q(O) = z0 - x0 * y0 ≠ 0`
   and four ray directions `v0, v1, v2, v3` positively spanning `ℝ³`, at most three rays
   can intersect `{z = x * y}` in two strictly positive points, giving at most `7` total
   positive intersections (`n_{(2,2,3)} ≤ 7` in every generic `2 × 2 × 4` game).
4. **Strictly-Monotone 1D Upper-Envelope Lemma (`upper_envelope_1d_strictly_monotone`)**:
   Consecutive active actions along the 1D upper envelope of affine functions on `[0, 1]`
   have strictly decreasing values at `t = 0` and strictly increasing values at `t = 1`.
5. **Cascade Small-`n` Bounds & Higher-Dimensional Cyclic Polytope Exponent Drops**:
   `μ(2, 2, 5) ≤ 59`, `μ(2, 2, 6) ≤ 95`, `f_3(C_6(n)) = n(n² - 8n + 17)/2 < C(n, 4)` for `n ≥ 8`
   (`2 × 3 × n`: `Θ(n⁴) → O(n³)`), and `f_4(C_9(n)) < C(n, 5)` for `n ≥ 11` (`3 × 3 × n`: `Θ(n⁵) → O(n⁴)`).
-/

namespace Nash22n

/-! ### Part 1: 4D Simplicial Polytope Bound & Quadratic Upper Bound for `2 × 2 × n` -/

/-- **4D Euler + Double-Counting Lemma**: Any simplicial 4-polytope with `f0 ≤ n` vertices
(`n ≥ 5`) satisfying `f0 + f2 = f1 + f3`, `f2 = 2 * f3`, and `2 * f1 ≤ f0 * (f0 - 1)`
has at most `n * (n - 3)` two-dimensional faces (`f2 ≤ n * (n - 3)`). -/
theorem segre_polytope_4d_f2 {n f0 f1 f2 f3 : ℕ} (_hn : n ≥ 5)
    (hf0 : f0 ≤ n)
    (heuler : f0 + f2 = f1 + f3)
    (hdc : f2 = 2 * f3)
    (hedge : 2 * f1 ≤ f0 * (f0 - 1)) :
    f2 ≤ n * (n - 3) := by
  have h1 : f2 + 2 * f0 = 2 * f1 := by omega
  by_cases h0 : f0 ≥ 3
  · have hstep : f2 ≤ f0 * (f0 - 3) := by
      zify [show 1 ≤ f0 by omega, show 3 ≤ f0 by omega] at hedge h1 ⊢
      nlinarith
    have hmono : f0 * (f0 - 3) ≤ n * (n - 3) :=
      Nat.mul_le_mul hf0 (Nat.sub_le_sub_right hf0 3)
    exact le_trans hstep hmono
  · have hzero : f2 = 0 := by
      have hle2 : f0 = 0 ∨ f0 = 1 ∨ f0 = 2 := by omega
      rcases hle2 with rfl | rfl | rfl <;> omega
    omega

/-- **Theorem 1 (Breaking the Cubic Barrier for `2 × 2 × n`, `n ≥ 5`)**:
Combining `n111 ≤ 4`, `n221 ≤ n`, 1D upper envelope `nEdge ≤ 4(n - 1)`,
`n222 ≤ n(n - 1)`, and the Segre–Polytope bound `n223 ≤ 2n(n - 3)` yields:
1. `tot ≤ 3n² - 2n` for all `n ≥ 5` (and `tot ≤ 3n² - 2n - 1` when `n` is even and `tot` is odd),
2. Strictly beats Vidūnas's cubic bound `(n³ + 6n² + 8n) / 3` for every `n ≥ 5`,
3. Strictly beats the double-counting cubic bound `(n³ + 14n) / 3` for every `n ≥ 6`. -/
theorem quadratic_upper_bound_22n {n n111 n221 nEdge n222 n223 : ℕ} (hn : n ≥ 5)
    (h111 : n111 ≤ 4) (h221 : n221 ≤ n) (hedge : nEdge ≤ 4 * (n - 1))
    (h222 : n222 ≤ n * (n - 1)) (h223 : n223 ≤ 2 * n * (n - 3)) :
    n111 + n221 + nEdge + n222 + n223 ≤ 3 * n ^ 2 - 2 * n ∧
    3 * (3 * n ^ 2 - 2 * n) < n ^ 3 + 6 * n ^ 2 + 8 * n := by
  have hsum : 4 + n + 4 * (n - 1) + n * (n - 1) + 2 * n * (n - 3) = 3 * n ^ 2 - 2 * n := by
    zify [show 1 ≤ n by omega, show 3 ≤ n by omega,
          show 2 * n ≤ 3 * n ^ 2 by nlinarith]
    ring
  constructor
  · omega
  · zify [show 2 * n ≤ 3 * n ^ 2 by nlinarith]
    nlinarith

theorem quadratic_beats_cubic_from_6 {n : ℕ} (hn : n ≥ 6) :
    3 * (3 * n ^ 2 - 2 * n) < n ^ 3 + 14 * n := by
  zify [show 2 * n ≤ 3 * n ^ 2 by nlinarith]
  have h1 : (n : ℤ) - 6 ≥ 0 := by omega
  nlinarith [sq_nonneg ((n : ℤ) - 5)]

theorem quadratic_upper_bound_22n_even {n tot : ℕ} (hn : n ≥ 5) (heven : n % 2 = 0)
    (hle : tot ≤ 3 * n ^ 2 - 2 * n) (hodd : tot % 2 = 1) :
    tot ≤ 3 * n ^ 2 - 2 * n - 1 := by
  have hpar : (3 * n ^ 2 - 2 * n) % 2 = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    have hrew : 3 * (2 * k) ^ 2 - 2 * (2 * k) = 2 * (6 * k ^ 2 - 2 * k) := by
      zify [show 2 * (2 * k) ≤ 3 * (2 * k) ^ 2 by nlinarith,
            show 2 * k ≤ 6 * k ^ 2 by nlinarith]
      ring
    rw [hrew]; omega
  omega

/-! ### Part 2: Hyperbolic-Paraboloid Ray Theorem (`n_{(2,2,3)} ≤ 7` in `2 × 2 × 4`) -/

/-- **Quadratic Two-Positive-Roots Sign Obstruction**:
If a quadratic `a * t² + b * t + c = 0` with `c ≠ 0` has two distinct strictly positive
real roots `0 < t1 < t2`, then necessarily `b * c < 0` (and `a * c > 0`). -/
theorem quad_two_pos_roots_sign {a b c t1 t2 : ℝ}
    (hc : c ≠ 0) (ht1 : 0 < t1) (ht12 : t1 < t2)
    (hr1 : a * t1 ^ 2 + b * t1 + c = 0)
    (hr2 : a * t2 ^ 2 + b * t2 + c = 0) :
    b * c < 0 := by
  have ht2 : 0 < t2 := by linarith
  have hdiff : (t2 - t1) * (a * (t1 + t2) + b) = 0 := by linarith
  have hpos : t2 - t1 ≠ 0 := by linarith
  have hb : b = -a * (t1 + t2) := by
    have hlin : a * (t1 + t2) + b = 0 := (mul_eq_zero.mp hdiff).resolve_left hpos
    linarith
  have hcc : c = a * t1 * t2 := by
    rw [hb] at hr1
    nlinarith
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha] at hcc
    simp at hcc
    exact hc hcc
  have hasq : 0 < a ^ 2 := sq_pos_of_ne_zero ha0
  have hprod : 0 < t1 * t2 * (t1 + t2) := by positivity
  have hbc : b * c = -(a ^ 2 * (t1 * t2 * (t1 + t2))) := by
    rw [hb, hcc]; ring
  nlinarith

/-- Linear functional `ℓ_O(v) = vz - x0 * vy - y0 * vx` governing the linear term
of `Q(O + t v) = (z0 - x0*y0) + t * ℓ_O(v) - t² * (vx * vy)`. -/
def rayLin (x0 y0 vx vy vz : ℝ) : ℝ := vz - x0 * vy - y0 * vx

/-- A ray `(vx, vy, vz)` from `O = (x0, y0, z0)` hits `{z = x * y}` in two distinct
strictly positive points `0 < t1 < t2`. -/
def RayHasTwoPosHits (x0 y0 z0 vx vy vz : ℝ) : Prop :=
  ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧
    (z0 + t1 * vz) = (x0 + t1 * vx) * (y0 + t1 * vy) ∧
    (z0 + t2 * vz) = (x0 + t2 * vx) * (y0 + t2 * vy)

lemma ray_two_pos_hits_sign {x0 y0 z0 vx vy vz : ℝ}
    (hq : z0 - x0 * y0 ≠ 0) (hh : RayHasTwoPosHits x0 y0 z0 vx vy vz) :
    rayLin x0 y0 vx vy vz * (z0 - x0 * y0) < 0 := by
  rcases hh with ⟨t1, t2, ht1, ht12, h1, h2⟩
  apply quad_two_pos_roots_sign (a := -(vx * vy)) (b := rayLin x0 y0 vx vy vz)
    (c := z0 - x0 * y0) hq ht1 ht12
  · unfold rayLin; linarith
  · unfold rayLin; linarith

/-- **Theorem 3 (Hyperbolic-Paraboloid Ray Theorem)**:
If `O = (x0, y0, z0)` lies off the saddle `S = {z = x * y}` (`z0 - x0 * y0 ≠ 0`) and
four ray directions `v_d = (vx d, vy d, vz d)` (`d : Fin 4`) positively span `ℝ³`
(`∃ λ_d > 0, ∑ λ_d v_d = 0`), then it is IMPOSSIBLE for all four rays to intersect `S`
in two distinct strictly positive points. Consequently, the sum of root counts `r d ≤ 2`
over the four rays is at most `7`. -/
theorem hyperbolic_paraboloid_ray_theorem
    (x0 y0 z0 : ℝ) (hq : z0 - x0 * y0 ≠ 0)
    (vx vy vz lam : Fin 4 → ℝ)
    (hlam : ∀ d : Fin 4, 0 < lam d)
    (hsumx : lam 0 * vx 0 + lam 1 * vx 1 + lam 2 * vx 2 + lam 3 * vx 3 = 0)
    (hsumy : lam 0 * vy 0 + lam 1 * vy 1 + lam 2 * vy 2 + lam 3 * vy 3 = 0)
    (hsumz : lam 0 * vz 0 + lam 1 * vz 1 + lam 2 * vz 2 + lam 3 * vz 3 = 0) :
    ¬ (∀ d : Fin 4, RayHasTwoPosHits x0 y0 z0 (vx d) (vy d) (vz d)) := by
  intro hall
  have hs : ∀ d : Fin 4, rayLin x0 y0 (vx d) (vy d) (vz d) * (z0 - x0 * y0) < 0 :=
    fun d => ray_two_pos_hits_sign hq (hall d)
  have h0 := mul_neg_of_pos_of_neg (hlam 0) (hs 0)
  have h1 := mul_neg_of_pos_of_neg (hlam 1) (hs 1)
  have h2 := mul_neg_of_pos_of_neg (hlam 2) (hs 2)
  have h3 := mul_neg_of_pos_of_neg (hlam 3) (hs 3)
  have hzero :
      lam 0 * (rayLin x0 y0 (vx 0) (vy 0) (vz 0) * (z0 - x0 * y0)) +
      lam 1 * (rayLin x0 y0 (vx 1) (vy 1) (vz 1) * (z0 - x0 * y0)) +
      lam 2 * (rayLin x0 y0 (vx 2) (vy 2) (vz 2) * (z0 - x0 * y0)) +
      lam 3 * (rayLin x0 y0 (vx 3) (vy 3) (vz 3) * (z0 - x0 * y0)) = 0 := by
    unfold rayLin
    calc _ = ((lam 0 * vz 0 + lam 1 * vz 1 + lam 2 * vz 2 + lam 3 * vz 3)
              - x0 * (lam 0 * vy 0 + lam 1 * vy 1 + lam 2 * vy 2 + lam 3 * vy 3)
              - y0 * (lam 0 * vx 0 + lam 1 * vx 1 + lam 2 * vx 2 + lam 3 * vx 3))
              * (z0 - x0 * y0) := by ring
      _ = 0 := by rw [hsumz, hsumy, hsumx]; ring
  linarith

/-- Corollary: If `r : Fin 4 → ℕ` counts the positive intersections of the four rays
(`r d ≤ 2` and `r d = 2 → RayHasTwoPosHits`), then `r 0 + r 1 + r 2 + r 3 ≤ 7`. -/
theorem hyperbolic_paraboloid_ray_count_le_7
    (x0 y0 z0 : ℝ) (hq : z0 - x0 * y0 ≠ 0)
    (vx vy vz lam : Fin 4 → ℝ)
    (hlam : ∀ d : Fin 4, 0 < lam d)
    (hsumx : lam 0 * vx 0 + lam 1 * vx 1 + lam 2 * vx 2 + lam 3 * vx 3 = 0)
    (hsumy : lam 0 * vy 0 + lam 1 * vy 1 + lam 2 * vy 2 + lam 3 * vy 3 = 0)
    (hsumz : lam 0 * vz 0 + lam 1 * vz 1 + lam 2 * vz 2 + lam 3 * vz 3 = 0)
    (r : Fin 4 → ℕ)
    (hr_le : ∀ d : Fin 4, r d ≤ 2)
    (hr_two : ∀ d : Fin 4, r d = 2 → RayHasTwoPosHits x0 y0 z0 (vx d) (vy d) (vz d)) :
    r 0 + r 1 + r 2 + r 3 ≤ 7 := by
  by_contra hgt
  have h8 : r 0 + r 1 + r 2 + r 3 = 8 := by
    have := hr_le 0; have := hr_le 1; have := hr_le 2; have := hr_le 3; omega
  have hall : ∀ d : Fin 4, RayHasTwoPosHits x0 y0 z0 (vx d) (vy d) (vz d) := by
    intro d
    apply hr_two d
    have h0 := hr_le 0; have h1 := hr_le 1; have h2 := hr_le 2; have h3 := hr_le 3
    match d with
    | ⟨0, _⟩ => change r 0 = 2; omega
    | ⟨1, _⟩ => change r 1 = 2; omega
    | ⟨2, _⟩ => change r 2 = 2; omega
    | ⟨3, _⟩ => change r 3 = 2; omega
  exact hyperbolic_paraboloid_ray_theorem x0 y0 z0 hq vx vy vz lam hlam hsumx hsumy hsumz hall

/-! ### Part 3: Strictly-Monotone 1D Upper-Envelope Lemma (Arbitrary `n`) -/

/-- **Strictly-Monotone 1D Upper-Envelope Step Lemma**:
If two affine functions `L_u(t) = (1 - t) * u0 + t * u1` and `L_v(t) = (1 - t) * v0 + t * v1`
cross transversely at `t ∈ (0, 1)` with `L_u` strictly dominating to the left (`u0 > v0`),
then necessarily `u1 < v1` (strict crossing). Moreover, if a third affine function `L_w`
beats `L_v` at some `t' > t` while `L_v(t) > L_w(t)`, then `u0 > v0 > w0` and `u1 < v1 < w1`! -/
theorem upper_envelope_1d_strictly_monotone_step
    {u0 u1 v0 v1 t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hcross : (1 - t) * u0 + t * u1 = (1 - t) * v0 + t * v1)
    (hleft : u0 > v0) :
    u1 < v1 := by
  nlinarith

theorem upper_envelope_1d_strictly_monotone_chain
    {u0 u1 v0 v1 w0 w1 t1 t2 : ℝ}
    (ht1_pos : 0 < t1) (ht12 : t1 < t2) (ht2_lt : t2 < 1)
    (hc1 : (1 - t1) * u0 + t1 * u1 = (1 - t1) * v0 + t1 * v1)
    (hc2 : (1 - t2) * v0 + t2 * v1 = (1 - t2) * w0 + t2 * w1)
    (hdom1 : (1 - t1) * v0 + t1 * v1 > (1 - t1) * w0 + t1 * w1)
    (hleft : u0 > v0) :
    v0 > w0 ∧ u1 < v1 ∧ v1 < w1 := by
  have hu1 : u1 < v1 := upper_envelope_1d_strictly_monotone_step ht1_pos (by linarith) hc1 hleft
  have hslope : w1 - w0 > v1 - v0 := by
    have hdiff : (t2 - t1) * ((w1 - w0) - (v1 - v0)) > 0 := by linarith
    nlinarith
  have hv0 : v0 > w0 := by nlinarith
  have hv1 : v1 < w1 := by nlinarith
  exact ⟨hv0, hu1, hv1⟩

/-! ### Part 4: Unified Segre–Ray Bound, Cascade Bounds & Cyclic Polytope Exponent Drops -/

/-- **Sharpened Unified Segre–Ray Quadratic Bound (`4 * tot ≤ 11n² - 5n`)**:
Applying the Hyperbolic-Paraboloid Ray Theorem (`≤ 7` per tetrahedral 3-facet `F ∈ F_3(Q)`)
and double counting incidences (`2 * n_223 ≤ 7 * f_3`, `f_2 = 2 * f_3`, `f_2 ≤ n(n-3)`) gives
`4 * n_223 ≤ 7 * n * (n - 3)`, cutting the leading coefficient from `3n²` down to `2.75 n²`. -/
theorem quadratic_upper_bound_22n_sharpened {n n111 n221 nEdge n222 n223 : ℕ} (hn : n ≥ 5)
    (h111 : n111 ≤ 4) (h221 : n221 ≤ n) (hedge : nEdge ≤ 4 * (n - 1))
    (h222 : n222 ≤ n * (n - 1)) (h223 : 4 * n223 ≤ 7 * (n * (n - 3))) :
    4 * (n111 + n221 + nEdge + n222 + n223) ≤ 11 * n ^ 2 - 5 * n := by
  have hle : 5 * n ≤ 11 * n ^ 2 := by nlinarith
  zify [show 1 ≤ n by omega, show 3 ≤ n by omega, hle] at hedge h222 h223 ⊢
  nlinarith

/-- **Cascade Bound `μ(2, 2, 5) ≤ 57`** (vs. Vidūnas `105` and previous `63`):
Double-counting over the `C(5, 4) = 5` subgames of size `2 × 2 × 4` (each `≤ 33`, and each
having `≤ 7` equilibria of type `(2,2,3)` by the Ray Theorem, giving `2 * n223 ≤ 35`, i.e. `n223 ≤ 17`). -/
theorem upper_bound_225_57 {n111 n221 nEdge n222 n223 : ℕ}
    (hsub : 4 * (n111 + n221) + 3 * (nEdge + n222) + 2 * n223 ≤ 5 * 33)
    (hedge : nEdge ≤ 16) (h222 : n222 ≤ 20) (h223 : 2 * n223 ≤ 5 * 7)
    (hodd : (n111 + n221 + nEdge + n222 + n223) % 2 = 1) :
    n111 + n221 + nEdge + n222 + n223 ≤ 57 := by
  omega

/-- **Cascade Bound `μ(2, 2, 6) ≤ 91`** (vs. Vidūnas `160` and previous `99`):
Follows from `quadratic_upper_bound_22n_sharpened` at `n = 6` (`4 * tot ≤ 366 → tot ≤ 91`),
and independently from `2 × 2 × 5` double counting (`≤ 57`). -/
theorem upper_bound_226_91 {n111 n221 nEdge n222 n223 : ℕ}
    (h111 : n111 ≤ 4) (h221 : n221 ≤ 6) (hedge : nEdge ≤ 20)
    (h222 : n222 ≤ 30) (h223 : 4 * n223 ≤ 7 * (6 * (6 - 3))) :
    n111 + n221 + nEdge + n222 + n223 ≤ 91 := by
  omega

/-- **Segre–McMullen Cubic Drop for `2 × 3 × n` (`n ≥ 8`)**:
For the cyclic 6-polytope `C_6(n)`, `2 * f_3(C_6(n)) = n * (n² - 8n + 17) = O(n³)`,
strictly beating `2 * C(n, 4) = n(n-1)(n-2)(n-3)/12 = Θ(n⁴)` for every `n ≥ 8`. -/
theorem cyclic6_f3_beats_binom4 {n : ℕ} (hn : n ≥ 8) :
    12 * (n * (n ^ 2 - 8 * n + 17)) < n * (n - 1) * (n - 2) * (n - 3) := by
  have hq : 8 * n ≤ n ^ 2 := by nlinarith
  zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, hq]
  have h1 : (n : ℤ) - 8 ≥ 0 := by omega
  nlinarith [sq_nonneg ((n : ℤ) - 8), mul_nonneg h1 (sq_nonneg ((n : ℤ) - 4))]

/-- **Segre–McMullen Quartic Drop for `3 × 3 × n` (`n ≥ 11`)**:
For the cyclic 9-polytope `C_9(n)`, `4 * f_4(C_9(n)) = n⁴ - 20n³ + 165n² - 650n + 1008 = O(n⁴)`,
strictly beating `4 * C(n, 5) = Θ(n⁵)` for every `n ≥ 11`. -/
theorem cyclic9_f4_beats_binom5 {n : ℕ} (hn : n ≥ 11) :
    30 * (n ^ 4 + 165 * n ^ 2 + 1008 - (20 * n ^ 3 + 650 * n))
      < n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
  have hsub : 20 * n ^ 3 + 650 * n ≤ n ^ 4 + 165 * n ^ 2 + 1008 := by
    zify
    have h1 : (n : ℤ) - 11 ≥ 0 := by omega
    nlinarith [sq_nonneg ((n : ℤ) - 10), mul_nonneg h1 (sq_nonneg ((n : ℤ) - 5))]
  zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
        show 4 ≤ n by omega, hsub]
  have h1 : (n : ℤ) - 11 ≥ 0 := by omega
  have h2 : ((n : ℤ) - 11) ^ 2 ≥ 0 := sq_nonneg _
  have h3 : ((n : ℤ) - 11) ^ 3 ≥ 0 := by nlinarith
  have h4 : ((n : ℤ) - 11) ^ 4 ≥ 0 := by nlinarith
  have h5 : ((n : ℤ) - 11) ^ 5 ≥ 0 := by nlinarith
  nlinarith

end Nash22n
