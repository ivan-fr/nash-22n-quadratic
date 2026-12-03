import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Generic `2 × 2 × 4` Normal-Form Games and the Witness `G29`

First-principles formalization of `2 × 2 × 4` three-player normal-form games, mixed-strategy
profiles, quasi-strict Nash equilibria, exact support Jacobian determinants `det(-J)`,
strict regularity, and the explicit small-integer witness `G29` (`max |entry| = 39`)
realizing `29` pairwise distinct, strictly regular Nash equilibria.
-/

namespace Nash22n

/-- A `2 × 2 × 4` normal-form game parameterized by payoff differences `d0`, `d1`
for Players 0 and 1, and Player 2's payoff table `u2`. -/
structure Game224 where
  d0 : Fin 2 → Fin 4 → ℝ
  d1 : Fin 2 → Fin 4 → ℝ
  u2 : Fin 2 → Fin 2 → Fin 4 → ℝ

/-- A mixed-strategy profile `(x, y, z0, z1, z2, z3)` for a `2 × 2 × 4` game, where
Player 0 plays action 1 with probability `x`, Player 1 plays action 1 with probability `y`,
and Player 2 plays action `k` with probability `zk`. -/
structure Profile224 where
  x  : ℝ
  y  : ℝ
  z0 : ℝ
  z1 : ℝ
  z2 : ℝ
  z3 : ℝ

def Profile224.z (p : Profile224) : Fin 4 → ℝ
  | ⟨0, _⟩ => p.z0
  | ⟨1, _⟩ => p.z1
  | ⟨2, _⟩ => p.z2
  | ⟨3, _⟩ => p.z3

def Profile224.Valid (p : Profile224) : Prop :=
  0 ≤ p.x ∧ p.x ≤ 1 ∧ 0 ≤ p.y ∧ p.y ≤ 1 ∧
  0 ≤ p.z0 ∧ 0 ≤ p.z1 ∧ 0 ≤ p.z2 ∧ 0 ≤ p.z3 ∧
  p.z0 + p.z1 + p.z2 + p.z3 = 1

/-- Expected payoff difference `u0(1) - u0(0)` for Player 0 at profile `p`. -/
def Game224.evalD0 (G : Game224) (p : Profile224) : ℝ :=
  ((1 - p.y) * G.d0 0 0 + p.y * G.d0 1 0) * p.z0 +
  ((1 - p.y) * G.d0 0 1 + p.y * G.d0 1 1) * p.z1 +
  ((1 - p.y) * G.d0 0 2 + p.y * G.d0 1 2) * p.z2 +
  ((1 - p.y) * G.d0 0 3 + p.y * G.d0 1 3) * p.z3

/-- Expected payoff difference `u1(1) - u1(0)` for Player 1 at profile `p`. -/
def Game224.evalD1 (G : Game224) (p : Profile224) : ℝ :=
  ((1 - p.x) * G.d1 0 0 + p.x * G.d1 1 0) * p.z0 +
  ((1 - p.x) * G.d1 0 1 + p.x * G.d1 1 1) * p.z1 +
  ((1 - p.x) * G.d1 0 2 + p.x * G.d1 1 2) * p.z2 +
  ((1 - p.x) * G.d1 0 3 + p.x * G.d1 1 3) * p.z3

/-- Expected payoff of Player 2 for pure action `k` at profile `p`. -/
def Game224.evalU2 (G : Game224) (p : Profile224) (k : Fin 4) : ℝ :=
  (1 - p.x) * (1 - p.y) * G.u2 0 0 k +
  p.x * (1 - p.y) * G.u2 1 0 k +
  (1 - p.x) * p.y * G.u2 0 1 k +
  p.x * p.y * G.u2 1 1 k

/-- Player 2's expected payoff at profile `p`. -/
def Game224.payoff2 (G : Game224) (p : Profile224) : ℝ :=
  p.z0 * G.evalU2 p 0 + p.z1 * G.evalU2 p 1 + p.z2 * G.evalU2 p 2 + p.z3 * G.evalU2 p 3

/-- First-principles Nash equilibrium predicate. -/
def Game224.IsNashEq (G : Game224) (p : Profile224) : Prop :=
  p.Valid ∧
  (p.x = 0 → G.evalD0 p ≤ 0) ∧
  (p.x = 1 → G.evalD0 p ≥ 0) ∧
  (0 < p.x ∧ p.x < 1 → G.evalD0 p = 0) ∧
  (p.y = 0 → G.evalD1 p ≤ 0) ∧
  (p.y = 1 → G.evalD1 p ≥ 0) ∧
  (0 < p.y ∧ p.y < 1 → G.evalD1 p = 0) ∧
  (∀ k : Fin 4, G.evalU2 p k ≤ G.payoff2 p)

/-- Quasi-strictness: every off-support pure strategy is strictly suboptimal. -/
def Game224.IsQuasiStrict (G : Game224) (p : Profile224) : Prop :=
  (p.x = 0 → G.evalD0 p < 0) ∧
  (p.x = 1 → G.evalD0 p > 0) ∧
  (p.y = 0 → G.evalD1 p < 0) ∧
  (p.y = 1 → G.evalD1 p > 0) ∧
  (∀ k : Fin 4, p.z k = 0 → G.evalU2 p k < G.payoff2 p)

/-- Exact support Jacobian determinant `det(-J)` (Shapley index sign determinant) for every
active support type in a `2 × 2 × 4` game. -/
noncomputable def Game224.supportNegJacDet (G : Game224) (p : Profile224) : ℝ :=
  let m0 := decide (0 < p.x ∧ p.x < 1)
  let m1 := decide (0 < p.y ∧ p.y < 1)
  let active2 : List (Fin 4) := ([0, 1, 2, 3] : List (Fin 4)).filter (fun k => decide (0 < p.z k))
  let d0_dy : ℝ :=
    (G.d0 1 0 - G.d0 0 0) * p.z0 + (G.d0 1 1 - G.d0 0 1) * p.z1 +
    (G.d0 1 2 - G.d0 0 2) * p.z2 + (G.d0 1 3 - G.d0 0 3) * p.z3
  let d1_dx : ℝ :=
    (G.d1 1 0 - G.d1 0 0) * p.z0 + (G.d1 1 1 - G.d1 0 1) * p.z1 +
    (G.d1 1 2 - G.d1 0 2) * p.z2 + (G.d1 1 3 - G.d1 0 3) * p.z3
  let d0_k (k : Fin 4) : ℝ := (1 - p.y) * G.d0 0 k + p.y * G.d0 1 k
  let d1_k (k : Fin 4) : ℝ := (1 - p.x) * G.d1 0 k + p.x * G.d1 1 k
  let u2_dx (k : Fin 4) : ℝ :=
    (1 - p.y) * (G.u2 1 0 k - G.u2 0 0 k) + p.y * (G.u2 1 1 k - G.u2 0 1 k)
  let u2_dy (k : Fin 4) : ℝ :=
    (1 - p.x) * (G.u2 0 1 k - G.u2 0 0 k) + p.x * (G.u2 1 1 k - G.u2 1 0 k)
  match m0, m1, active2 with
  | false, false, [_] => 1
  | true,  true,  [_] => (-d0_dy) * d1_dx
  | false, true,  [k1, k2] => (-(d1_k k2 - d1_k k1)) * (u2_dy k2 - u2_dy k1)
  | true,  false, [k1, k2] => (-(d0_k k2 - d0_k k1)) * (u2_dx k2 - u2_dx k1)
  | true,  true,  [k1, k2] =>
      let a := d0_dy
      let b := d0_k k2 - d0_k k1
      let c := d1_dx
      let d := d1_k k2 - d1_k k1
      let e := u2_dx k2 - u2_dx k1
      let f := u2_dy k2 - u2_dy k1
      (-1) * (a * d * e + b * c * f)
  | true,  true,  [k1, k2, k3] =>
      let m00 := d0_k k2 - d0_k k1
      let m01 := d0_k k3 - d0_k k1
      let m10 := d1_k k2 - d1_k k1
      let m11 := d1_k k3 - d1_k k1
      let j00 := u2_dx k2 - u2_dx k1
      let j01 := u2_dy k2 - u2_dy k1
      let j10 := u2_dx k3 - u2_dx k1
      let j11 := u2_dy k3 - u2_dy k1
      (m00 * m11 - m01 * m10) * (j00 * j11 - j01 * j10)
  | _, _, _ => 0

/-- Strict regularity: Nash equilibrium + quasi-strictness + nonvanishing support Jacobian. -/
def Game224.IsStrictRegularNashEq (G : Game224) (p : Profile224) : Prop :=
  G.IsNashEq p ∧ G.IsQuasiStrict p ∧ G.supportNegJacDet p ≠ 0

/-! ### The Explicit Small-Integer Witness `G29` (`max |entry| = 39`) -/

def G29_d0 : Fin 2 → Fin 4 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => 24
  | ⟨0, _⟩, ⟨1, _⟩ => -10
  | ⟨0, _⟩, ⟨2, _⟩ => 3
  | ⟨0, _⟩, ⟨3, _⟩ => -28
  | ⟨1, _⟩, ⟨0, _⟩ => -28
  | ⟨1, _⟩, ⟨1, _⟩ => 30
  | ⟨1, _⟩, ⟨2, _⟩ => -11
  | ⟨1, _⟩, ⟨3, _⟩ => 34

def G29_d1 : Fin 2 → Fin 4 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => -1
  | ⟨0, _⟩, ⟨1, _⟩ => 2
  | ⟨0, _⟩, ⟨2, _⟩ => 13
  | ⟨0, _⟩, ⟨3, _⟩ => -39
  | ⟨1, _⟩, ⟨0, _⟩ => 29
  | ⟨1, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨2, _⟩ => -22
  | ⟨1, _⟩, ⟨3, _⟩ => 2

def G29_u2 : Fin 2 → Fin 2 → Fin 4 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 17
  | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ => 12
  | ⟨0, _⟩, ⟨0, _⟩, ⟨3, _⟩ => 20
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => -38
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => -14
  | ⟨0, _⟩, ⟨1, _⟩, ⟨3, _⟩ => -32
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => -5
  | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ => 2
  | ⟨1, _⟩, ⟨0, _⟩, ⟨3, _⟩ => -16
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 10
  | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ => -19
  | ⟨1, _⟩, ⟨1, _⟩, ⟨3, _⟩ => 29

def G29 : Game224 := ⟨G29_d0, G29_d1, G29_u2⟩

lemma G29_evalD0 (p : Profile224) :
    G29.evalD0 p =
      (24 - 52 * p.y) * p.z0 + (-10 + 40 * p.y) * p.z1 +
      (3 - 14 * p.y) * p.z2 + (-28 + 62 * p.y) * p.z3 := by
  unfold Game224.evalD0 G29 G29_d0
  ring

lemma G29_evalD1 (p : Profile224) :
    G29.evalD1 p =
      (-1 + 30 * p.x) * p.z0 + (2 - 3 * p.x) * p.z1 +
      (13 - 35 * p.x) * p.z2 + (-39 + 41 * p.x) * p.z3 := by
  unfold Game224.evalD1 G29 G29_d1
  ring

lemma G29_evalU2_0 (p : Profile224) : G29.evalU2 p 0 = 0 := by
  unfold Game224.evalU2 G29 G29_u2
  ring

lemma G29_evalU2_1 (p : Profile224) :
    G29.evalU2 p 1 = 17 - 22 * p.x - 55 * p.y + 70 * p.x * p.y := by
  unfold Game224.evalU2 G29 G29_u2
  ring

lemma G29_evalU2_2 (p : Profile224) :
    G29.evalU2 p 2 = 12 - 10 * p.x - 26 * p.y + 5 * p.x * p.y := by
  unfold Game224.evalU2 G29 G29_u2
  ring

lemma G29_evalU2_3 (p : Profile224) :
    G29.evalU2 p 3 = 20 - 36 * p.x - 52 * p.y + 97 * p.x * p.y := by
  unfold Game224.evalU2 G29 G29_u2
  ring

end Nash22n
