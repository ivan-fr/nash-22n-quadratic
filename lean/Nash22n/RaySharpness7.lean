import Nash22n.Game224
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

/-!
# Exact Game-Theoretic Sharpness of the Hyperbolic-Paraboloid Ray Theorem (`max n_{(2,2,3)} = 7`)

This file certifies from first principles over `ℝ` (zero `sorry`, zero `native_decide`) that the
explicit small-integer `2 × 2 × 4` normal-form game `G_ray7` admits **7** pairwise distinct,
strictly regular Nash equilibria of support type `(2, 2, 3)`:
- `4` purely rational `(2, 2, 3)` equilibria (`rayEq1`–`rayEq4`),
- `2` quadratic `(2, 2, 3)` equilibria in `ℚ(√5)` (`rayEq5`, `rayEq6`),
- `1` quadratic `(2, 2, 3)` equilibrium in `ℚ(√133)` (`rayEq7`).

Combined with `hyperbolic_paraboloid_ray_count_le_7` in `PolytopeBounds.lean`, this establishes the
exact sharp game-theoretic maximum `max n_{(2,2,3)}(2, 2, 4) = 7`.
-/

namespace Nash22n

noncomputable section

def G_ray7_d0 : Fin 2 → Fin 4 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => -5
  | ⟨0, _⟩, ⟨1, _⟩ => 2
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨0, _⟩, ⟨3, _⟩ => -5
  | ⟨1, _⟩, ⟨0, _⟩ => 4
  | ⟨1, _⟩, ⟨1, _⟩ => 2
  | ⟨1, _⟩, ⟨2, _⟩ => 2
  | ⟨1, _⟩, ⟨3, _⟩ => -4

def G_ray7_d1 : Fin 2 → Fin 4 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => -3
  | ⟨0, _⟩, ⟨1, _⟩ => -1
  | ⟨0, _⟩, ⟨2, _⟩ => 4
  | ⟨0, _⟩, ⟨3, _⟩ => -3
  | ⟨1, _⟩, ⟨0, _⟩ => 5
  | ⟨1, _⟩, ⟨1, _⟩ => -5
  | ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨3, _⟩ => 3

def G_ray7_u2 : Fin 2 → Fin 2 → Fin 4 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => -178
  | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ => -373
  | ⟨0, _⟩, ⟨0, _⟩, ⟨3, _⟩ => -113
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 62
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => 179
  | ⟨0, _⟩, ⟨1, _⟩, ⟨3, _⟩ => 55
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 6
  | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ => 15
  | ⟨1, _⟩, ⟨0, _⟩, ⟨3, _⟩ => -45
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => -10
  | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ => -73
  | ⟨1, _⟩, ⟨1, _⟩, ⟨3, _⟩ => -5

def G_ray7 : Game224 := ⟨G_ray7_d0, G_ray7_d1, G_ray7_u2⟩

/-- Predicate asserting that `p` has exact support type `(2, 2, 3)`. -/
def Profile224.IsSupport223 (p : Profile224) : Prop :=
  0 < p.x ∧ p.x < 1 ∧ 0 < p.y ∧ p.y < 1 ∧
  (([0, 1, 2, 3] : List (Fin 4)).filter (fun k => decide (0 < p.z k))).length = 3

private lemma check_fin4_ray {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ k : Fin 4, P k := by
  intro k
  match k with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

private lemma G_ray7_evalD0 (p : Profile224) :
    G_ray7.evalD0 p =
      (-5 + 9 * p.y) * p.z0 + 2 * p.z1 + (1 + p.y) * p.z2 + (-5 + p.y) * p.z3 := by
  unfold Game224.evalD0 G_ray7 G_ray7_d0; ring

private lemma G_ray7_evalD1 (p : Profile224) :
    G_ray7.evalD1 p =
      (-3 + 8 * p.x) * p.z0 + (-1 - 4 * p.x) * p.z1 +
      (4 - 3 * p.x) * p.z2 + (-3 + 6 * p.x) * p.z3 := by
  unfold Game224.evalD1 G_ray7 G_ray7_d1; ring

private lemma G_ray7_evalU2_0 (p : Profile224) : G_ray7.evalU2 p 0 = 0 := by
  unfold Game224.evalU2 G_ray7 G_ray7_u2; ring

private lemma G_ray7_evalU2_1 (p : Profile224) :
    G_ray7.evalU2 p 1 = -178 + 184 * p.x + 240 * p.y - 256 * p.x * p.y := by
  unfold Game224.evalU2 G_ray7 G_ray7_u2; ring

private lemma G_ray7_evalU2_2 (p : Profile224) :
    G_ray7.evalU2 p 2 = -373 + 388 * p.x + 552 * p.y - 640 * p.x * p.y := by
  unfold Game224.evalU2 G_ray7 G_ray7_u2; ring

private lemma G_ray7_evalU2_3 (p : Profile224) :
    G_ray7.evalU2 p 3 = -113 + 68 * p.x + 168 * p.y - 128 * p.x * p.y := by
  unfold Game224.evalU2 G_ray7 G_ray7_u2; ring

private lemma rsqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma rsqrt5_cb : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, rsqrt5_sq]
private lemma rsqrt5_p4 : Real.sqrt 5 ^ 4 = 25 := by
  calc Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 := by ring
    _ = 25 := by rw [rsqrt5_sq]; norm_num
private lemma rsqrt5_bounds : (2236067 : ℝ) / 1000000 < Real.sqrt 5 ∧ Real.sqrt 5 < 2236068 / 1000000 := by
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5; have hsq := rsqrt5_sq; constructor <;> nlinarith

private lemma rsqrt133_sq : Real.sqrt 133 ^ 2 = 133 := Real.sq_sqrt (by norm_num)
private lemma rsqrt133_cb : Real.sqrt 133 ^ 3 = 133 * Real.sqrt 133 := by rw [pow_succ, rsqrt133_sq]
private lemma rsqrt133_p4 : Real.sqrt 133 ^ 4 = 17689 := by
  calc Real.sqrt 133 ^ 4 = (Real.sqrt 133 ^ 2) ^ 2 := by ring
    _ = 17689 := by rw [rsqrt133_sq]; norm_num
private lemma rsqrt133_bounds : (11532562 : ℝ) / 1000000 < Real.sqrt 133 ∧ Real.sqrt 133 < 11532563 / 1000000 := by
  have h0 : 0 ≤ Real.sqrt 133 := Real.sqrt_nonneg 133; have hsq := rsqrt133_sq; constructor <;> nlinarith

def rayEq1 : Profile224 := ⟨13 / 24, 13 / 16, 0, 1331 / 4307, 4900 / 12921, 4028 / 12921⟩

def rayEq2 : Profile224 := ⟨5 / 8, 15 / 16, 0, 1291 / 4331, 1628 / 4331, 1412 / 4331⟩

def rayEq3 : Profile224 := ⟨3 / 8, 35 / 48, 4217 / 6392, 0, 225 / 3196, 1725 / 6392⟩

def rayEq4 : Profile224 := ⟨1 / 8, 11 / 16, 1515 / 3944, 0, 723 / 1972, 983 / 3944⟩

def rayEq5 : Profile224 :=
  let s := Real.sqrt 5
  ⟨(11 - s) / 16, (27 - s) / 32,
   (2273024 + 306058 * s) / 6492961, (1959057 - 220256 * s) / 6492961,
   0, (2260880 - 85802 * s) / 6492961⟩

def rayEq6 : Profile224 :=
  let s := Real.sqrt 5
  ⟨(11 + s) / 16, (27 + s) / 32,
   (2273024 - 306058 * s) / 6492961, (1959057 + 220256 * s) / 6492961,
   0, (2260880 + 85802 * s) / 6492961⟩

def rayEq7 : Profile224 :=
  let s := Real.sqrt 133
  ⟨(35 + s) / 48, (13 - s) / 32,
   (-1511048 + 133212 * s) / 104345, (491625 - 39632 * s) / 104345,
   (1123768 - 93580 * s) / 104345, 0⟩

theorem rayEq1_cert : G_ray7.IsStrictRegularNashEq rayEq1 ∧ rayEq1.IsSupport223 := by
  have hm0 : decide (0 < rayEq1.x ∧ rayEq1.x < 1) = true := decide_eq_true ⟨by unfold rayEq1; norm_num, by unfold rayEq1; norm_num⟩
  have hm1 : decide (0 < rayEq1.y ∧ rayEq1.y < 1) = true := decide_eq_true ⟨by unfold rayEq1; norm_num, by unfold rayEq1; norm_num⟩
  have hz0 : decide (0 < rayEq1.z 0) = false := decide_eq_false (by unfold rayEq1 Profile224.z; norm_num)
  have hz1 : decide (0 < rayEq1.z 1) = true := decide_eq_true (by unfold rayEq1 Profile224.z; norm_num)
  have hz2 : decide (0 < rayEq1.z 2) = true := decide_eq_true (by unfold rayEq1 Profile224.z; norm_num)
  have hz3 : decide (0 < rayEq1.z 3) = true := decide_eq_true (by unfold rayEq1 Profile224.z; norm_num)
  have hdet : G_ray7.supportNegJacDet rayEq1 > 0 := by
    unfold Game224.supportNegJacDet; dsimp only [List.filter]; rw [hm0, hm1, hz0, hz1, hz2, hz3]; dsimp only
    unfold rayEq1 G_ray7 G_ray7_d0 G_ray7_d1 G_ray7_u2; norm_num
  have hsupp : rayEq1.IsSupport223 := by
    refine ⟨by unfold rayEq1; norm_num, by unfold rayEq1; norm_num, by unfold rayEq1; norm_num, by unfold rayEq1; norm_num, ?_⟩
    dsimp only [List.filter]; rw [hz0, hz1, hz2, hz3]; rfl
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4_ray ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4_ray ?_ ?_ ?_ ?_⟩, ne_of_gt hdet⟩, hsupp⟩
  all_goals simp only [Profile224.Valid, Profile224.z, Game224.payoff2, G_ray7_evalD0, G_ray7_evalD1, G_ray7_evalU2_0, G_ray7_evalU2_1, G_ray7_evalU2_2, G_ray7_evalU2_3]
  all_goals unfold rayEq1
  all_goals norm_num

theorem rayEq2_cert : G_ray7.IsStrictRegularNashEq rayEq2 ∧ rayEq2.IsSupport223 := by
  have hm0 : decide (0 < rayEq2.x ∧ rayEq2.x < 1) = true := decide_eq_true ⟨by unfold rayEq2; norm_num, by unfold rayEq2; norm_num⟩
  have hm1 : decide (0 < rayEq2.y ∧ rayEq2.y < 1) = true := decide_eq_true ⟨by unfold rayEq2; norm_num, by unfold rayEq2; norm_num⟩
  have hz0 : decide (0 < rayEq2.z 0) = false := decide_eq_false (by unfold rayEq2 Profile224.z; norm_num)
  have hz1 : decide (0 < rayEq2.z 1) = true := decide_eq_true (by unfold rayEq2 Profile224.z; norm_num)
  have hz2 : decide (0 < rayEq2.z 2) = true := decide_eq_true (by unfold rayEq2 Profile224.z; norm_num)
  have hz3 : decide (0 < rayEq2.z 3) = true := decide_eq_true (by unfold rayEq2 Profile224.z; norm_num)
  have hdet : G_ray7.supportNegJacDet rayEq2 < 0 := by
    unfold Game224.supportNegJacDet; dsimp only [List.filter]; rw [hm0, hm1, hz0, hz1, hz2, hz3]; dsimp only
    unfold rayEq2 G_ray7 G_ray7_d0 G_ray7_d1 G_ray7_u2; norm_num
  have hsupp : rayEq2.IsSupport223 := by
    refine ⟨by unfold rayEq2; norm_num, by unfold rayEq2; norm_num, by unfold rayEq2; norm_num, by unfold rayEq2; norm_num, ?_⟩
    dsimp only [List.filter]; rw [hz0, hz1, hz2, hz3]; rfl
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4_ray ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4_ray ?_ ?_ ?_ ?_⟩, ne_of_lt hdet⟩, hsupp⟩
  all_goals simp only [Profile224.Valid, Profile224.z, Game224.payoff2, G_ray7_evalD0, G_ray7_evalD1, G_ray7_evalU2_0, G_ray7_evalU2_1, G_ray7_evalU2_2, G_ray7_evalU2_3]
  all_goals unfold rayEq2
  all_goals norm_num

theorem rayEq3_cert : G_ray7.IsStrictRegularNashEq rayEq3 ∧ rayEq3.IsSupport223 := by
  have hm0 : decide (0 < rayEq3.x ∧ rayEq3.x < 1) = true := decide_eq_true ⟨by unfold rayEq3; norm_num, by unfold rayEq3; norm_num⟩
  have hm1 : decide (0 < rayEq3.y ∧ rayEq3.y < 1) = true := decide_eq_true ⟨by unfold rayEq3; norm_num, by unfold rayEq3; norm_num⟩
  have hz0 : decide (0 < rayEq3.z 0) = true := decide_eq_true (by unfold rayEq3 Profile224.z; norm_num)
  have hz1 : decide (0 < rayEq3.z 1) = false := decide_eq_false (by unfold rayEq3 Profile224.z; norm_num)
  have hz2 : decide (0 < rayEq3.z 2) = true := decide_eq_true (by unfold rayEq3 Profile224.z; norm_num)
  have hz3 : decide (0 < rayEq3.z 3) = true := decide_eq_true (by unfold rayEq3 Profile224.z; norm_num)
  have hdet : G_ray7.supportNegJacDet rayEq3 < 0 := by
    unfold Game224.supportNegJacDet; dsimp only [List.filter]; rw [hm0, hm1, hz0, hz1, hz2, hz3]; dsimp only
    unfold rayEq3 G_ray7 G_ray7_d0 G_ray7_d1 G_ray7_u2; norm_num
  have hsupp : rayEq3.IsSupport223 := by
    refine ⟨by unfold rayEq3; norm_num, by unfold rayEq3; norm_num, by unfold rayEq3; norm_num, by unfold rayEq3; norm_num, ?_⟩
    dsimp only [List.filter]; rw [hz0, hz1, hz2, hz3]; rfl
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4_ray ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4_ray ?_ ?_ ?_ ?_⟩, ne_of_lt hdet⟩, hsupp⟩
  all_goals simp only [Profile224.Valid, Profile224.z, Game224.payoff2, G_ray7_evalD0, G_ray7_evalD1, G_ray7_evalU2_0, G_ray7_evalU2_1, G_ray7_evalU2_2, G_ray7_evalU2_3]
  all_goals unfold rayEq3
  all_goals norm_num

theorem rayEq4_cert : G_ray7.IsStrictRegularNashEq rayEq4 ∧ rayEq4.IsSupport223 := by
  have hm0 : decide (0 < rayEq4.x ∧ rayEq4.x < 1) = true := decide_eq_true ⟨by unfold rayEq4; norm_num, by unfold rayEq4; norm_num⟩
  have hm1 : decide (0 < rayEq4.y ∧ rayEq4.y < 1) = true := decide_eq_true ⟨by unfold rayEq4; norm_num, by unfold rayEq4; norm_num⟩
  have hz0 : decide (0 < rayEq4.z 0) = true := decide_eq_true (by unfold rayEq4 Profile224.z; norm_num)
  have hz1 : decide (0 < rayEq4.z 1) = false := decide_eq_false (by unfold rayEq4 Profile224.z; norm_num)
  have hz2 : decide (0 < rayEq4.z 2) = true := decide_eq_true (by unfold rayEq4 Profile224.z; norm_num)
  have hz3 : decide (0 < rayEq4.z 3) = true := decide_eq_true (by unfold rayEq4 Profile224.z; norm_num)
  have hdet : G_ray7.supportNegJacDet rayEq4 > 0 := by
    unfold Game224.supportNegJacDet; dsimp only [List.filter]; rw [hm0, hm1, hz0, hz1, hz2, hz3]; dsimp only
    unfold rayEq4 G_ray7 G_ray7_d0 G_ray7_d1 G_ray7_u2; norm_num
  have hsupp : rayEq4.IsSupport223 := by
    refine ⟨by unfold rayEq4; norm_num, by unfold rayEq4; norm_num, by unfold rayEq4; norm_num, by unfold rayEq4; norm_num, ?_⟩
    dsimp only [List.filter]; rw [hz0, hz1, hz2, hz3]; rfl
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4_ray ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4_ray ?_ ?_ ?_ ?_⟩, ne_of_gt hdet⟩, hsupp⟩
  all_goals simp only [Profile224.Valid, Profile224.z, Game224.payoff2, G_ray7_evalD0, G_ray7_evalD1, G_ray7_evalU2_0, G_ray7_evalU2_1, G_ray7_evalU2_2, G_ray7_evalU2_3]
  all_goals unfold rayEq4
  all_goals norm_num

theorem rayEq5_cert : G_ray7.IsStrictRegularNashEq rayEq5 ∧ rayEq5.IsSupport223 := by
  obtain ⟨hlo, hhi⟩ := rsqrt5_bounds
  have hsq := rsqrt5_sq; have hcb := rsqrt5_cb; have hp4 := rsqrt5_p4
  have hd0 : G_ray7.evalD0 rayEq5 = 0 := by rw [G_ray7_evalD0]; unfold rayEq5; dsimp; ring_nf; rw [hsq]; ring
  have hd1 : G_ray7.evalD1 rayEq5 = 0 := by rw [G_ray7_evalD1]; unfold rayEq5; dsimp; ring_nf; rw [hsq]; ring
  have hu1 : G_ray7.evalU2 rayEq5 1 = G_ray7.evalU2 rayEq5 0 := by rw [G_ray7_evalU2_1, G_ray7_evalU2_0]; unfold rayEq5; dsimp; ring_nf; rw [hsq]; ring
  have hu3 : G_ray7.evalU2 rayEq5 3 = G_ray7.evalU2 rayEq5 0 := by rw [G_ray7_evalU2_3, G_ray7_evalU2_0]; unfold rayEq5; dsimp; ring_nf; rw [hsq]; ring
  have hu2_lt : G_ray7.evalU2 rayEq5 2 < G_ray7.evalU2 rayEq5 0 := by rw [G_ray7_evalU2_2, G_ray7_evalU2_0]; unfold rayEq5; dsimp; ring_nf; rw [hsq]; linarith
  have hp2 : G_ray7.payoff2 rayEq5 = G_ray7.evalU2 rayEq5 0 := by unfold Game224.payoff2; rw [hu1, hu3]; unfold rayEq5; dsimp; ring
  have hm0 : decide (0 < rayEq5.x ∧ rayEq5.x < 1) = true := decide_eq_true ⟨by unfold rayEq5; dsimp; linarith, by unfold rayEq5; dsimp; linarith⟩
  have hm1 : decide (0 < rayEq5.y ∧ rayEq5.y < 1) = true := decide_eq_true ⟨by unfold rayEq5; dsimp; linarith, by unfold rayEq5; dsimp; linarith⟩
  have hz0 : decide (0 < rayEq5.z 0) = true := decide_eq_true (by unfold rayEq5 Profile224.z; dsimp; linarith)
  have hz1 : decide (0 < rayEq5.z 1) = true := decide_eq_true (by unfold rayEq5 Profile224.z; dsimp; linarith)
  have hz2 : decide (0 < rayEq5.z 2) = false := decide_eq_false (by unfold rayEq5 Profile224.z; norm_num)
  have hz3 : decide (0 < rayEq5.z 3) = true := decide_eq_true (by unfold rayEq5 Profile224.z; dsimp; linarith)
  have hdet : G_ray7.supportNegJacDet rayEq5 < 0 := by
    unfold Game224.supportNegJacDet; dsimp only [List.filter]; rw [hm0, hm1, hz0, hz1, hz2, hz3]; dsimp only
    unfold rayEq5 G_ray7 G_ray7_d0 G_ray7_d1 G_ray7_u2; dsimp only; ring_nf; linarith
  have hsupp : rayEq5.IsSupport223 := by
    refine ⟨by unfold rayEq5; dsimp; linarith, by unfold rayEq5; dsimp; linarith, by unfold rayEq5; dsimp; linarith, by unfold rayEq5; dsimp; linarith, ?_⟩
    dsimp only [List.filter]; rw [hz0, hz1, hz2, hz3]; rfl
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4_ray ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4_ray ?_ ?_ ?_ ?_⟩, ne_of_lt hdet⟩, hsupp⟩
  · unfold Profile224.Valid rayEq5; dsimp; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h; unfold rayEq5 at h; dsimp at h; linarith
  · intro h; unfold rayEq5 at h; dsimp at h; linarith
  · intro _; exact hd0
  · intro h; unfold rayEq5 at h; dsimp at h; linarith
  · intro h; unfold rayEq5 at h; dsimp at h; linarith
  · intro _; exact hd1
  · rw [hp2]
  · rw [hp2, hu1]
  · rw [hp2]; exact le_of_lt hu2_lt
  · rw [hp2, hu3]
  · intro h; unfold rayEq5 at h; dsimp at h; linarith
  · intro h; unfold rayEq5 at h; dsimp at h; linarith
  · intro h; unfold rayEq5 at h; dsimp at h; linarith
  · intro h; unfold rayEq5 at h; dsimp at h; linarith
  · intro h; unfold rayEq5 Profile224.z at h; dsimp at h; linarith
  · intro h; unfold rayEq5 Profile224.z at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu2_lt
  · intro h; unfold rayEq5 Profile224.z at h; dsimp at h; linarith

theorem rayEq6_cert : G_ray7.IsStrictRegularNashEq rayEq6 ∧ rayEq6.IsSupport223 := by
  obtain ⟨hlo, hhi⟩ := rsqrt5_bounds
  have hsq := rsqrt5_sq; have hcb := rsqrt5_cb; have hp4 := rsqrt5_p4
  have hd0 : G_ray7.evalD0 rayEq6 = 0 := by rw [G_ray7_evalD0]; unfold rayEq6; dsimp; ring_nf; rw [hsq]; ring
  have hd1 : G_ray7.evalD1 rayEq6 = 0 := by rw [G_ray7_evalD1]; unfold rayEq6; dsimp; ring_nf; rw [hsq]; ring
  have hu1 : G_ray7.evalU2 rayEq6 1 = G_ray7.evalU2 rayEq6 0 := by rw [G_ray7_evalU2_1, G_ray7_evalU2_0]; unfold rayEq6; dsimp; ring_nf; rw [hsq]; ring
  have hu3 : G_ray7.evalU2 rayEq6 3 = G_ray7.evalU2 rayEq6 0 := by rw [G_ray7_evalU2_3, G_ray7_evalU2_0]; unfold rayEq6; dsimp; ring_nf; rw [hsq]; ring
  have hu2_lt : G_ray7.evalU2 rayEq6 2 < G_ray7.evalU2 rayEq6 0 := by rw [G_ray7_evalU2_2, G_ray7_evalU2_0]; unfold rayEq6; dsimp; ring_nf; rw [hsq]; linarith
  have hp2 : G_ray7.payoff2 rayEq6 = G_ray7.evalU2 rayEq6 0 := by unfold Game224.payoff2; rw [hu1, hu3]; unfold rayEq6; dsimp; ring
  have hm0 : decide (0 < rayEq6.x ∧ rayEq6.x < 1) = true := decide_eq_true ⟨by unfold rayEq6; dsimp; linarith, by unfold rayEq6; dsimp; linarith⟩
  have hm1 : decide (0 < rayEq6.y ∧ rayEq6.y < 1) = true := decide_eq_true ⟨by unfold rayEq6; dsimp; linarith, by unfold rayEq6; dsimp; linarith⟩
  have hz0 : decide (0 < rayEq6.z 0) = true := decide_eq_true (by unfold rayEq6 Profile224.z; dsimp; linarith)
  have hz1 : decide (0 < rayEq6.z 1) = true := decide_eq_true (by unfold rayEq6 Profile224.z; dsimp; linarith)
  have hz2 : decide (0 < rayEq6.z 2) = false := decide_eq_false (by unfold rayEq6 Profile224.z; norm_num)
  have hz3 : decide (0 < rayEq6.z 3) = true := decide_eq_true (by unfold rayEq6 Profile224.z; dsimp; linarith)
  have hdet : G_ray7.supportNegJacDet rayEq6 > 0 := by
    unfold Game224.supportNegJacDet; dsimp only [List.filter]; rw [hm0, hm1, hz0, hz1, hz2, hz3]; dsimp only
    unfold rayEq6 G_ray7 G_ray7_d0 G_ray7_d1 G_ray7_u2; dsimp only; ring_nf; linarith
  have hsupp : rayEq6.IsSupport223 := by
    refine ⟨by unfold rayEq6; dsimp; linarith, by unfold rayEq6; dsimp; linarith, by unfold rayEq6; dsimp; linarith, by unfold rayEq6; dsimp; linarith, ?_⟩
    dsimp only [List.filter]; rw [hz0, hz1, hz2, hz3]; rfl
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4_ray ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4_ray ?_ ?_ ?_ ?_⟩, ne_of_gt hdet⟩, hsupp⟩
  · unfold Profile224.Valid rayEq6; dsimp; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h; unfold rayEq6 at h; dsimp at h; linarith
  · intro h; unfold rayEq6 at h; dsimp at h; linarith
  · intro _; exact hd0
  · intro h; unfold rayEq6 at h; dsimp at h; linarith
  · intro h; unfold rayEq6 at h; dsimp at h; linarith
  · intro _; exact hd1
  · rw [hp2]
  · rw [hp2, hu1]
  · rw [hp2]; exact le_of_lt hu2_lt
  · rw [hp2, hu3]
  · intro h; unfold rayEq6 at h; dsimp at h; linarith
  · intro h; unfold rayEq6 at h; dsimp at h; linarith
  · intro h; unfold rayEq6 at h; dsimp at h; linarith
  · intro h; unfold rayEq6 at h; dsimp at h; linarith
  · intro h; unfold rayEq6 Profile224.z at h; dsimp at h; linarith
  · intro h; unfold rayEq6 Profile224.z at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu2_lt
  · intro h; unfold rayEq6 Profile224.z at h; dsimp at h; linarith

theorem rayEq7_cert : G_ray7.IsStrictRegularNashEq rayEq7 ∧ rayEq7.IsSupport223 := by
  obtain ⟨hlo, hhi⟩ := rsqrt133_bounds
  have hsq := rsqrt133_sq; have hcb := rsqrt133_cb; have hp4 := rsqrt133_p4
  have hd0 : G_ray7.evalD0 rayEq7 = 0 := by rw [G_ray7_evalD0]; unfold rayEq7; dsimp; ring_nf; rw [hsq]; ring
  have hd1 : G_ray7.evalD1 rayEq7 = 0 := by rw [G_ray7_evalD1]; unfold rayEq7; dsimp; ring_nf; rw [hsq]; ring
  have hu1 : G_ray7.evalU2 rayEq7 1 = G_ray7.evalU2 rayEq7 0 := by rw [G_ray7_evalU2_1, G_ray7_evalU2_0]; unfold rayEq7; dsimp; ring_nf; rw [hsq]; ring
  have hu2 : G_ray7.evalU2 rayEq7 2 = G_ray7.evalU2 rayEq7 0 := by rw [G_ray7_evalU2_2, G_ray7_evalU2_0]; unfold rayEq7; dsimp; ring_nf; rw [hsq]; ring
  have hu3_lt : G_ray7.evalU2 rayEq7 3 < G_ray7.evalU2 rayEq7 0 := by rw [G_ray7_evalU2_3, G_ray7_evalU2_0]; unfold rayEq7; dsimp; ring_nf; rw [hsq]; linarith
  have hp2 : G_ray7.payoff2 rayEq7 = G_ray7.evalU2 rayEq7 0 := by unfold Game224.payoff2; rw [hu1, hu2]; unfold rayEq7; dsimp; ring
  have hm0 : decide (0 < rayEq7.x ∧ rayEq7.x < 1) = true := decide_eq_true ⟨by unfold rayEq7; dsimp; linarith, by unfold rayEq7; dsimp; linarith⟩
  have hm1 : decide (0 < rayEq7.y ∧ rayEq7.y < 1) = true := decide_eq_true ⟨by unfold rayEq7; dsimp; linarith, by unfold rayEq7; dsimp; linarith⟩
  have hz0 : decide (0 < rayEq7.z 0) = true := decide_eq_true (by unfold rayEq7 Profile224.z; dsimp; linarith)
  have hz1 : decide (0 < rayEq7.z 1) = true := decide_eq_true (by unfold rayEq7 Profile224.z; dsimp; linarith)
  have hz2 : decide (0 < rayEq7.z 2) = true := decide_eq_true (by unfold rayEq7 Profile224.z; dsimp; linarith)
  have hz3 : decide (0 < rayEq7.z 3) = false := decide_eq_false (by unfold rayEq7 Profile224.z; norm_num)
  have hdet : G_ray7.supportNegJacDet rayEq7 < 0 := by
    unfold Game224.supportNegJacDet; dsimp only [List.filter]; rw [hm0, hm1, hz0, hz1, hz2, hz3]; dsimp only
    unfold rayEq7 G_ray7 G_ray7_d0 G_ray7_d1 G_ray7_u2; dsimp only; ring_nf; linarith
  have hsupp : rayEq7.IsSupport223 := by
    refine ⟨by unfold rayEq7; dsimp; linarith, by unfold rayEq7; dsimp; linarith, by unfold rayEq7; dsimp; linarith, by unfold rayEq7; dsimp; linarith, ?_⟩
    dsimp only [List.filter]; rw [hz0, hz1, hz2, hz3]; rfl
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4_ray ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4_ray ?_ ?_ ?_ ?_⟩, ne_of_lt hdet⟩, hsupp⟩
  · unfold Profile224.Valid rayEq7; dsimp; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h; unfold rayEq7 at h; dsimp at h; linarith
  · intro h; unfold rayEq7 at h; dsimp at h; linarith
  · intro _; exact hd0
  · intro h; unfold rayEq7 at h; dsimp at h; linarith
  · intro h; unfold rayEq7 at h; dsimp at h; linarith
  · intro _; exact hd1
  · rw [hp2]
  · rw [hp2, hu1]
  · rw [hp2, hu2]
  · rw [hp2]; exact le_of_lt hu3_lt
  · intro h; unfold rayEq7 at h; dsimp at h; linarith
  · intro h; unfold rayEq7 at h; dsimp at h; linarith
  · intro h; unfold rayEq7 at h; dsimp at h; linarith
  · intro h; unfold rayEq7 at h; dsimp at h; linarith
  · intro h; unfold rayEq7 Profile224.z at h; dsimp at h; linarith
  · intro h; unfold rayEq7 Profile224.z at h; dsimp at h; linarith
  · intro h; unfold rayEq7 Profile224.z at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu3_lt

def G_ray7_eqList : List Profile224 := [rayEq4, rayEq3, rayEq1, rayEq5, rayEq2, rayEq6, rayEq7]

private lemma pairwise_xlt_cons {a b : Profile224} {t : List Profile224}
    (hab : a.x < b.x) (hbt : (b :: t).Pairwise (fun p q => p.x < q.x)) :
    (a :: b :: t).Pairwise (fun p q => p.x < q.x) := by
  rw [List.pairwise_cons] at hbt ⊢
  refine ⟨?_, List.pairwise_cons.mpr hbt⟩
  intro z hz; rcases List.mem_cons.mp hz with rfl | hzt
  · exact hab
  · exact lt_trans hab (hbt.1 z hzt)

theorem G_ray7_eqList_nodup : G_ray7_eqList.Nodup := by
  have hpw : G_ray7_eqList.Pairwise (fun p q => p.x < q.x) := by
    unfold G_ray7_eqList
    obtain ⟨h5l, h5h⟩ := rsqrt5_bounds
    obtain ⟨h133l, h133h⟩ := rsqrt133_bounds
    have hs0 : rayEq4.x < rayEq3.x := by unfold rayEq4 rayEq3; dsimp; linarith
    have hs1 : rayEq3.x < rayEq1.x := by unfold rayEq3 rayEq1; dsimp; linarith
    have hs2 : rayEq1.x < rayEq5.x := by unfold rayEq1 rayEq5; dsimp; linarith
    have hs3 : rayEq5.x < rayEq2.x := by unfold rayEq5 rayEq2; dsimp; linarith
    have hs4 : rayEq2.x < rayEq6.x := by unfold rayEq2 rayEq6; dsimp; linarith
    have hs5 : rayEq6.x < rayEq7.x := by unfold rayEq6 rayEq7; dsimp; linarith
    refine pairwise_xlt_cons hs0 ?_
    refine pairwise_xlt_cons hs1 ?_
    refine pairwise_xlt_cons hs2 ?_
    refine pairwise_xlt_cons hs3 ?_
    refine pairwise_xlt_cons hs4 ?_
    refine pairwise_xlt_cons hs5 ?_
    exact List.pairwise_singleton _ _
  exact hpw.imp (fun {p q} h (heq : p = q) => lt_irrefl p.x (heq ▸ h))

/-- **Exact Game-Theoretic Sharpness of the Ray Theorem (`max n_{(2,2,3)}(2,2,4) = 7`)**:
The explicit `2 × 2 × 4` normal-form game `G_ray7` admits `7` pairwise distinct, strictly regular
Nash equilibria of support type `(2, 2, 3)`. -/
theorem G_ray7_has_7_regular_223_equilibria :
    ∃ S : Finset Profile224, S.card = 7 ∧
      ∀ p ∈ S, G_ray7.IsStrictRegularNashEq p ∧ p.IsSupport223 := by
  classical
  refine ⟨G_ray7_eqList.toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup G_ray7_eqList_nodup]; rfl
  · intro p hp
    rw [List.mem_toFinset] at hp
    simp only [G_ray7_eqList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rayEq4_cert
    · exact rayEq3_cert
    · exact rayEq1_cert
    · exact rayEq5_cert
    · exact rayEq2_cert
    · exact rayEq6_cert
    · exact rayEq7_cert

end
end Nash22n
