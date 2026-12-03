import Nash22n.Game224
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

/-!
# Exact First-Principles Proof of the Lower Bound `μ(2, 2, 4) ≥ 29`

This file certifies from first principles (zero `sorry`, zero `native_decide`, pure real algebra)
that the explicit small-integer `2 × 2 × 4` game `G29` (`max |entry| = 39`) admits **29**
pairwise distinct, strictly regular Nash equilibria:
- `3` pure equilibria `(1, 1, 1)` (`3` positive, `0` negative),
- `3` equilibria of type `(2, 2, 1)` (`2` positive, `1` negative),
- `5` equilibria of type `(1, 2, 2)` (`2` positive, `3` negative),
- `2` equilibria of type `(2, 1, 2)` (`0` positive, `2` negative),
- `10` equilibria of type `(2, 2, 2)` (`4` positive, `6` negative),
- `6` equilibria of type `(2, 2, 3)` (`4` positive, `2` negative).

Every coordinate lies in a quadratic extension `ℚ(√D)` for one of the 10 square-free radicands
`D ∈ {1426, 3229, 5561, 10313, 11065, 22809, 117105, 820929, 852721, 7382869}`.
The exact Shapley index sum is `15 * (+1) + 14 * (-1) = +1`.
-/

namespace Nash22n

noncomputable section

private lemma check_fin4 {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ k : Fin 4, P k := by
  intro k
  match k with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

/-! ### Tight Elementary Rational Bounds for the 10 Quadratic Radicands -/

private lemma sqrt1426_sq : Real.sqrt 1426 ^ 2 = 1426 := Real.sq_sqrt (by norm_num)
private lemma sqrt1426_cb : Real.sqrt 1426 ^ 3 = 1426 * Real.sqrt 1426 := by
  rw [pow_succ, sqrt1426_sq]
private lemma sqrt1426_p4 : Real.sqrt 1426 ^ 4 = 2033476 := by
  have h : (4 : ℕ) = 2 + 2 := rfl
  rw [h, pow_add, sqrt1426_sq]; norm_num
private lemma sqrt1426_bounds :
    (37762415 : ℝ) / 1000000 < Real.sqrt 1426 ∧ Real.sqrt 1426 < 37762416 / 1000000 := by
  have h0 : 0 ≤ Real.sqrt 1426 := Real.sqrt_nonneg 1426
  have hsq := sqrt1426_sq
  constructor <;> nlinarith

private lemma sqrt3229_sq : Real.sqrt 3229 ^ 2 = 3229 := Real.sq_sqrt (by norm_num)
private lemma sqrt3229_cb : Real.sqrt 3229 ^ 3 = 3229 * Real.sqrt 3229 := by
  rw [pow_succ, sqrt3229_sq]
private lemma sqrt3229_p4 : Real.sqrt 3229 ^ 4 = 10426441 := by
  have h : (4 : ℕ) = 2 + 2 := rfl
  rw [h, pow_add, sqrt3229_sq]; norm_num
private lemma sqrt3229_bounds :
    (56824290 : ℝ) / 1000000 < Real.sqrt 3229 ∧ Real.sqrt 3229 < 56824291 / 1000000 := by
  have h0 : 0 ≤ Real.sqrt 3229 := Real.sqrt_nonneg 3229
  have hsq := sqrt3229_sq
  constructor <;> nlinarith

private lemma sqrt5561_sq : Real.sqrt 5561 ^ 2 = 5561 := Real.sq_sqrt (by norm_num)
private lemma sqrt5561_cb : Real.sqrt 5561 ^ 3 = 5561 * Real.sqrt 5561 := by
  rw [pow_succ, sqrt5561_sq]
private lemma sqrt5561_p4 : Real.sqrt 5561 ^ 4 = 30924721 := by
  have h : (4 : ℕ) = 2 + 2 := rfl
  rw [h, pow_add, sqrt5561_sq]; norm_num
private lemma sqrt5561_bounds :
    (74572112 : ℝ) / 1000000 < Real.sqrt 5561 ∧ Real.sqrt 5561 < 74572113 / 1000000 := by
  have h0 : 0 ≤ Real.sqrt 5561 := Real.sqrt_nonneg 5561
  have hsq := sqrt5561_sq
  constructor <;> nlinarith

private lemma sqrt10313_sq : Real.sqrt 10313 ^ 2 = 10313 := Real.sq_sqrt (by norm_num)
private lemma sqrt10313_cb : Real.sqrt 10313 ^ 3 = 10313 * Real.sqrt 10313 := by
  rw [pow_succ, sqrt10313_sq]
private lemma sqrt10313_p4 : Real.sqrt 10313 ^ 4 = 106357969 := by
  have h : (4 : ℕ) = 2 + 2 := rfl
  rw [h, pow_add, sqrt10313_sq]; norm_num
private lemma sqrt10313_bounds :
    (101552941 : ℝ) / 1000000 < Real.sqrt 10313 ∧ Real.sqrt 10313 < 101552942 / 1000000 := by
  have h0 : 0 ≤ Real.sqrt 10313 := Real.sqrt_nonneg 10313
  have hsq := sqrt10313_sq
  constructor <;> nlinarith

private lemma sqrt11065_sq : Real.sqrt 11065 ^ 2 = 11065 := Real.sq_sqrt (by norm_num)
private lemma sqrt11065_cb : Real.sqrt 11065 ^ 3 = 11065 * Real.sqrt 11065 := by
  rw [pow_succ, sqrt11065_sq]
private lemma sqrt11065_p4 : Real.sqrt 11065 ^ 4 = 122434225 := by
  have h : (4 : ℕ) = 2 + 2 := rfl
  rw [h, pow_add, sqrt11065_sq]; norm_num
private lemma sqrt11065_bounds :
    (105190303 : ℝ) / 1000000 < Real.sqrt 11065 ∧ Real.sqrt 11065 < 105190304 / 1000000 := by
  have h0 : 0 ≤ Real.sqrt 11065 := Real.sqrt_nonneg 11065
  have hsq := sqrt11065_sq
  constructor <;> nlinarith

private lemma sqrt22809_sq : Real.sqrt 22809 ^ 2 = 22809 := Real.sq_sqrt (by norm_num)
private lemma sqrt22809_cb : Real.sqrt 22809 ^ 3 = 22809 * Real.sqrt 22809 := by
  rw [pow_succ, sqrt22809_sq]
private lemma sqrt22809_p4 : Real.sqrt 22809 ^ 4 = 520250481 := by
  have h : (4 : ℕ) = 2 + 2 := rfl
  rw [h, pow_add, sqrt22809_sq]; norm_num
private lemma sqrt22809_bounds :
    (151026487 : ℝ) / 1000000 < Real.sqrt 22809 ∧ Real.sqrt 22809 < 151026488 / 1000000 := by
  have h0 : 0 ≤ Real.sqrt 22809 := Real.sqrt_nonneg 22809
  have hsq := sqrt22809_sq
  constructor <;> nlinarith

private lemma sqrt117105_sq : Real.sqrt 117105 ^ 2 = 117105 := Real.sq_sqrt (by norm_num)
private lemma sqrt117105_cb : Real.sqrt 117105 ^ 3 = 117105 * Real.sqrt 117105 := by
  rw [pow_succ, sqrt117105_sq]
private lemma sqrt117105_p4 : Real.sqrt 117105 ^ 4 = 13713581025 := by
  have h : (4 : ℕ) = 2 + 2 := rfl
  rw [h, pow_add, sqrt117105_sq]; norm_num
private lemma sqrt117105_bounds :
    (342206078 : ℝ) / 1000000 < Real.sqrt 117105 ∧ Real.sqrt 117105 < 342206079 / 1000000 := by
  have h0 : 0 ≤ Real.sqrt 117105 := Real.sqrt_nonneg 117105
  have hsq := sqrt117105_sq
  constructor <;> nlinarith

private lemma sqrt820929_sq : Real.sqrt 820929 ^ 2 = 820929 := Real.sq_sqrt (by norm_num)
private lemma sqrt820929_cb : Real.sqrt 820929 ^ 3 = 820929 * Real.sqrt 820929 := by
  rw [pow_succ, sqrt820929_sq]
private lemma sqrt820929_p4 : Real.sqrt 820929 ^ 4 = 673924423041 := by
  have h : (4 : ℕ) = 2 + 2 := rfl
  rw [h, pow_add, sqrt820929_sq]; norm_num
private lemma sqrt820929_bounds :
    (906051323 : ℝ) / 1000000 < Real.sqrt 820929 ∧ Real.sqrt 820929 < 906051324 / 1000000 := by
  have h0 : 0 ≤ Real.sqrt 820929 := Real.sqrt_nonneg 820929
  have hsq := sqrt820929_sq
  constructor <;> nlinarith

private lemma sqrt852721_sq : Real.sqrt 852721 ^ 2 = 852721 := Real.sq_sqrt (by norm_num)
private lemma sqrt852721_cb : Real.sqrt 852721 ^ 3 = 852721 * Real.sqrt 852721 := by
  rw [pow_succ, sqrt852721_sq]
private lemma sqrt852721_p4 : Real.sqrt 852721 ^ 4 = 727133103841 := by
  have h : (4 : ℕ) = 2 + 2 := rfl
  rw [h, pow_add, sqrt852721_sq]; norm_num
private lemma sqrt852721_bounds :
    (923428936 : ℝ) / 1000000 < Real.sqrt 852721 ∧ Real.sqrt 852721 < 923428937 / 1000000 := by
  have h0 : 0 ≤ Real.sqrt 852721 := Real.sqrt_nonneg 852721
  have hsq := sqrt852721_sq
  constructor <;> nlinarith

private lemma sqrt7382869_sq : Real.sqrt 7382869 ^ 2 = 7382869 := Real.sq_sqrt (by norm_num)
private lemma sqrt7382869_cb : Real.sqrt 7382869 ^ 3 = 7382869 * Real.sqrt 7382869 := by
  rw [pow_succ, sqrt7382869_sq]
private lemma sqrt7382869_p4 : Real.sqrt 7382869 ^ 4 = 54506754671161 := by
  have h : (4 : ℕ) = 2 + 2 := rfl
  rw [h, pow_add, sqrt7382869_sq]; norm_num
private lemma sqrt7382869_bounds :
    (2717143536 : ℝ) / 1000000 < Real.sqrt 7382869 ∧ Real.sqrt 7382869 < 2717143537 / 1000000 := by
  have h0 : 0 ≤ Real.sqrt 7382869 := Real.sqrt_nonneg 7382869
  have hsq := sqrt7382869_sq
  constructor <;> nlinarith

/-! ### Explicit Closed-Form Coordinates of the 29 Equilibria of `G29` -/

-- eq1: (1,1,1), idx = +1, s2 = [3]
def eq1 : Profile224 := ⟨0, 0, 0, 0, 0, 1⟩

-- eq2: (1,1,1), idx = +1, s2 = [2]
def eq2 : Profile224 := ⟨1, 0, 0, 0, 1, 0⟩

-- eq3: (1,1,1), idx = +1, s2 = [3]
def eq3 : Profile224 := ⟨1, 1, 0, 0, 0, 1⟩

-- eq4: (2,2,1), idx = +1, s2 = [0]
def eq4 : Profile224 := ⟨1 / 30, 6 / 13, 1, 0, 0, 0⟩

-- eq5: (2,2,1), idx = +1, s2 = [1]
def eq5 : Profile224 := ⟨2 / 3, 1 / 4, 0, 1, 0, 0⟩

-- eq6: (2,2,1), idx = -1, s2 = [3]
def eq6 : Profile224 := ⟨39 / 41, 14 / 31, 0, 0, 0, 1⟩

-- eq7: (1,2,2), idx = +1, s2 = [0, 1]
def eq7 : Profile224 := ⟨1, 1 / 3, 1 / 30, 29 / 30, 0, 0⟩

-- eq8: (2,2,2), idx = -1, s2 = [0, 1], √852721
def eq8 : Profile224 :=
  let s := Real.sqrt 852721
  ⟨(1615 + s) / 3504, (8589 - s) / 30950,
   (-886 + s) / 4515, (5401 - s) / 4515,
   0, 0⟩

-- eq9: (1,2,2), idx = +1, s2 = [0, 2]
def eq9 : Profile224 := ⟨0, 6 / 13, 13 / 14, 0, 1 / 14, 0⟩

-- eq10: (1,2,2), idx = -1, s2 = [0, 2]
def eq10 : Profile224 := ⟨1, 2 / 21, 22 / 51, 0, 29 / 51, 0⟩

-- eq11: (2,2,2), idx = -1, s2 = [0, 2], √10313
def eq11 : Profile224 :=
  let s := Real.sqrt 10313
  ⟨(321 - 3 * s) / 1420, (8517 + 15 * s) / 21916,
   (433 + 3 * s) / 776, 0,
   (343 - 3 * s) / 776, 0⟩

-- eq12: (2,1,2), idx = -1, s2 = [0, 3]
def eq12 : Profile224 := ⟨32 / 61, 1, 17 / 31, 0, 0, 14 / 31⟩

-- eq13: (2,2,2), idx = -1, s2 = [0, 3], √5561
def eq13 : Profile224 :=
  let s := Real.sqrt 5561
  ⟨(2773 - s) / 5536, (495 - s) / 809,
   (2941 + s) / 5176, 0,
   0, (2235 - s) / 5176⟩

-- eq14: (2,2,2), idx = +1, s2 = [0, 3], √5561
def eq14 : Profile224 :=
  let s := Real.sqrt 5561
  ⟨(2773 + s) / 5536, (495 + s) / 809,
   (2941 - s) / 5176, 0,
   0, (2235 + s) / 5176⟩

-- eq15: (2,1,2), idx = -1, s2 = [1, 2]
def eq15 : Profile224 := ⟨5 / 12, 0, 0, 3 / 13, 10 / 13, 0⟩

-- eq16: (2,2,2), idx = -1, s2 = [1, 2], √820929
def eq16 : Profile224 :=
  let s := Real.sqrt 820929
  ⟨(5465 + s) / 12062, (2205 + s) / 12396,
   0, (1431 + s) / 2514,
   (1083 - s) / 2514, 0⟩

-- eq17: (2,2,2), idx = +1, s2 = [1, 2], √820929
def eq17 : Profile224 :=
  let s := Real.sqrt 820929
  ⟨(5465 - s) / 12062, (2205 - s) / 12396,
   0, (1431 - s) / 2514,
   (1083 + s) / 2514, 0⟩

-- eq18: (1,2,2), idx = -1, s2 = [1, 3]
def eq18 : Profile224 := ⟨1, 11 / 30, 0, 2 / 3, 0, 1 / 3⟩

-- eq19: (2,2,2), idx = -1, s2 = [1, 3], √7382869
def eq19 : Profile224 :=
  let s := Real.sqrt 7382869
  ⟨(9247 - s) / 12226, (15811 - s) / 50946,
   0, (9575 + s) / 12578,
   0, (3003 - s) / 12578⟩

-- eq20: (2,2,2), idx = +1, s2 = [1, 3], √7382869
def eq20 : Profile224 :=
  let s := Real.sqrt 7382869
  ⟨(9247 + s) / 12226, (15811 + s) / 50946,
   0, (9575 - s) / 12578,
   0, (3003 + s) / 12578⟩

-- eq21: (1,2,2), idx = -1, s2 = [2, 3]
def eq21 : Profile224 := ⟨0, 4 / 13, 0, 0, 3 / 4, 1 / 4⟩

-- eq22: (2,2,2), idx = -1, s2 = [2, 3], √117105
def eq22 : Profile224 :=
  let s := Real.sqrt 117105
  ⟨(12739 + s) / 37348, (2783 + s) / 17576,
   0, 0,
   (29271 + s) / 30504, (1233 - s) / 30504⟩

-- eq23: (2,2,2), idx = +1, s2 = [2, 3], √117105
def eq23 : Profile224 :=
  let s := Real.sqrt 117105
  ⟨(12739 - s) / 37348, (2783 - s) / 17576,
   0, 0,
   (29271 - s) / 30504, (1233 + s) / 30504⟩

-- eq24: (2,2,3), idx = +1, s2 = [0, 1, 2], √22809
def eq24 : Profile224 :=
  let s := Real.sqrt 22809
  ⟨(733 + s) / 1180, (777 - s) / 3090,
   (136681827 - 657213 * s) / 363658514, (-444448857 + 8316229 * s) / 1090975542,
   (562689459 - 3172295 * s) / 545487771, 0⟩

-- eq25: (2,2,3), idx = -1, s2 = [0, 1, 3], √11065
def eq25 : Profile224 :=
  let s := Real.sqrt 11065
  ⟨(587 + s) / 772, (1085 + s) / 3390,
   (9631598 - 53495 * s) / 81157569, (29953107 - 2369 * s) / 54105046,
   0, (53192621 + 114097 * s) / 162315138⟩

-- eq26: (2,2,3), idx = +1, s2 = [0, 1, 3], √11065
def eq26 : Profile224 :=
  let s := Real.sqrt 11065
  ⟨(587 - s) / 772, (1085 - s) / 3390,
   (9631598 + 53495 * s) / 81157569, (29953107 + 2369 * s) / 54105046,
   0, (53192621 - 114097 * s) / 162315138⟩

-- eq27: (2,2,3), idx = +1, s2 = [0, 2, 3], √1426
def eq27 : Profile224 :=
  let s := Real.sqrt 1426
  ⟨(162 - 2 * s) / 395, (370 + 2 * s) / 1131,
   (4282386538 + 4842725 * s) / 10054998204, 0,
   (271510378 + 1731920 * s) / 837916517, (2514487130 - 25625765 * s) / 10054998204⟩

-- eq28: (2,2,3), idx = -1, s2 = [1, 2, 3], √3229
def eq28 : Profile224 :=
  let s := Real.sqrt 3229
  ⟨(251 - s) / 586, (191 - s) / 978,
   0, (1151011811 - 20228575 * s) / 2436095466,
   (605618012 + 9643244 * s) / 1218047733, (24615877 + 314029 * s) / 812031822⟩

-- eq29: (2,2,3), idx = +1, s2 = [1, 2, 3], √3229
def eq29 : Profile224 :=
  let s := Real.sqrt 3229
  ⟨(251 + s) / 586, (191 + s) / 978,
   0, (1151011811 + 20228575 * s) / 2436095466,
   (605618012 - 9643244 * s) / 1218047733, (24615877 - 314029 * s) / 812031822⟩

/-! ### Certification of All 29 Strictly Regular Equilibria (`eq1`–`eq29`) -/

theorem eq1_cert : G29.IsStrictRegularNashEq eq1 ∧ G29.supportNegJacDet eq1 > 0 := by
  have hm0 : decide (0 < eq1.x ∧ eq1.x < 1) = false := by
    exact decide_eq_false (by unfold eq1; norm_num)
  have hm1 : decide (0 < eq1.y ∧ eq1.y < 1) = false := by
    exact decide_eq_false (by unfold eq1; norm_num)
  have hz0 : decide (0 < eq1.z 0) = false := by
    exact decide_eq_false (by unfold eq1 Profile224.z; norm_num)
  have hz1 : decide (0 < eq1.z 1) = false := by
    exact decide_eq_false (by unfold eq1 Profile224.z; norm_num)
  have hz2 : decide (0 < eq1.z 2) = false := by
    exact decide_eq_false (by unfold eq1 Profile224.z; norm_num)
  have hz3 : decide (0 < eq1.z 3) = true := by
    exact decide_eq_true (by unfold eq1 Profile224.z; norm_num)
  have hdet : G29.supportNegJacDet eq1 > 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    norm_num
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_gt hdet⟩, hdet⟩
  all_goals simp only [Profile224.Valid, Profile224.z, Game224.payoff2, G29_evalD0, G29_evalD1,
    G29_evalU2_0, G29_evalU2_1, G29_evalU2_2, G29_evalU2_3]
  all_goals unfold eq1
  all_goals norm_num

theorem eq2_cert : G29.IsStrictRegularNashEq eq2 ∧ G29.supportNegJacDet eq2 > 0 := by
  have hm0 : decide (0 < eq2.x ∧ eq2.x < 1) = false := by
    exact decide_eq_false (by unfold eq2; norm_num)
  have hm1 : decide (0 < eq2.y ∧ eq2.y < 1) = false := by
    exact decide_eq_false (by unfold eq2; norm_num)
  have hz0 : decide (0 < eq2.z 0) = false := by
    exact decide_eq_false (by unfold eq2 Profile224.z; norm_num)
  have hz1 : decide (0 < eq2.z 1) = false := by
    exact decide_eq_false (by unfold eq2 Profile224.z; norm_num)
  have hz2 : decide (0 < eq2.z 2) = true := by
    exact decide_eq_true (by unfold eq2 Profile224.z; norm_num)
  have hz3 : decide (0 < eq2.z 3) = false := by
    exact decide_eq_false (by unfold eq2 Profile224.z; norm_num)
  have hdet : G29.supportNegJacDet eq2 > 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    norm_num
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_gt hdet⟩, hdet⟩
  all_goals simp only [Profile224.Valid, Profile224.z, Game224.payoff2, G29_evalD0, G29_evalD1,
    G29_evalU2_0, G29_evalU2_1, G29_evalU2_2, G29_evalU2_3]
  all_goals unfold eq2
  all_goals norm_num

theorem eq3_cert : G29.IsStrictRegularNashEq eq3 ∧ G29.supportNegJacDet eq3 > 0 := by
  have hm0 : decide (0 < eq3.x ∧ eq3.x < 1) = false := by
    exact decide_eq_false (by unfold eq3; norm_num)
  have hm1 : decide (0 < eq3.y ∧ eq3.y < 1) = false := by
    exact decide_eq_false (by unfold eq3; norm_num)
  have hz0 : decide (0 < eq3.z 0) = false := by
    exact decide_eq_false (by unfold eq3 Profile224.z; norm_num)
  have hz1 : decide (0 < eq3.z 1) = false := by
    exact decide_eq_false (by unfold eq3 Profile224.z; norm_num)
  have hz2 : decide (0 < eq3.z 2) = false := by
    exact decide_eq_false (by unfold eq3 Profile224.z; norm_num)
  have hz3 : decide (0 < eq3.z 3) = true := by
    exact decide_eq_true (by unfold eq3 Profile224.z; norm_num)
  have hdet : G29.supportNegJacDet eq3 > 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    norm_num
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_gt hdet⟩, hdet⟩
  all_goals simp only [Profile224.Valid, Profile224.z, Game224.payoff2, G29_evalD0, G29_evalD1,
    G29_evalU2_0, G29_evalU2_1, G29_evalU2_2, G29_evalU2_3]
  all_goals unfold eq3
  all_goals norm_num

theorem eq4_cert : G29.IsStrictRegularNashEq eq4 ∧ G29.supportNegJacDet eq4 > 0 := by
  have hm0 : decide (0 < eq4.x ∧ eq4.x < 1) = true := by
    exact decide_eq_true ⟨by unfold eq4; norm_num, by unfold eq4; norm_num⟩
  have hm1 : decide (0 < eq4.y ∧ eq4.y < 1) = true := by
    exact decide_eq_true ⟨by unfold eq4; norm_num, by unfold eq4; norm_num⟩
  have hz0 : decide (0 < eq4.z 0) = true := by
    exact decide_eq_true (by unfold eq4 Profile224.z; norm_num)
  have hz1 : decide (0 < eq4.z 1) = false := by
    exact decide_eq_false (by unfold eq4 Profile224.z; norm_num)
  have hz2 : decide (0 < eq4.z 2) = false := by
    exact decide_eq_false (by unfold eq4 Profile224.z; norm_num)
  have hz3 : decide (0 < eq4.z 3) = false := by
    exact decide_eq_false (by unfold eq4 Profile224.z; norm_num)
  have hdet : G29.supportNegJacDet eq4 > 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq4 G29 G29_d0 G29_d1 G29_u2
    norm_num
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_gt hdet⟩, hdet⟩
  all_goals simp only [Profile224.Valid, Profile224.z, Game224.payoff2, G29_evalD0, G29_evalD1,
    G29_evalU2_0, G29_evalU2_1, G29_evalU2_2, G29_evalU2_3]
  all_goals unfold eq4
  all_goals norm_num

theorem eq5_cert : G29.IsStrictRegularNashEq eq5 ∧ G29.supportNegJacDet eq5 > 0 := by
  have hm0 : decide (0 < eq5.x ∧ eq5.x < 1) = true := by
    exact decide_eq_true ⟨by unfold eq5; norm_num, by unfold eq5; norm_num⟩
  have hm1 : decide (0 < eq5.y ∧ eq5.y < 1) = true := by
    exact decide_eq_true ⟨by unfold eq5; norm_num, by unfold eq5; norm_num⟩
  have hz0 : decide (0 < eq5.z 0) = false := by
    exact decide_eq_false (by unfold eq5 Profile224.z; norm_num)
  have hz1 : decide (0 < eq5.z 1) = true := by
    exact decide_eq_true (by unfold eq5 Profile224.z; norm_num)
  have hz2 : decide (0 < eq5.z 2) = false := by
    exact decide_eq_false (by unfold eq5 Profile224.z; norm_num)
  have hz3 : decide (0 < eq5.z 3) = false := by
    exact decide_eq_false (by unfold eq5 Profile224.z; norm_num)
  have hdet : G29.supportNegJacDet eq5 > 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq5 G29 G29_d0 G29_d1 G29_u2
    norm_num
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_gt hdet⟩, hdet⟩
  all_goals simp only [Profile224.Valid, Profile224.z, Game224.payoff2, G29_evalD0, G29_evalD1,
    G29_evalU2_0, G29_evalU2_1, G29_evalU2_2, G29_evalU2_3]
  all_goals unfold eq5
  all_goals norm_num

theorem eq6_cert : G29.IsStrictRegularNashEq eq6 ∧ G29.supportNegJacDet eq6 < 0 := by
  have hm0 : decide (0 < eq6.x ∧ eq6.x < 1) = true := by
    exact decide_eq_true ⟨by unfold eq6; norm_num, by unfold eq6; norm_num⟩
  have hm1 : decide (0 < eq6.y ∧ eq6.y < 1) = true := by
    exact decide_eq_true ⟨by unfold eq6; norm_num, by unfold eq6; norm_num⟩
  have hz0 : decide (0 < eq6.z 0) = false := by
    exact decide_eq_false (by unfold eq6 Profile224.z; norm_num)
  have hz1 : decide (0 < eq6.z 1) = false := by
    exact decide_eq_false (by unfold eq6 Profile224.z; norm_num)
  have hz2 : decide (0 < eq6.z 2) = false := by
    exact decide_eq_false (by unfold eq6 Profile224.z; norm_num)
  have hz3 : decide (0 < eq6.z 3) = true := by
    exact decide_eq_true (by unfold eq6 Profile224.z; norm_num)
  have hdet : G29.supportNegJacDet eq6 < 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq6 G29 G29_d0 G29_d1 G29_u2
    norm_num
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_lt hdet⟩, hdet⟩
  all_goals simp only [Profile224.Valid, Profile224.z, Game224.payoff2, G29_evalD0, G29_evalD1,
    G29_evalU2_0, G29_evalU2_1, G29_evalU2_2, G29_evalU2_3]
  all_goals unfold eq6
  all_goals norm_num

theorem eq7_cert : G29.IsStrictRegularNashEq eq7 ∧ G29.supportNegJacDet eq7 > 0 := by
  have hm0 : decide (0 < eq7.x ∧ eq7.x < 1) = false := by
    exact decide_eq_false (by unfold eq7; norm_num)
  have hm1 : decide (0 < eq7.y ∧ eq7.y < 1) = true := by
    exact decide_eq_true ⟨by unfold eq7; norm_num, by unfold eq7; norm_num⟩
  have hz0 : decide (0 < eq7.z 0) = true := by
    exact decide_eq_true (by unfold eq7 Profile224.z; norm_num)
  have hz1 : decide (0 < eq7.z 1) = true := by
    exact decide_eq_true (by unfold eq7 Profile224.z; norm_num)
  have hz2 : decide (0 < eq7.z 2) = false := by
    exact decide_eq_false (by unfold eq7 Profile224.z; norm_num)
  have hz3 : decide (0 < eq7.z 3) = false := by
    exact decide_eq_false (by unfold eq7 Profile224.z; norm_num)
  have hdet : G29.supportNegJacDet eq7 > 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq7 G29 G29_d0 G29_d1 G29_u2
    norm_num
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_gt hdet⟩, hdet⟩
  all_goals simp only [Profile224.Valid, Profile224.z, Game224.payoff2, G29_evalD0, G29_evalD1,
    G29_evalU2_0, G29_evalU2_1, G29_evalU2_2, G29_evalU2_3]
  all_goals unfold eq7
  all_goals norm_num

theorem eq8_cert : G29.IsStrictRegularNashEq eq8 ∧ G29.supportNegJacDet eq8 < 0 := by
  obtain ⟨hlo, hhi⟩ := sqrt852721_bounds
  have hsq := sqrt852721_sq
  have hcb := sqrt852721_cb
  have hp4 := sqrt852721_p4
  have hd0 : G29.evalD0 eq8 = 0 := by
    rw [G29_evalD0]; unfold eq8; dsimp; ring_nf; rw [hsq]; ring
  have hd1 : G29.evalD1 eq8 = 0 := by
    rw [G29_evalD1]; unfold eq8; dsimp; ring_nf; rw [hsq]; ring
  have hu1 : G29.evalU2 eq8 1 = G29.evalU2 eq8 0 := by
    rw [G29_evalU2_1, G29_evalU2_0]; unfold eq8; dsimp; ring_nf; rw [hsq]; ring
  have hu2_lt : G29.evalU2 eq8 2 < G29.evalU2 eq8 0 := by
    rw [G29_evalU2_2, G29_evalU2_0]; unfold eq8; dsimp; ring_nf; rw [hsq]; linarith
  have hu3_lt : G29.evalU2 eq8 3 < G29.evalU2 eq8 0 := by
    rw [G29_evalU2_3, G29_evalU2_0]; unfold eq8; dsimp; ring_nf; rw [hsq]; linarith
  have hp2 : G29.payoff2 eq8 = G29.evalU2 eq8 0 := by
    unfold Game224.payoff2; rw [hu1]; unfold eq8; dsimp; ring
  have hm0 : decide (0 < eq8.x ∧ eq8.x < 1) = true :=
    decide_eq_true ⟨by unfold eq8; dsimp; linarith, by unfold eq8; dsimp; linarith⟩
  have hm1 : decide (0 < eq8.y ∧ eq8.y < 1) = true :=
    decide_eq_true ⟨by unfold eq8; dsimp; linarith, by unfold eq8; dsimp; linarith⟩
  have hz0 : decide (0 < eq8.z 0) = true :=
    decide_eq_true (by unfold eq8 Profile224.z; dsimp; linarith)
  have hz1 : decide (0 < eq8.z 1) = true :=
    decide_eq_true (by unfold eq8 Profile224.z; dsimp; linarith)
  have hz2 : decide (0 < eq8.z 2) = false :=
    decide_eq_false (by unfold eq8 Profile224.z; norm_num)
  have hz3 : decide (0 < eq8.z 3) = false :=
    decide_eq_false (by unfold eq8 Profile224.z; norm_num)
  have hdet : G29.supportNegJacDet eq8 < 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq8 G29 G29_d0 G29_d1 G29_u2
    dsimp only
    ring_nf; linarith
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_lt hdet⟩, hdet⟩
  · unfold Profile224.Valid eq8; dsimp; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h; unfold eq8 at h; dsimp at h; linarith
  · intro h; unfold eq8 at h; dsimp at h; linarith
  · intro _; exact hd0
  · intro h; unfold eq8 at h; dsimp at h; linarith
  · intro h; unfold eq8 at h; dsimp at h; linarith
  · intro _; exact hd1
  · rw [hp2]
  · rw [hp2, hu1]
  · rw [hp2]; exact le_of_lt hu2_lt
  · rw [hp2]; exact le_of_lt hu3_lt
  · intro h; unfold eq8 at h; dsimp at h; linarith
  · intro h; unfold eq8 at h; dsimp at h; linarith
  · intro h; unfold eq8 at h; dsimp at h; linarith
  · intro h; unfold eq8 at h; dsimp at h; linarith
  · intro h; unfold eq8 Profile224.z at h; dsimp at h; linarith
  · intro h; unfold eq8 Profile224.z at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu2_lt
  · intro _; rw [hp2]; exact hu3_lt

theorem eq9_cert : G29.IsStrictRegularNashEq eq9 ∧ G29.supportNegJacDet eq9 > 0 := by
  have hm0 : decide (0 < eq9.x ∧ eq9.x < 1) = false := by
    exact decide_eq_false (by unfold eq9; norm_num)
  have hm1 : decide (0 < eq9.y ∧ eq9.y < 1) = true := by
    exact decide_eq_true ⟨by unfold eq9; norm_num, by unfold eq9; norm_num⟩
  have hz0 : decide (0 < eq9.z 0) = true := by
    exact decide_eq_true (by unfold eq9 Profile224.z; norm_num)
  have hz1 : decide (0 < eq9.z 1) = false := by
    exact decide_eq_false (by unfold eq9 Profile224.z; norm_num)
  have hz2 : decide (0 < eq9.z 2) = true := by
    exact decide_eq_true (by unfold eq9 Profile224.z; norm_num)
  have hz3 : decide (0 < eq9.z 3) = false := by
    exact decide_eq_false (by unfold eq9 Profile224.z; norm_num)
  have hdet : G29.supportNegJacDet eq9 > 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq9 G29 G29_d0 G29_d1 G29_u2
    norm_num
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_gt hdet⟩, hdet⟩
  all_goals simp only [Profile224.Valid, Profile224.z, Game224.payoff2, G29_evalD0, G29_evalD1,
    G29_evalU2_0, G29_evalU2_1, G29_evalU2_2, G29_evalU2_3]
  all_goals unfold eq9
  all_goals norm_num

theorem eq10_cert : G29.IsStrictRegularNashEq eq10 ∧ G29.supportNegJacDet eq10 < 0 := by
  have hm0 : decide (0 < eq10.x ∧ eq10.x < 1) = false := by
    exact decide_eq_false (by unfold eq10; norm_num)
  have hm1 : decide (0 < eq10.y ∧ eq10.y < 1) = true := by
    exact decide_eq_true ⟨by unfold eq10; norm_num, by unfold eq10; norm_num⟩
  have hz0 : decide (0 < eq10.z 0) = true := by
    exact decide_eq_true (by unfold eq10 Profile224.z; norm_num)
  have hz1 : decide (0 < eq10.z 1) = false := by
    exact decide_eq_false (by unfold eq10 Profile224.z; norm_num)
  have hz2 : decide (0 < eq10.z 2) = true := by
    exact decide_eq_true (by unfold eq10 Profile224.z; norm_num)
  have hz3 : decide (0 < eq10.z 3) = false := by
    exact decide_eq_false (by unfold eq10 Profile224.z; norm_num)
  have hdet : G29.supportNegJacDet eq10 < 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq10 G29 G29_d0 G29_d1 G29_u2
    norm_num
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_lt hdet⟩, hdet⟩
  all_goals simp only [Profile224.Valid, Profile224.z, Game224.payoff2, G29_evalD0, G29_evalD1,
    G29_evalU2_0, G29_evalU2_1, G29_evalU2_2, G29_evalU2_3]
  all_goals unfold eq10
  all_goals norm_num

theorem eq11_cert : G29.IsStrictRegularNashEq eq11 ∧ G29.supportNegJacDet eq11 < 0 := by
  obtain ⟨hlo, hhi⟩ := sqrt10313_bounds
  have hsq := sqrt10313_sq
  have hcb := sqrt10313_cb
  have hp4 := sqrt10313_p4
  have hd0 : G29.evalD0 eq11 = 0 := by
    rw [G29_evalD0]; unfold eq11; dsimp; ring_nf; rw [hsq]; ring
  have hd1 : G29.evalD1 eq11 = 0 := by
    rw [G29_evalD1]; unfold eq11; dsimp; ring_nf; rw [hsq]; ring
  have hu2 : G29.evalU2 eq11 2 = G29.evalU2 eq11 0 := by
    rw [G29_evalU2_2, G29_evalU2_0]; unfold eq11; dsimp; ring_nf; rw [hsq]; ring
  have hu1_lt : G29.evalU2 eq11 1 < G29.evalU2 eq11 0 := by
    rw [G29_evalU2_1, G29_evalU2_0]; unfold eq11; dsimp; ring_nf; rw [hsq]; linarith
  have hu3_lt : G29.evalU2 eq11 3 < G29.evalU2 eq11 0 := by
    rw [G29_evalU2_3, G29_evalU2_0]; unfold eq11; dsimp; ring_nf; rw [hsq]; linarith
  have hp2 : G29.payoff2 eq11 = G29.evalU2 eq11 0 := by
    unfold Game224.payoff2; rw [hu2]; unfold eq11; dsimp; ring
  have hm0 : decide (0 < eq11.x ∧ eq11.x < 1) = true :=
    decide_eq_true ⟨by unfold eq11; dsimp; linarith, by unfold eq11; dsimp; linarith⟩
  have hm1 : decide (0 < eq11.y ∧ eq11.y < 1) = true :=
    decide_eq_true ⟨by unfold eq11; dsimp; linarith, by unfold eq11; dsimp; linarith⟩
  have hz0 : decide (0 < eq11.z 0) = true :=
    decide_eq_true (by unfold eq11 Profile224.z; dsimp; linarith)
  have hz1 : decide (0 < eq11.z 1) = false :=
    decide_eq_false (by unfold eq11 Profile224.z; norm_num)
  have hz2 : decide (0 < eq11.z 2) = true :=
    decide_eq_true (by unfold eq11 Profile224.z; dsimp; linarith)
  have hz3 : decide (0 < eq11.z 3) = false :=
    decide_eq_false (by unfold eq11 Profile224.z; norm_num)
  have hdet : G29.supportNegJacDet eq11 < 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq11 G29 G29_d0 G29_d1 G29_u2
    dsimp only
    ring_nf; linarith
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_lt hdet⟩, hdet⟩
  · unfold Profile224.Valid eq11; dsimp; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h; unfold eq11 at h; dsimp at h; linarith
  · intro h; unfold eq11 at h; dsimp at h; linarith
  · intro _; exact hd0
  · intro h; unfold eq11 at h; dsimp at h; linarith
  · intro h; unfold eq11 at h; dsimp at h; linarith
  · intro _; exact hd1
  · rw [hp2]
  · rw [hp2]; exact le_of_lt hu1_lt
  · rw [hp2, hu2]
  · rw [hp2]; exact le_of_lt hu3_lt
  · intro h; unfold eq11 at h; dsimp at h; linarith
  · intro h; unfold eq11 at h; dsimp at h; linarith
  · intro h; unfold eq11 at h; dsimp at h; linarith
  · intro h; unfold eq11 at h; dsimp at h; linarith
  · intro h; unfold eq11 Profile224.z at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu1_lt
  · intro h; unfold eq11 Profile224.z at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu3_lt

theorem eq12_cert : G29.IsStrictRegularNashEq eq12 ∧ G29.supportNegJacDet eq12 < 0 := by
  have hm0 : decide (0 < eq12.x ∧ eq12.x < 1) = true := by
    exact decide_eq_true ⟨by unfold eq12; norm_num, by unfold eq12; norm_num⟩
  have hm1 : decide (0 < eq12.y ∧ eq12.y < 1) = false := by
    exact decide_eq_false (by unfold eq12; norm_num)
  have hz0 : decide (0 < eq12.z 0) = true := by
    exact decide_eq_true (by unfold eq12 Profile224.z; norm_num)
  have hz1 : decide (0 < eq12.z 1) = false := by
    exact decide_eq_false (by unfold eq12 Profile224.z; norm_num)
  have hz2 : decide (0 < eq12.z 2) = false := by
    exact decide_eq_false (by unfold eq12 Profile224.z; norm_num)
  have hz3 : decide (0 < eq12.z 3) = true := by
    exact decide_eq_true (by unfold eq12 Profile224.z; norm_num)
  have hdet : G29.supportNegJacDet eq12 < 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq12 G29 G29_d0 G29_d1 G29_u2
    norm_num
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_lt hdet⟩, hdet⟩
  all_goals simp only [Profile224.Valid, Profile224.z, Game224.payoff2, G29_evalD0, G29_evalD1,
    G29_evalU2_0, G29_evalU2_1, G29_evalU2_2, G29_evalU2_3]
  all_goals unfold eq12
  all_goals norm_num

theorem eq13_cert : G29.IsStrictRegularNashEq eq13 ∧ G29.supportNegJacDet eq13 < 0 := by
  obtain ⟨hlo, hhi⟩ := sqrt5561_bounds
  have hsq := sqrt5561_sq
  have hcb := sqrt5561_cb
  have hp4 := sqrt5561_p4
  have hd0 : G29.evalD0 eq13 = 0 := by
    rw [G29_evalD0]; unfold eq13; dsimp; ring_nf; rw [hsq]; ring
  have hd1 : G29.evalD1 eq13 = 0 := by
    rw [G29_evalD1]; unfold eq13; dsimp; ring_nf; rw [hsq]; ring
  have hu3 : G29.evalU2 eq13 3 = G29.evalU2 eq13 0 := by
    rw [G29_evalU2_3, G29_evalU2_0]; unfold eq13; dsimp; ring_nf; rw [hsq]; ring
  have hu1_lt : G29.evalU2 eq13 1 < G29.evalU2 eq13 0 := by
    rw [G29_evalU2_1, G29_evalU2_0]; unfold eq13; dsimp; ring_nf; rw [hsq]; linarith
  have hu2_lt : G29.evalU2 eq13 2 < G29.evalU2 eq13 0 := by
    rw [G29_evalU2_2, G29_evalU2_0]; unfold eq13; dsimp; ring_nf; rw [hsq]; linarith
  have hp2 : G29.payoff2 eq13 = G29.evalU2 eq13 0 := by
    unfold Game224.payoff2; rw [hu3]; unfold eq13; dsimp; ring
  have hm0 : decide (0 < eq13.x ∧ eq13.x < 1) = true :=
    decide_eq_true ⟨by unfold eq13; dsimp; linarith, by unfold eq13; dsimp; linarith⟩
  have hm1 : decide (0 < eq13.y ∧ eq13.y < 1) = true :=
    decide_eq_true ⟨by unfold eq13; dsimp; linarith, by unfold eq13; dsimp; linarith⟩
  have hz0 : decide (0 < eq13.z 0) = true :=
    decide_eq_true (by unfold eq13 Profile224.z; dsimp; linarith)
  have hz1 : decide (0 < eq13.z 1) = false :=
    decide_eq_false (by unfold eq13 Profile224.z; norm_num)
  have hz2 : decide (0 < eq13.z 2) = false :=
    decide_eq_false (by unfold eq13 Profile224.z; norm_num)
  have hz3 : decide (0 < eq13.z 3) = true :=
    decide_eq_true (by unfold eq13 Profile224.z; dsimp; linarith)
  have hdet : G29.supportNegJacDet eq13 < 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq13 G29 G29_d0 G29_d1 G29_u2
    dsimp only
    ring_nf; linarith
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_lt hdet⟩, hdet⟩
  · unfold Profile224.Valid eq13; dsimp; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h; unfold eq13 at h; dsimp at h; linarith
  · intro h; unfold eq13 at h; dsimp at h; linarith
  · intro _; exact hd0
  · intro h; unfold eq13 at h; dsimp at h; linarith
  · intro h; unfold eq13 at h; dsimp at h; linarith
  · intro _; exact hd1
  · rw [hp2]
  · rw [hp2]; exact le_of_lt hu1_lt
  · rw [hp2]; exact le_of_lt hu2_lt
  · rw [hp2, hu3]
  · intro h; unfold eq13 at h; dsimp at h; linarith
  · intro h; unfold eq13 at h; dsimp at h; linarith
  · intro h; unfold eq13 at h; dsimp at h; linarith
  · intro h; unfold eq13 at h; dsimp at h; linarith
  · intro h; unfold eq13 Profile224.z at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu1_lt
  · intro _; rw [hp2]; exact hu2_lt
  · intro h; unfold eq13 Profile224.z at h; dsimp at h; linarith

theorem eq14_cert : G29.IsStrictRegularNashEq eq14 ∧ G29.supportNegJacDet eq14 > 0 := by
  obtain ⟨hlo, hhi⟩ := sqrt5561_bounds
  have hsq := sqrt5561_sq
  have hcb := sqrt5561_cb
  have hp4 := sqrt5561_p4
  have hd0 : G29.evalD0 eq14 = 0 := by
    rw [G29_evalD0]; unfold eq14; dsimp; ring_nf; rw [hsq]; ring
  have hd1 : G29.evalD1 eq14 = 0 := by
    rw [G29_evalD1]; unfold eq14; dsimp; ring_nf; rw [hsq]; ring
  have hu3 : G29.evalU2 eq14 3 = G29.evalU2 eq14 0 := by
    rw [G29_evalU2_3, G29_evalU2_0]; unfold eq14; dsimp; ring_nf; rw [hsq]; ring
  have hu1_lt : G29.evalU2 eq14 1 < G29.evalU2 eq14 0 := by
    rw [G29_evalU2_1, G29_evalU2_0]; unfold eq14; dsimp; ring_nf; rw [hsq]; linarith
  have hu2_lt : G29.evalU2 eq14 2 < G29.evalU2 eq14 0 := by
    rw [G29_evalU2_2, G29_evalU2_0]; unfold eq14; dsimp; ring_nf; rw [hsq]; linarith
  have hp2 : G29.payoff2 eq14 = G29.evalU2 eq14 0 := by
    unfold Game224.payoff2; rw [hu3]; unfold eq14; dsimp; ring
  have hm0 : decide (0 < eq14.x ∧ eq14.x < 1) = true :=
    decide_eq_true ⟨by unfold eq14; dsimp; linarith, by unfold eq14; dsimp; linarith⟩
  have hm1 : decide (0 < eq14.y ∧ eq14.y < 1) = true :=
    decide_eq_true ⟨by unfold eq14; dsimp; linarith, by unfold eq14; dsimp; linarith⟩
  have hz0 : decide (0 < eq14.z 0) = true :=
    decide_eq_true (by unfold eq14 Profile224.z; dsimp; linarith)
  have hz1 : decide (0 < eq14.z 1) = false :=
    decide_eq_false (by unfold eq14 Profile224.z; norm_num)
  have hz2 : decide (0 < eq14.z 2) = false :=
    decide_eq_false (by unfold eq14 Profile224.z; norm_num)
  have hz3 : decide (0 < eq14.z 3) = true :=
    decide_eq_true (by unfold eq14 Profile224.z; dsimp; linarith)
  have hdet : G29.supportNegJacDet eq14 > 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq14 G29 G29_d0 G29_d1 G29_u2
    dsimp only
    ring_nf; linarith
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_gt hdet⟩, hdet⟩
  · unfold Profile224.Valid eq14; dsimp; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h; unfold eq14 at h; dsimp at h; linarith
  · intro h; unfold eq14 at h; dsimp at h; linarith
  · intro _; exact hd0
  · intro h; unfold eq14 at h; dsimp at h; linarith
  · intro h; unfold eq14 at h; dsimp at h; linarith
  · intro _; exact hd1
  · rw [hp2]
  · rw [hp2]; exact le_of_lt hu1_lt
  · rw [hp2]; exact le_of_lt hu2_lt
  · rw [hp2, hu3]
  · intro h; unfold eq14 at h; dsimp at h; linarith
  · intro h; unfold eq14 at h; dsimp at h; linarith
  · intro h; unfold eq14 at h; dsimp at h; linarith
  · intro h; unfold eq14 at h; dsimp at h; linarith
  · intro h; unfold eq14 Profile224.z at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu1_lt
  · intro _; rw [hp2]; exact hu2_lt
  · intro h; unfold eq14 Profile224.z at h; dsimp at h; linarith

theorem eq15_cert : G29.IsStrictRegularNashEq eq15 ∧ G29.supportNegJacDet eq15 < 0 := by
  have hm0 : decide (0 < eq15.x ∧ eq15.x < 1) = true := by
    exact decide_eq_true ⟨by unfold eq15; norm_num, by unfold eq15; norm_num⟩
  have hm1 : decide (0 < eq15.y ∧ eq15.y < 1) = false := by
    exact decide_eq_false (by unfold eq15; norm_num)
  have hz0 : decide (0 < eq15.z 0) = false := by
    exact decide_eq_false (by unfold eq15 Profile224.z; norm_num)
  have hz1 : decide (0 < eq15.z 1) = true := by
    exact decide_eq_true (by unfold eq15 Profile224.z; norm_num)
  have hz2 : decide (0 < eq15.z 2) = true := by
    exact decide_eq_true (by unfold eq15 Profile224.z; norm_num)
  have hz3 : decide (0 < eq15.z 3) = false := by
    exact decide_eq_false (by unfold eq15 Profile224.z; norm_num)
  have hdet : G29.supportNegJacDet eq15 < 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq15 G29 G29_d0 G29_d1 G29_u2
    norm_num
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_lt hdet⟩, hdet⟩
  all_goals simp only [Profile224.Valid, Profile224.z, Game224.payoff2, G29_evalD0, G29_evalD1,
    G29_evalU2_0, G29_evalU2_1, G29_evalU2_2, G29_evalU2_3]
  all_goals unfold eq15
  all_goals norm_num

theorem eq16_cert : G29.IsStrictRegularNashEq eq16 ∧ G29.supportNegJacDet eq16 < 0 := by
  obtain ⟨hlo, hhi⟩ := sqrt820929_bounds
  have hsq := sqrt820929_sq
  have hcb := sqrt820929_cb
  have hp4 := sqrt820929_p4
  have hd0 : G29.evalD0 eq16 = 0 := by
    rw [G29_evalD0]; unfold eq16; dsimp; ring_nf; rw [hsq]; ring
  have hd1 : G29.evalD1 eq16 = 0 := by
    rw [G29_evalD1]; unfold eq16; dsimp; ring_nf; rw [hsq]; ring
  have hu2 : G29.evalU2 eq16 2 = G29.evalU2 eq16 1 := by
    rw [G29_evalU2_2, G29_evalU2_1]; unfold eq16; dsimp; ring_nf; rw [hsq]; ring
  have hu0_lt : G29.evalU2 eq16 0 < G29.evalU2 eq16 1 := by
    rw [G29_evalU2_0, G29_evalU2_1]; unfold eq16; dsimp; ring_nf; rw [hsq]; linarith
  have hu3_lt : G29.evalU2 eq16 3 < G29.evalU2 eq16 1 := by
    rw [G29_evalU2_3, G29_evalU2_1]; unfold eq16; dsimp; ring_nf; rw [hsq]; linarith
  have hp2 : G29.payoff2 eq16 = G29.evalU2 eq16 1 := by
    unfold Game224.payoff2; rw [hu2]; unfold eq16; dsimp; ring
  have hm0 : decide (0 < eq16.x ∧ eq16.x < 1) = true :=
    decide_eq_true ⟨by unfold eq16; dsimp; linarith, by unfold eq16; dsimp; linarith⟩
  have hm1 : decide (0 < eq16.y ∧ eq16.y < 1) = true :=
    decide_eq_true ⟨by unfold eq16; dsimp; linarith, by unfold eq16; dsimp; linarith⟩
  have hz0 : decide (0 < eq16.z 0) = false :=
    decide_eq_false (by unfold eq16 Profile224.z; norm_num)
  have hz1 : decide (0 < eq16.z 1) = true :=
    decide_eq_true (by unfold eq16 Profile224.z; dsimp; linarith)
  have hz2 : decide (0 < eq16.z 2) = true :=
    decide_eq_true (by unfold eq16 Profile224.z; dsimp; linarith)
  have hz3 : decide (0 < eq16.z 3) = false :=
    decide_eq_false (by unfold eq16 Profile224.z; norm_num)
  have hdet : G29.supportNegJacDet eq16 < 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq16 G29 G29_d0 G29_d1 G29_u2
    dsimp only
    ring_nf; linarith
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_lt hdet⟩, hdet⟩
  · unfold Profile224.Valid eq16; dsimp; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h; unfold eq16 at h; dsimp at h; linarith
  · intro h; unfold eq16 at h; dsimp at h; linarith
  · intro _; exact hd0
  · intro h; unfold eq16 at h; dsimp at h; linarith
  · intro h; unfold eq16 at h; dsimp at h; linarith
  · intro _; exact hd1
  · rw [hp2]; exact le_of_lt hu0_lt
  · rw [hp2]
  · rw [hp2, hu2]
  · rw [hp2]; exact le_of_lt hu3_lt
  · intro h; unfold eq16 at h; dsimp at h; linarith
  · intro h; unfold eq16 at h; dsimp at h; linarith
  · intro h; unfold eq16 at h; dsimp at h; linarith
  · intro h; unfold eq16 at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu0_lt
  · intro h; unfold eq16 Profile224.z at h; dsimp at h; linarith
  · intro h; unfold eq16 Profile224.z at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu3_lt

theorem eq17_cert : G29.IsStrictRegularNashEq eq17 ∧ G29.supportNegJacDet eq17 > 0 := by
  obtain ⟨hlo, hhi⟩ := sqrt820929_bounds
  have hsq := sqrt820929_sq
  have hcb := sqrt820929_cb
  have hp4 := sqrt820929_p4
  have hd0 : G29.evalD0 eq17 = 0 := by
    rw [G29_evalD0]; unfold eq17; dsimp; ring_nf; rw [hsq]; ring
  have hd1 : G29.evalD1 eq17 = 0 := by
    rw [G29_evalD1]; unfold eq17; dsimp; ring_nf; rw [hsq]; ring
  have hu2 : G29.evalU2 eq17 2 = G29.evalU2 eq17 1 := by
    rw [G29_evalU2_2, G29_evalU2_1]; unfold eq17; dsimp; ring_nf; rw [hsq]; ring
  have hu0_lt : G29.evalU2 eq17 0 < G29.evalU2 eq17 1 := by
    rw [G29_evalU2_0, G29_evalU2_1]; unfold eq17; dsimp; ring_nf; rw [hsq]; linarith
  have hu3_lt : G29.evalU2 eq17 3 < G29.evalU2 eq17 1 := by
    rw [G29_evalU2_3, G29_evalU2_1]; unfold eq17; dsimp; ring_nf; rw [hsq]; linarith
  have hp2 : G29.payoff2 eq17 = G29.evalU2 eq17 1 := by
    unfold Game224.payoff2; rw [hu2]; unfold eq17; dsimp; ring
  have hm0 : decide (0 < eq17.x ∧ eq17.x < 1) = true :=
    decide_eq_true ⟨by unfold eq17; dsimp; linarith, by unfold eq17; dsimp; linarith⟩
  have hm1 : decide (0 < eq17.y ∧ eq17.y < 1) = true :=
    decide_eq_true ⟨by unfold eq17; dsimp; linarith, by unfold eq17; dsimp; linarith⟩
  have hz0 : decide (0 < eq17.z 0) = false :=
    decide_eq_false (by unfold eq17 Profile224.z; norm_num)
  have hz1 : decide (0 < eq17.z 1) = true :=
    decide_eq_true (by unfold eq17 Profile224.z; dsimp; linarith)
  have hz2 : decide (0 < eq17.z 2) = true :=
    decide_eq_true (by unfold eq17 Profile224.z; dsimp; linarith)
  have hz3 : decide (0 < eq17.z 3) = false :=
    decide_eq_false (by unfold eq17 Profile224.z; norm_num)
  have hdet : G29.supportNegJacDet eq17 > 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq17 G29 G29_d0 G29_d1 G29_u2
    dsimp only
    ring_nf; linarith
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_gt hdet⟩, hdet⟩
  · unfold Profile224.Valid eq17; dsimp; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h; unfold eq17 at h; dsimp at h; linarith
  · intro h; unfold eq17 at h; dsimp at h; linarith
  · intro _; exact hd0
  · intro h; unfold eq17 at h; dsimp at h; linarith
  · intro h; unfold eq17 at h; dsimp at h; linarith
  · intro _; exact hd1
  · rw [hp2]; exact le_of_lt hu0_lt
  · rw [hp2]
  · rw [hp2, hu2]
  · rw [hp2]; exact le_of_lt hu3_lt
  · intro h; unfold eq17 at h; dsimp at h; linarith
  · intro h; unfold eq17 at h; dsimp at h; linarith
  · intro h; unfold eq17 at h; dsimp at h; linarith
  · intro h; unfold eq17 at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu0_lt
  · intro h; unfold eq17 Profile224.z at h; dsimp at h; linarith
  · intro h; unfold eq17 Profile224.z at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu3_lt

theorem eq18_cert : G29.IsStrictRegularNashEq eq18 ∧ G29.supportNegJacDet eq18 < 0 := by
  have hm0 : decide (0 < eq18.x ∧ eq18.x < 1) = false := by
    exact decide_eq_false (by unfold eq18; norm_num)
  have hm1 : decide (0 < eq18.y ∧ eq18.y < 1) = true := by
    exact decide_eq_true ⟨by unfold eq18; norm_num, by unfold eq18; norm_num⟩
  have hz0 : decide (0 < eq18.z 0) = false := by
    exact decide_eq_false (by unfold eq18 Profile224.z; norm_num)
  have hz1 : decide (0 < eq18.z 1) = true := by
    exact decide_eq_true (by unfold eq18 Profile224.z; norm_num)
  have hz2 : decide (0 < eq18.z 2) = false := by
    exact decide_eq_false (by unfold eq18 Profile224.z; norm_num)
  have hz3 : decide (0 < eq18.z 3) = true := by
    exact decide_eq_true (by unfold eq18 Profile224.z; norm_num)
  have hdet : G29.supportNegJacDet eq18 < 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq18 G29 G29_d0 G29_d1 G29_u2
    norm_num
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_lt hdet⟩, hdet⟩
  all_goals simp only [Profile224.Valid, Profile224.z, Game224.payoff2, G29_evalD0, G29_evalD1,
    G29_evalU2_0, G29_evalU2_1, G29_evalU2_2, G29_evalU2_3]
  all_goals unfold eq18
  all_goals norm_num

theorem eq19_cert : G29.IsStrictRegularNashEq eq19 ∧ G29.supportNegJacDet eq19 < 0 := by
  obtain ⟨hlo, hhi⟩ := sqrt7382869_bounds
  have hsq := sqrt7382869_sq
  have hcb := sqrt7382869_cb
  have hp4 := sqrt7382869_p4
  have hd0 : G29.evalD0 eq19 = 0 := by
    rw [G29_evalD0]; unfold eq19; dsimp; ring_nf; rw [hsq]; ring
  have hd1 : G29.evalD1 eq19 = 0 := by
    rw [G29_evalD1]; unfold eq19; dsimp; ring_nf; rw [hsq]; ring
  have hu3 : G29.evalU2 eq19 3 = G29.evalU2 eq19 1 := by
    rw [G29_evalU2_3, G29_evalU2_1]; unfold eq19; dsimp; ring_nf; rw [hsq]; ring
  have hu0_lt : G29.evalU2 eq19 0 < G29.evalU2 eq19 1 := by
    rw [G29_evalU2_0, G29_evalU2_1]; unfold eq19; dsimp; ring_nf; rw [hsq]; linarith
  have hu2_lt : G29.evalU2 eq19 2 < G29.evalU2 eq19 1 := by
    rw [G29_evalU2_2, G29_evalU2_1]; unfold eq19; dsimp; ring_nf; rw [hsq]; linarith
  have hp2 : G29.payoff2 eq19 = G29.evalU2 eq19 1 := by
    unfold Game224.payoff2; rw [hu3]; unfold eq19; dsimp; ring
  have hm0 : decide (0 < eq19.x ∧ eq19.x < 1) = true :=
    decide_eq_true ⟨by unfold eq19; dsimp; linarith, by unfold eq19; dsimp; linarith⟩
  have hm1 : decide (0 < eq19.y ∧ eq19.y < 1) = true :=
    decide_eq_true ⟨by unfold eq19; dsimp; linarith, by unfold eq19; dsimp; linarith⟩
  have hz0 : decide (0 < eq19.z 0) = false :=
    decide_eq_false (by unfold eq19 Profile224.z; norm_num)
  have hz1 : decide (0 < eq19.z 1) = true :=
    decide_eq_true (by unfold eq19 Profile224.z; dsimp; linarith)
  have hz2 : decide (0 < eq19.z 2) = false :=
    decide_eq_false (by unfold eq19 Profile224.z; norm_num)
  have hz3 : decide (0 < eq19.z 3) = true :=
    decide_eq_true (by unfold eq19 Profile224.z; dsimp; linarith)
  have hdet : G29.supportNegJacDet eq19 < 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq19 G29 G29_d0 G29_d1 G29_u2
    dsimp only
    ring_nf; linarith
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_lt hdet⟩, hdet⟩
  · unfold Profile224.Valid eq19; dsimp; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h; unfold eq19 at h; dsimp at h; linarith
  · intro h; unfold eq19 at h; dsimp at h; linarith
  · intro _; exact hd0
  · intro h; unfold eq19 at h; dsimp at h; linarith
  · intro h; unfold eq19 at h; dsimp at h; linarith
  · intro _; exact hd1
  · rw [hp2]; exact le_of_lt hu0_lt
  · rw [hp2]
  · rw [hp2]; exact le_of_lt hu2_lt
  · rw [hp2, hu3]
  · intro h; unfold eq19 at h; dsimp at h; linarith
  · intro h; unfold eq19 at h; dsimp at h; linarith
  · intro h; unfold eq19 at h; dsimp at h; linarith
  · intro h; unfold eq19 at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu0_lt
  · intro h; unfold eq19 Profile224.z at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu2_lt
  · intro h; unfold eq19 Profile224.z at h; dsimp at h; linarith

theorem eq20_cert : G29.IsStrictRegularNashEq eq20 ∧ G29.supportNegJacDet eq20 > 0 := by
  obtain ⟨hlo, hhi⟩ := sqrt7382869_bounds
  have hsq := sqrt7382869_sq
  have hcb := sqrt7382869_cb
  have hp4 := sqrt7382869_p4
  have hd0 : G29.evalD0 eq20 = 0 := by
    rw [G29_evalD0]; unfold eq20; dsimp; ring_nf; rw [hsq]; ring
  have hd1 : G29.evalD1 eq20 = 0 := by
    rw [G29_evalD1]; unfold eq20; dsimp; ring_nf; rw [hsq]; ring
  have hu3 : G29.evalU2 eq20 3 = G29.evalU2 eq20 1 := by
    rw [G29_evalU2_3, G29_evalU2_1]; unfold eq20; dsimp; ring_nf; rw [hsq]; ring
  have hu0_lt : G29.evalU2 eq20 0 < G29.evalU2 eq20 1 := by
    rw [G29_evalU2_0, G29_evalU2_1]; unfold eq20; dsimp; ring_nf; rw [hsq]; linarith
  have hu2_lt : G29.evalU2 eq20 2 < G29.evalU2 eq20 1 := by
    rw [G29_evalU2_2, G29_evalU2_1]; unfold eq20; dsimp; ring_nf; rw [hsq]; linarith
  have hp2 : G29.payoff2 eq20 = G29.evalU2 eq20 1 := by
    unfold Game224.payoff2; rw [hu3]; unfold eq20; dsimp; ring
  have hm0 : decide (0 < eq20.x ∧ eq20.x < 1) = true :=
    decide_eq_true ⟨by unfold eq20; dsimp; linarith, by unfold eq20; dsimp; linarith⟩
  have hm1 : decide (0 < eq20.y ∧ eq20.y < 1) = true :=
    decide_eq_true ⟨by unfold eq20; dsimp; linarith, by unfold eq20; dsimp; linarith⟩
  have hz0 : decide (0 < eq20.z 0) = false :=
    decide_eq_false (by unfold eq20 Profile224.z; norm_num)
  have hz1 : decide (0 < eq20.z 1) = true :=
    decide_eq_true (by unfold eq20 Profile224.z; dsimp; linarith)
  have hz2 : decide (0 < eq20.z 2) = false :=
    decide_eq_false (by unfold eq20 Profile224.z; norm_num)
  have hz3 : decide (0 < eq20.z 3) = true :=
    decide_eq_true (by unfold eq20 Profile224.z; dsimp; linarith)
  have hdet : G29.supportNegJacDet eq20 > 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq20 G29 G29_d0 G29_d1 G29_u2
    dsimp only
    ring_nf; linarith
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_gt hdet⟩, hdet⟩
  · unfold Profile224.Valid eq20; dsimp; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h; unfold eq20 at h; dsimp at h; linarith
  · intro h; unfold eq20 at h; dsimp at h; linarith
  · intro _; exact hd0
  · intro h; unfold eq20 at h; dsimp at h; linarith
  · intro h; unfold eq20 at h; dsimp at h; linarith
  · intro _; exact hd1
  · rw [hp2]; exact le_of_lt hu0_lt
  · rw [hp2]
  · rw [hp2]; exact le_of_lt hu2_lt
  · rw [hp2, hu3]
  · intro h; unfold eq20 at h; dsimp at h; linarith
  · intro h; unfold eq20 at h; dsimp at h; linarith
  · intro h; unfold eq20 at h; dsimp at h; linarith
  · intro h; unfold eq20 at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu0_lt
  · intro h; unfold eq20 Profile224.z at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu2_lt
  · intro h; unfold eq20 Profile224.z at h; dsimp at h; linarith

theorem eq21_cert : G29.IsStrictRegularNashEq eq21 ∧ G29.supportNegJacDet eq21 < 0 := by
  have hm0 : decide (0 < eq21.x ∧ eq21.x < 1) = false := by
    exact decide_eq_false (by unfold eq21; norm_num)
  have hm1 : decide (0 < eq21.y ∧ eq21.y < 1) = true := by
    exact decide_eq_true ⟨by unfold eq21; norm_num, by unfold eq21; norm_num⟩
  have hz0 : decide (0 < eq21.z 0) = false := by
    exact decide_eq_false (by unfold eq21 Profile224.z; norm_num)
  have hz1 : decide (0 < eq21.z 1) = false := by
    exact decide_eq_false (by unfold eq21 Profile224.z; norm_num)
  have hz2 : decide (0 < eq21.z 2) = true := by
    exact decide_eq_true (by unfold eq21 Profile224.z; norm_num)
  have hz3 : decide (0 < eq21.z 3) = true := by
    exact decide_eq_true (by unfold eq21 Profile224.z; norm_num)
  have hdet : G29.supportNegJacDet eq21 < 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq21 G29 G29_d0 G29_d1 G29_u2
    norm_num
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_lt hdet⟩, hdet⟩
  all_goals simp only [Profile224.Valid, Profile224.z, Game224.payoff2, G29_evalD0, G29_evalD1,
    G29_evalU2_0, G29_evalU2_1, G29_evalU2_2, G29_evalU2_3]
  all_goals unfold eq21
  all_goals norm_num

theorem eq22_cert : G29.IsStrictRegularNashEq eq22 ∧ G29.supportNegJacDet eq22 < 0 := by
  obtain ⟨hlo, hhi⟩ := sqrt117105_bounds
  have hsq := sqrt117105_sq
  have hcb := sqrt117105_cb
  have hp4 := sqrt117105_p4
  have hd0 : G29.evalD0 eq22 = 0 := by
    rw [G29_evalD0]; unfold eq22; dsimp; ring_nf; rw [hsq]; ring
  have hd1 : G29.evalD1 eq22 = 0 := by
    rw [G29_evalD1]; unfold eq22; dsimp; ring_nf; rw [hsq]; ring
  have hu3 : G29.evalU2 eq22 3 = G29.evalU2 eq22 2 := by
    rw [G29_evalU2_3, G29_evalU2_2]; unfold eq22; dsimp; ring_nf; rw [hsq]; ring
  have hu0_lt : G29.evalU2 eq22 0 < G29.evalU2 eq22 2 := by
    rw [G29_evalU2_0, G29_evalU2_2]; unfold eq22; dsimp; ring_nf; rw [hsq]; linarith
  have hu1_lt : G29.evalU2 eq22 1 < G29.evalU2 eq22 2 := by
    rw [G29_evalU2_1, G29_evalU2_2]; unfold eq22; dsimp; ring_nf; rw [hsq]; linarith
  have hp2 : G29.payoff2 eq22 = G29.evalU2 eq22 2 := by
    unfold Game224.payoff2; rw [hu3]; unfold eq22; dsimp; ring
  have hm0 : decide (0 < eq22.x ∧ eq22.x < 1) = true :=
    decide_eq_true ⟨by unfold eq22; dsimp; linarith, by unfold eq22; dsimp; linarith⟩
  have hm1 : decide (0 < eq22.y ∧ eq22.y < 1) = true :=
    decide_eq_true ⟨by unfold eq22; dsimp; linarith, by unfold eq22; dsimp; linarith⟩
  have hz0 : decide (0 < eq22.z 0) = false :=
    decide_eq_false (by unfold eq22 Profile224.z; norm_num)
  have hz1 : decide (0 < eq22.z 1) = false :=
    decide_eq_false (by unfold eq22 Profile224.z; norm_num)
  have hz2 : decide (0 < eq22.z 2) = true :=
    decide_eq_true (by unfold eq22 Profile224.z; dsimp; linarith)
  have hz3 : decide (0 < eq22.z 3) = true :=
    decide_eq_true (by unfold eq22 Profile224.z; dsimp; linarith)
  have hdet : G29.supportNegJacDet eq22 < 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq22 G29 G29_d0 G29_d1 G29_u2
    dsimp only
    ring_nf; linarith
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_lt hdet⟩, hdet⟩
  · unfold Profile224.Valid eq22; dsimp; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h; unfold eq22 at h; dsimp at h; linarith
  · intro h; unfold eq22 at h; dsimp at h; linarith
  · intro _; exact hd0
  · intro h; unfold eq22 at h; dsimp at h; linarith
  · intro h; unfold eq22 at h; dsimp at h; linarith
  · intro _; exact hd1
  · rw [hp2]; exact le_of_lt hu0_lt
  · rw [hp2]; exact le_of_lt hu1_lt
  · rw [hp2]
  · rw [hp2, hu3]
  · intro h; unfold eq22 at h; dsimp at h; linarith
  · intro h; unfold eq22 at h; dsimp at h; linarith
  · intro h; unfold eq22 at h; dsimp at h; linarith
  · intro h; unfold eq22 at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu0_lt
  · intro _; rw [hp2]; exact hu1_lt
  · intro h; unfold eq22 Profile224.z at h; dsimp at h; linarith
  · intro h; unfold eq22 Profile224.z at h; dsimp at h; linarith

theorem eq23_cert : G29.IsStrictRegularNashEq eq23 ∧ G29.supportNegJacDet eq23 > 0 := by
  obtain ⟨hlo, hhi⟩ := sqrt117105_bounds
  have hsq := sqrt117105_sq
  have hcb := sqrt117105_cb
  have hp4 := sqrt117105_p4
  have hd0 : G29.evalD0 eq23 = 0 := by
    rw [G29_evalD0]; unfold eq23; dsimp; ring_nf; rw [hsq]; ring
  have hd1 : G29.evalD1 eq23 = 0 := by
    rw [G29_evalD1]; unfold eq23; dsimp; ring_nf; rw [hsq]; ring
  have hu3 : G29.evalU2 eq23 3 = G29.evalU2 eq23 2 := by
    rw [G29_evalU2_3, G29_evalU2_2]; unfold eq23; dsimp; ring_nf; rw [hsq]; ring
  have hu0_lt : G29.evalU2 eq23 0 < G29.evalU2 eq23 2 := by
    rw [G29_evalU2_0, G29_evalU2_2]; unfold eq23; dsimp; ring_nf; rw [hsq]; linarith
  have hu1_lt : G29.evalU2 eq23 1 < G29.evalU2 eq23 2 := by
    rw [G29_evalU2_1, G29_evalU2_2]; unfold eq23; dsimp; ring_nf; rw [hsq]; linarith
  have hp2 : G29.payoff2 eq23 = G29.evalU2 eq23 2 := by
    unfold Game224.payoff2; rw [hu3]; unfold eq23; dsimp; ring
  have hm0 : decide (0 < eq23.x ∧ eq23.x < 1) = true :=
    decide_eq_true ⟨by unfold eq23; dsimp; linarith, by unfold eq23; dsimp; linarith⟩
  have hm1 : decide (0 < eq23.y ∧ eq23.y < 1) = true :=
    decide_eq_true ⟨by unfold eq23; dsimp; linarith, by unfold eq23; dsimp; linarith⟩
  have hz0 : decide (0 < eq23.z 0) = false :=
    decide_eq_false (by unfold eq23 Profile224.z; norm_num)
  have hz1 : decide (0 < eq23.z 1) = false :=
    decide_eq_false (by unfold eq23 Profile224.z; norm_num)
  have hz2 : decide (0 < eq23.z 2) = true :=
    decide_eq_true (by unfold eq23 Profile224.z; dsimp; linarith)
  have hz3 : decide (0 < eq23.z 3) = true :=
    decide_eq_true (by unfold eq23 Profile224.z; dsimp; linarith)
  have hdet : G29.supportNegJacDet eq23 > 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq23 G29 G29_d0 G29_d1 G29_u2
    dsimp only
    ring_nf; linarith
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_gt hdet⟩, hdet⟩
  · unfold Profile224.Valid eq23; dsimp; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h; unfold eq23 at h; dsimp at h; linarith
  · intro h; unfold eq23 at h; dsimp at h; linarith
  · intro _; exact hd0
  · intro h; unfold eq23 at h; dsimp at h; linarith
  · intro h; unfold eq23 at h; dsimp at h; linarith
  · intro _; exact hd1
  · rw [hp2]; exact le_of_lt hu0_lt
  · rw [hp2]; exact le_of_lt hu1_lt
  · rw [hp2]
  · rw [hp2, hu3]
  · intro h; unfold eq23 at h; dsimp at h; linarith
  · intro h; unfold eq23 at h; dsimp at h; linarith
  · intro h; unfold eq23 at h; dsimp at h; linarith
  · intro h; unfold eq23 at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu0_lt
  · intro _; rw [hp2]; exact hu1_lt
  · intro h; unfold eq23 Profile224.z at h; dsimp at h; linarith
  · intro h; unfold eq23 Profile224.z at h; dsimp at h; linarith

theorem eq24_cert : G29.IsStrictRegularNashEq eq24 ∧ G29.supportNegJacDet eq24 > 0 := by
  obtain ⟨hlo, hhi⟩ := sqrt22809_bounds
  have hsq := sqrt22809_sq
  have hcb := sqrt22809_cb
  have hp4 := sqrt22809_p4
  have hd0 : G29.evalD0 eq24 = 0 := by
    rw [G29_evalD0]; unfold eq24; dsimp; ring_nf; rw [hsq]; ring
  have hd1 : G29.evalD1 eq24 = 0 := by
    rw [G29_evalD1]; unfold eq24; dsimp; ring_nf; rw [hsq]; ring
  have hu1 : G29.evalU2 eq24 1 = G29.evalU2 eq24 0 := by
    rw [G29_evalU2_1, G29_evalU2_0]; unfold eq24; dsimp; ring_nf; rw [hsq]; ring
  have hu2 : G29.evalU2 eq24 2 = G29.evalU2 eq24 0 := by
    rw [G29_evalU2_2, G29_evalU2_0]; unfold eq24; dsimp; ring_nf; rw [hsq]; ring
  have hu3_lt : G29.evalU2 eq24 3 < G29.evalU2 eq24 0 := by
    rw [G29_evalU2_3, G29_evalU2_0]; unfold eq24; dsimp; ring_nf; rw [hsq]; linarith
  have hp2 : G29.payoff2 eq24 = G29.evalU2 eq24 0 := by
    unfold Game224.payoff2; rw [hu1, hu2]; unfold eq24; dsimp; ring
  have hm0 : decide (0 < eq24.x ∧ eq24.x < 1) = true :=
    decide_eq_true ⟨by unfold eq24; dsimp; linarith, by unfold eq24; dsimp; linarith⟩
  have hm1 : decide (0 < eq24.y ∧ eq24.y < 1) = true :=
    decide_eq_true ⟨by unfold eq24; dsimp; linarith, by unfold eq24; dsimp; linarith⟩
  have hz0 : decide (0 < eq24.z 0) = true :=
    decide_eq_true (by unfold eq24 Profile224.z; dsimp; linarith)
  have hz1 : decide (0 < eq24.z 1) = true :=
    decide_eq_true (by unfold eq24 Profile224.z; dsimp; linarith)
  have hz2 : decide (0 < eq24.z 2) = true :=
    decide_eq_true (by unfold eq24 Profile224.z; dsimp; linarith)
  have hz3 : decide (0 < eq24.z 3) = false :=
    decide_eq_false (by unfold eq24 Profile224.z; norm_num)
  have hdet : G29.supportNegJacDet eq24 > 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq24 G29 G29_d0 G29_d1 G29_u2
    dsimp only
    ring_nf; linarith
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_gt hdet⟩, hdet⟩
  · unfold Profile224.Valid eq24; dsimp; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h; unfold eq24 at h; dsimp at h; linarith
  · intro h; unfold eq24 at h; dsimp at h; linarith
  · intro _; exact hd0
  · intro h; unfold eq24 at h; dsimp at h; linarith
  · intro h; unfold eq24 at h; dsimp at h; linarith
  · intro _; exact hd1
  · rw [hp2]
  · rw [hp2, hu1]
  · rw [hp2, hu2]
  · rw [hp2]; exact le_of_lt hu3_lt
  · intro h; unfold eq24 at h; dsimp at h; linarith
  · intro h; unfold eq24 at h; dsimp at h; linarith
  · intro h; unfold eq24 at h; dsimp at h; linarith
  · intro h; unfold eq24 at h; dsimp at h; linarith
  · intro h; unfold eq24 Profile224.z at h; dsimp at h; linarith
  · intro h; unfold eq24 Profile224.z at h; dsimp at h; linarith
  · intro h; unfold eq24 Profile224.z at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu3_lt

theorem eq25_cert : G29.IsStrictRegularNashEq eq25 ∧ G29.supportNegJacDet eq25 < 0 := by
  obtain ⟨hlo, hhi⟩ := sqrt11065_bounds
  have hsq := sqrt11065_sq
  have hcb := sqrt11065_cb
  have hp4 := sqrt11065_p4
  have hd0 : G29.evalD0 eq25 = 0 := by
    rw [G29_evalD0]; unfold eq25; dsimp; ring_nf; rw [hsq]; ring
  have hd1 : G29.evalD1 eq25 = 0 := by
    rw [G29_evalD1]; unfold eq25; dsimp; ring_nf; rw [hsq]; ring
  have hu1 : G29.evalU2 eq25 1 = G29.evalU2 eq25 0 := by
    rw [G29_evalU2_1, G29_evalU2_0]; unfold eq25; dsimp; ring_nf; rw [hsq]; ring
  have hu3 : G29.evalU2 eq25 3 = G29.evalU2 eq25 0 := by
    rw [G29_evalU2_3, G29_evalU2_0]; unfold eq25; dsimp; ring_nf; rw [hsq]; ring
  have hu2_lt : G29.evalU2 eq25 2 < G29.evalU2 eq25 0 := by
    rw [G29_evalU2_2, G29_evalU2_0]; unfold eq25; dsimp; ring_nf; rw [hsq]; linarith
  have hp2 : G29.payoff2 eq25 = G29.evalU2 eq25 0 := by
    unfold Game224.payoff2; rw [hu1, hu3]; unfold eq25; dsimp; ring
  have hm0 : decide (0 < eq25.x ∧ eq25.x < 1) = true :=
    decide_eq_true ⟨by unfold eq25; dsimp; linarith, by unfold eq25; dsimp; linarith⟩
  have hm1 : decide (0 < eq25.y ∧ eq25.y < 1) = true :=
    decide_eq_true ⟨by unfold eq25; dsimp; linarith, by unfold eq25; dsimp; linarith⟩
  have hz0 : decide (0 < eq25.z 0) = true :=
    decide_eq_true (by unfold eq25 Profile224.z; dsimp; linarith)
  have hz1 : decide (0 < eq25.z 1) = true :=
    decide_eq_true (by unfold eq25 Profile224.z; dsimp; linarith)
  have hz2 : decide (0 < eq25.z 2) = false :=
    decide_eq_false (by unfold eq25 Profile224.z; norm_num)
  have hz3 : decide (0 < eq25.z 3) = true :=
    decide_eq_true (by unfold eq25 Profile224.z; dsimp; linarith)
  have hdet : G29.supportNegJacDet eq25 < 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq25 G29 G29_d0 G29_d1 G29_u2
    dsimp only
    ring_nf; linarith
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_lt hdet⟩, hdet⟩
  · unfold Profile224.Valid eq25; dsimp; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h; unfold eq25 at h; dsimp at h; linarith
  · intro h; unfold eq25 at h; dsimp at h; linarith
  · intro _; exact hd0
  · intro h; unfold eq25 at h; dsimp at h; linarith
  · intro h; unfold eq25 at h; dsimp at h; linarith
  · intro _; exact hd1
  · rw [hp2]
  · rw [hp2, hu1]
  · rw [hp2]; exact le_of_lt hu2_lt
  · rw [hp2, hu3]
  · intro h; unfold eq25 at h; dsimp at h; linarith
  · intro h; unfold eq25 at h; dsimp at h; linarith
  · intro h; unfold eq25 at h; dsimp at h; linarith
  · intro h; unfold eq25 at h; dsimp at h; linarith
  · intro h; unfold eq25 Profile224.z at h; dsimp at h; linarith
  · intro h; unfold eq25 Profile224.z at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu2_lt
  · intro h; unfold eq25 Profile224.z at h; dsimp at h; linarith

theorem eq26_cert : G29.IsStrictRegularNashEq eq26 ∧ G29.supportNegJacDet eq26 > 0 := by
  obtain ⟨hlo, hhi⟩ := sqrt11065_bounds
  have hsq := sqrt11065_sq
  have hcb := sqrt11065_cb
  have hp4 := sqrt11065_p4
  have hd0 : G29.evalD0 eq26 = 0 := by
    rw [G29_evalD0]; unfold eq26; dsimp; ring_nf; rw [hsq]; ring
  have hd1 : G29.evalD1 eq26 = 0 := by
    rw [G29_evalD1]; unfold eq26; dsimp; ring_nf; rw [hsq]; ring
  have hu1 : G29.evalU2 eq26 1 = G29.evalU2 eq26 0 := by
    rw [G29_evalU2_1, G29_evalU2_0]; unfold eq26; dsimp; ring_nf; rw [hsq]; ring
  have hu3 : G29.evalU2 eq26 3 = G29.evalU2 eq26 0 := by
    rw [G29_evalU2_3, G29_evalU2_0]; unfold eq26; dsimp; ring_nf; rw [hsq]; ring
  have hu2_lt : G29.evalU2 eq26 2 < G29.evalU2 eq26 0 := by
    rw [G29_evalU2_2, G29_evalU2_0]; unfold eq26; dsimp; ring_nf; rw [hsq]; linarith
  have hp2 : G29.payoff2 eq26 = G29.evalU2 eq26 0 := by
    unfold Game224.payoff2; rw [hu1, hu3]; unfold eq26; dsimp; ring
  have hm0 : decide (0 < eq26.x ∧ eq26.x < 1) = true :=
    decide_eq_true ⟨by unfold eq26; dsimp; linarith, by unfold eq26; dsimp; linarith⟩
  have hm1 : decide (0 < eq26.y ∧ eq26.y < 1) = true :=
    decide_eq_true ⟨by unfold eq26; dsimp; linarith, by unfold eq26; dsimp; linarith⟩
  have hz0 : decide (0 < eq26.z 0) = true :=
    decide_eq_true (by unfold eq26 Profile224.z; dsimp; linarith)
  have hz1 : decide (0 < eq26.z 1) = true :=
    decide_eq_true (by unfold eq26 Profile224.z; dsimp; linarith)
  have hz2 : decide (0 < eq26.z 2) = false :=
    decide_eq_false (by unfold eq26 Profile224.z; norm_num)
  have hz3 : decide (0 < eq26.z 3) = true :=
    decide_eq_true (by unfold eq26 Profile224.z; dsimp; linarith)
  have hdet : G29.supportNegJacDet eq26 > 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq26 G29 G29_d0 G29_d1 G29_u2
    dsimp only
    ring_nf; linarith
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_gt hdet⟩, hdet⟩
  · unfold Profile224.Valid eq26; dsimp; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h; unfold eq26 at h; dsimp at h; linarith
  · intro h; unfold eq26 at h; dsimp at h; linarith
  · intro _; exact hd0
  · intro h; unfold eq26 at h; dsimp at h; linarith
  · intro h; unfold eq26 at h; dsimp at h; linarith
  · intro _; exact hd1
  · rw [hp2]
  · rw [hp2, hu1]
  · rw [hp2]; exact le_of_lt hu2_lt
  · rw [hp2, hu3]
  · intro h; unfold eq26 at h; dsimp at h; linarith
  · intro h; unfold eq26 at h; dsimp at h; linarith
  · intro h; unfold eq26 at h; dsimp at h; linarith
  · intro h; unfold eq26 at h; dsimp at h; linarith
  · intro h; unfold eq26 Profile224.z at h; dsimp at h; linarith
  · intro h; unfold eq26 Profile224.z at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu2_lt
  · intro h; unfold eq26 Profile224.z at h; dsimp at h; linarith

theorem eq27_cert : G29.IsStrictRegularNashEq eq27 ∧ G29.supportNegJacDet eq27 > 0 := by
  obtain ⟨hlo, hhi⟩ := sqrt1426_bounds
  have hsq := sqrt1426_sq
  have hcb := sqrt1426_cb
  have hp4 := sqrt1426_p4
  have hd0 : G29.evalD0 eq27 = 0 := by
    rw [G29_evalD0]; unfold eq27; dsimp; ring_nf; rw [hsq]; ring
  have hd1 : G29.evalD1 eq27 = 0 := by
    rw [G29_evalD1]; unfold eq27; dsimp; ring_nf; rw [hsq]; ring
  have hu2 : G29.evalU2 eq27 2 = G29.evalU2 eq27 0 := by
    rw [G29_evalU2_2, G29_evalU2_0]; unfold eq27; dsimp; ring_nf; rw [hsq]; ring
  have hu3 : G29.evalU2 eq27 3 = G29.evalU2 eq27 0 := by
    rw [G29_evalU2_3, G29_evalU2_0]; unfold eq27; dsimp; ring_nf; rw [hsq]; ring
  have hu1_lt : G29.evalU2 eq27 1 < G29.evalU2 eq27 0 := by
    rw [G29_evalU2_1, G29_evalU2_0]; unfold eq27; dsimp; ring_nf; rw [hsq]; linarith
  have hp2 : G29.payoff2 eq27 = G29.evalU2 eq27 0 := by
    unfold Game224.payoff2; rw [hu2, hu3]; unfold eq27; dsimp; ring
  have hm0 : decide (0 < eq27.x ∧ eq27.x < 1) = true :=
    decide_eq_true ⟨by unfold eq27; dsimp; linarith, by unfold eq27; dsimp; linarith⟩
  have hm1 : decide (0 < eq27.y ∧ eq27.y < 1) = true :=
    decide_eq_true ⟨by unfold eq27; dsimp; linarith, by unfold eq27; dsimp; linarith⟩
  have hz0 : decide (0 < eq27.z 0) = true :=
    decide_eq_true (by unfold eq27 Profile224.z; dsimp; linarith)
  have hz1 : decide (0 < eq27.z 1) = false :=
    decide_eq_false (by unfold eq27 Profile224.z; norm_num)
  have hz2 : decide (0 < eq27.z 2) = true :=
    decide_eq_true (by unfold eq27 Profile224.z; dsimp; linarith)
  have hz3 : decide (0 < eq27.z 3) = true :=
    decide_eq_true (by unfold eq27 Profile224.z; dsimp; linarith)
  have hdet : G29.supportNegJacDet eq27 > 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq27 G29 G29_d0 G29_d1 G29_u2
    dsimp only
    ring_nf; linarith
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_gt hdet⟩, hdet⟩
  · unfold Profile224.Valid eq27; dsimp; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h; unfold eq27 at h; dsimp at h; linarith
  · intro h; unfold eq27 at h; dsimp at h; linarith
  · intro _; exact hd0
  · intro h; unfold eq27 at h; dsimp at h; linarith
  · intro h; unfold eq27 at h; dsimp at h; linarith
  · intro _; exact hd1
  · rw [hp2]
  · rw [hp2]; exact le_of_lt hu1_lt
  · rw [hp2, hu2]
  · rw [hp2, hu3]
  · intro h; unfold eq27 at h; dsimp at h; linarith
  · intro h; unfold eq27 at h; dsimp at h; linarith
  · intro h; unfold eq27 at h; dsimp at h; linarith
  · intro h; unfold eq27 at h; dsimp at h; linarith
  · intro h; unfold eq27 Profile224.z at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu1_lt
  · intro h; unfold eq27 Profile224.z at h; dsimp at h; linarith
  · intro h; unfold eq27 Profile224.z at h; dsimp at h; linarith

theorem eq28_cert : G29.IsStrictRegularNashEq eq28 ∧ G29.supportNegJacDet eq28 < 0 := by
  obtain ⟨hlo, hhi⟩ := sqrt3229_bounds
  have hsq := sqrt3229_sq
  have hcb := sqrt3229_cb
  have hp4 := sqrt3229_p4
  have hd0 : G29.evalD0 eq28 = 0 := by
    rw [G29_evalD0]; unfold eq28; dsimp; ring_nf; rw [hsq]; ring
  have hd1 : G29.evalD1 eq28 = 0 := by
    rw [G29_evalD1]; unfold eq28; dsimp; ring_nf; rw [hsq]; ring
  have hu2 : G29.evalU2 eq28 2 = G29.evalU2 eq28 1 := by
    rw [G29_evalU2_2, G29_evalU2_1]; unfold eq28; dsimp; ring_nf; rw [hsq]; ring
  have hu3 : G29.evalU2 eq28 3 = G29.evalU2 eq28 1 := by
    rw [G29_evalU2_3, G29_evalU2_1]; unfold eq28; dsimp; ring_nf; rw [hsq]; ring
  have hu0_lt : G29.evalU2 eq28 0 < G29.evalU2 eq28 1 := by
    rw [G29_evalU2_0, G29_evalU2_1]; unfold eq28; dsimp; ring_nf; rw [hsq]; linarith
  have hp2 : G29.payoff2 eq28 = G29.evalU2 eq28 1 := by
    unfold Game224.payoff2; rw [hu2, hu3]; unfold eq28; dsimp; ring
  have hm0 : decide (0 < eq28.x ∧ eq28.x < 1) = true :=
    decide_eq_true ⟨by unfold eq28; dsimp; linarith, by unfold eq28; dsimp; linarith⟩
  have hm1 : decide (0 < eq28.y ∧ eq28.y < 1) = true :=
    decide_eq_true ⟨by unfold eq28; dsimp; linarith, by unfold eq28; dsimp; linarith⟩
  have hz0 : decide (0 < eq28.z 0) = false :=
    decide_eq_false (by unfold eq28 Profile224.z; norm_num)
  have hz1 : decide (0 < eq28.z 1) = true :=
    decide_eq_true (by unfold eq28 Profile224.z; dsimp; linarith)
  have hz2 : decide (0 < eq28.z 2) = true :=
    decide_eq_true (by unfold eq28 Profile224.z; dsimp; linarith)
  have hz3 : decide (0 < eq28.z 3) = true :=
    decide_eq_true (by unfold eq28 Profile224.z; dsimp; linarith)
  have hdet : G29.supportNegJacDet eq28 < 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq28 G29 G29_d0 G29_d1 G29_u2
    dsimp only
    ring_nf; linarith
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_lt hdet⟩, hdet⟩
  · unfold Profile224.Valid eq28; dsimp; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h; unfold eq28 at h; dsimp at h; linarith
  · intro h; unfold eq28 at h; dsimp at h; linarith
  · intro _; exact hd0
  · intro h; unfold eq28 at h; dsimp at h; linarith
  · intro h; unfold eq28 at h; dsimp at h; linarith
  · intro _; exact hd1
  · rw [hp2]; exact le_of_lt hu0_lt
  · rw [hp2]
  · rw [hp2, hu2]
  · rw [hp2, hu3]
  · intro h; unfold eq28 at h; dsimp at h; linarith
  · intro h; unfold eq28 at h; dsimp at h; linarith
  · intro h; unfold eq28 at h; dsimp at h; linarith
  · intro h; unfold eq28 at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu0_lt
  · intro h; unfold eq28 Profile224.z at h; dsimp at h; linarith
  · intro h; unfold eq28 Profile224.z at h; dsimp at h; linarith
  · intro h; unfold eq28 Profile224.z at h; dsimp at h; linarith

theorem eq29_cert : G29.IsStrictRegularNashEq eq29 ∧ G29.supportNegJacDet eq29 > 0 := by
  obtain ⟨hlo, hhi⟩ := sqrt3229_bounds
  have hsq := sqrt3229_sq
  have hcb := sqrt3229_cb
  have hp4 := sqrt3229_p4
  have hd0 : G29.evalD0 eq29 = 0 := by
    rw [G29_evalD0]; unfold eq29; dsimp; ring_nf; rw [hsq]; ring
  have hd1 : G29.evalD1 eq29 = 0 := by
    rw [G29_evalD1]; unfold eq29; dsimp; ring_nf; rw [hsq]; ring
  have hu2 : G29.evalU2 eq29 2 = G29.evalU2 eq29 1 := by
    rw [G29_evalU2_2, G29_evalU2_1]; unfold eq29; dsimp; ring_nf; rw [hsq]; ring
  have hu3 : G29.evalU2 eq29 3 = G29.evalU2 eq29 1 := by
    rw [G29_evalU2_3, G29_evalU2_1]; unfold eq29; dsimp; ring_nf; rw [hsq]; ring
  have hu0_lt : G29.evalU2 eq29 0 < G29.evalU2 eq29 1 := by
    rw [G29_evalU2_0, G29_evalU2_1]; unfold eq29; dsimp; ring_nf; rw [hsq]; linarith
  have hp2 : G29.payoff2 eq29 = G29.evalU2 eq29 1 := by
    unfold Game224.payoff2; rw [hu2, hu3]; unfold eq29; dsimp; ring
  have hm0 : decide (0 < eq29.x ∧ eq29.x < 1) = true :=
    decide_eq_true ⟨by unfold eq29; dsimp; linarith, by unfold eq29; dsimp; linarith⟩
  have hm1 : decide (0 < eq29.y ∧ eq29.y < 1) = true :=
    decide_eq_true ⟨by unfold eq29; dsimp; linarith, by unfold eq29; dsimp; linarith⟩
  have hz0 : decide (0 < eq29.z 0) = false :=
    decide_eq_false (by unfold eq29 Profile224.z; norm_num)
  have hz1 : decide (0 < eq29.z 1) = true :=
    decide_eq_true (by unfold eq29 Profile224.z; dsimp; linarith)
  have hz2 : decide (0 < eq29.z 2) = true :=
    decide_eq_true (by unfold eq29 Profile224.z; dsimp; linarith)
  have hz3 : decide (0 < eq29.z 3) = true :=
    decide_eq_true (by unfold eq29 Profile224.z; dsimp; linarith)
  have hdet : G29.supportNegJacDet eq29 > 0 := by
    unfold Game224.supportNegJacDet
    dsimp only [List.filter]
    rw [hm0, hm1, hz0, hz1, hz2, hz3]
    dsimp only
    unfold eq29 G29 G29_d0 G29_d1 G29_u2
    dsimp only
    ring_nf; linarith
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ⟨?_, ?_, ?_, ?_, check_fin4 ?_ ?_ ?_ ?_⟩, ne_of_gt hdet⟩, hdet⟩
  · unfold Profile224.Valid eq29; dsimp; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h; unfold eq29 at h; dsimp at h; linarith
  · intro h; unfold eq29 at h; dsimp at h; linarith
  · intro _; exact hd0
  · intro h; unfold eq29 at h; dsimp at h; linarith
  · intro h; unfold eq29 at h; dsimp at h; linarith
  · intro _; exact hd1
  · rw [hp2]; exact le_of_lt hu0_lt
  · rw [hp2]
  · rw [hp2, hu2]
  · rw [hp2, hu3]
  · intro h; unfold eq29 at h; dsimp at h; linarith
  · intro h; unfold eq29 at h; dsimp at h; linarith
  · intro h; unfold eq29 at h; dsimp at h; linarith
  · intro h; unfold eq29 at h; dsimp at h; linarith
  · intro _; rw [hp2]; exact hu0_lt
  · intro h; unfold eq29 Profile224.z at h; dsimp at h; linarith
  · intro h; unfold eq29 Profile224.z at h; dsimp at h; linarith
  · intro h; unfold eq29 Profile224.z at h; dsimp at h; linarith

/-! ### Pairwise Distinctness (28-Step Lexicographic Chain) and Main Lower-Bound Theorem -/

def G29_eqList : List Profile224 :=
  [eq1, eq21, eq9, eq11, eq4, eq27, eq28, eq23, eq22, eq17, eq15, eq13, eq14, eq12, eq29, eq16, eq19, eq26, eq5, eq8, eq24, eq25, eq6, eq20, eq2, eq10, eq7, eq18, eq3]

private def lexLt (p q : Profile224) : Prop :=
  p.x < q.x ∨ (p.x = q.x ∧ p.y < q.y)

private lemma lexLt_trans {a b c : Profile224} (h1 : lexLt a b) (h2 : lexLt b c) : lexLt a c := by
  rcases h1 with h1 | ⟨h1x, h1y⟩ <;> rcases h2 with h2 | ⟨h2x, h2y⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2x ▸ h1)
  · exact Or.inl (h1x.symm ▸ h2)
  · exact Or.inr ⟨h1x.trans h2x, lt_trans h1y h2y⟩

private lemma lexLt_ne {a b : Profile224} (h : lexLt a b) : a ≠ b := by
  intro heq; subst heq
  rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h

private lemma nodup_of_lexLt_pairwise {l : List Profile224} (h : l.Pairwise lexLt) : l.Nodup :=
  h.imp lexLt_ne

private lemma pairwise_cons_lexLt {a b : Profile224} {t : List Profile224}
    (hab : lexLt a b) (hbt : (b :: t).Pairwise lexLt) : (a :: b :: t).Pairwise lexLt := by
  rw [List.pairwise_cons] at hbt ⊢
  refine ⟨?_, List.pairwise_cons.mpr hbt⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hxt
  · exact hab
  · exact lexLt_trans hab (hbt.1 x hxt)

theorem G29_eqList_nodup : G29_eqList.Nodup := by
  apply nodup_of_lexLt_pairwise
  unfold G29_eqList
  obtain ⟨h1426l, h1426h⟩ := sqrt1426_bounds
  obtain ⟨h3229l, h3229h⟩ := sqrt3229_bounds
  obtain ⟨h5561l, h5561h⟩ := sqrt5561_bounds
  obtain ⟨h10313l, h10313h⟩ := sqrt10313_bounds
  obtain ⟨h11065l, h11065h⟩ := sqrt11065_bounds
  obtain ⟨h22809l, h22809h⟩ := sqrt22809_bounds
  obtain ⟨h117105l, h117105h⟩ := sqrt117105_bounds
  obtain ⟨h820929l, h820929h⟩ := sqrt820929_bounds
  obtain ⟨h852721l, h852721h⟩ := sqrt852721_bounds
  obtain ⟨h7382869l, h7382869h⟩ := sqrt7382869_bounds
  have hstep0 : lexLt eq1 eq21 := Or.inr ⟨rfl, by unfold eq1 eq21; dsimp; norm_num⟩
  have hstep1 : lexLt eq21 eq9 := Or.inr ⟨rfl, by unfold eq21 eq9; dsimp; norm_num⟩
  have hstep2 : lexLt eq9 eq11 := Or.inl (by unfold eq9 eq11; dsimp; linarith)
  have hstep3 : lexLt eq11 eq4 := Or.inl (by unfold eq11 eq4; dsimp; linarith)
  have hstep4 : lexLt eq4 eq27 := Or.inl (by unfold eq4 eq27; dsimp; linarith)
  have hstep5 : lexLt eq27 eq28 := Or.inl (by unfold eq27 eq28; dsimp; linarith)
  have hstep6 : lexLt eq28 eq23 := Or.inl (by unfold eq28 eq23; dsimp; linarith)
  have hstep7 : lexLt eq23 eq22 := Or.inl (by unfold eq23 eq22; dsimp; linarith)
  have hstep8 : lexLt eq22 eq17 := Or.inl (by unfold eq22 eq17; dsimp; linarith)
  have hstep9 : lexLt eq17 eq15 := Or.inl (by unfold eq17 eq15; dsimp; linarith)
  have hstep10 : lexLt eq15 eq13 := Or.inl (by unfold eq15 eq13; dsimp; linarith)
  have hstep11 : lexLt eq13 eq14 := Or.inl (by unfold eq13 eq14; dsimp; linarith)
  have hstep12 : lexLt eq14 eq12 := Or.inl (by unfold eq14 eq12; dsimp; linarith)
  have hstep13 : lexLt eq12 eq29 := Or.inl (by unfold eq12 eq29; dsimp; linarith)
  have hstep14 : lexLt eq29 eq16 := Or.inl (by unfold eq29 eq16; dsimp; linarith)
  have hstep15 : lexLt eq16 eq19 := Or.inl (by unfold eq16 eq19; dsimp; linarith)
  have hstep16 : lexLt eq19 eq26 := Or.inl (by unfold eq19 eq26; dsimp; linarith)
  have hstep17 : lexLt eq26 eq5 := Or.inl (by unfold eq26 eq5; dsimp; linarith)
  have hstep18 : lexLt eq5 eq8 := Or.inl (by unfold eq5 eq8; dsimp; linarith)
  have hstep19 : lexLt eq8 eq24 := Or.inl (by unfold eq8 eq24; dsimp; linarith)
  have hstep20 : lexLt eq24 eq25 := Or.inl (by unfold eq24 eq25; dsimp; linarith)
  have hstep21 : lexLt eq25 eq6 := Or.inl (by unfold eq25 eq6; dsimp; linarith)
  have hstep22 : lexLt eq6 eq20 := Or.inl (by unfold eq6 eq20; dsimp; linarith)
  have hstep23 : lexLt eq20 eq2 := Or.inl (by unfold eq20 eq2; dsimp; linarith)
  have hstep24 : lexLt eq2 eq10 := Or.inr ⟨rfl, by unfold eq2 eq10; dsimp; norm_num⟩
  have hstep25 : lexLt eq10 eq7 := Or.inr ⟨rfl, by unfold eq10 eq7; dsimp; norm_num⟩
  have hstep26 : lexLt eq7 eq18 := Or.inr ⟨rfl, by unfold eq7 eq18; dsimp; norm_num⟩
  have hstep27 : lexLt eq18 eq3 := Or.inr ⟨rfl, by unfold eq18 eq3; dsimp; norm_num⟩
  refine pairwise_cons_lexLt hstep0 ?_
  refine pairwise_cons_lexLt hstep1 ?_
  refine pairwise_cons_lexLt hstep2 ?_
  refine pairwise_cons_lexLt hstep3 ?_
  refine pairwise_cons_lexLt hstep4 ?_
  refine pairwise_cons_lexLt hstep5 ?_
  refine pairwise_cons_lexLt hstep6 ?_
  refine pairwise_cons_lexLt hstep7 ?_
  refine pairwise_cons_lexLt hstep8 ?_
  refine pairwise_cons_lexLt hstep9 ?_
  refine pairwise_cons_lexLt hstep10 ?_
  refine pairwise_cons_lexLt hstep11 ?_
  refine pairwise_cons_lexLt hstep12 ?_
  refine pairwise_cons_lexLt hstep13 ?_
  refine pairwise_cons_lexLt hstep14 ?_
  refine pairwise_cons_lexLt hstep15 ?_
  refine pairwise_cons_lexLt hstep16 ?_
  refine pairwise_cons_lexLt hstep17 ?_
  refine pairwise_cons_lexLt hstep18 ?_
  refine pairwise_cons_lexLt hstep19 ?_
  refine pairwise_cons_lexLt hstep20 ?_
  refine pairwise_cons_lexLt hstep21 ?_
  refine pairwise_cons_lexLt hstep22 ?_
  refine pairwise_cons_lexLt hstep23 ?_
  refine pairwise_cons_lexLt hstep24 ?_
  refine pairwise_cons_lexLt hstep25 ?_
  refine pairwise_cons_lexLt hstep26 ?_
  refine pairwise_cons_lexLt hstep27 ?_
  exact List.pairwise_singleton _ _

/-- Exact Shapley index signs of all 29 equilibria: `15` positive (`+1`) and `14` negative (`-1`),
giving exact index sum `15 - 14 = +1`. -/
theorem G29_shapley_index_signs :
    G29.supportNegJacDet eq1 > 0 ∧
    G29.supportNegJacDet eq2 > 0 ∧
    G29.supportNegJacDet eq3 > 0 ∧
    G29.supportNegJacDet eq4 > 0 ∧
    G29.supportNegJacDet eq5 > 0 ∧
    G29.supportNegJacDet eq6 < 0 ∧
    G29.supportNegJacDet eq7 > 0 ∧
    G29.supportNegJacDet eq8 < 0 ∧
    G29.supportNegJacDet eq9 > 0 ∧
    G29.supportNegJacDet eq10 < 0 ∧
    G29.supportNegJacDet eq11 < 0 ∧
    G29.supportNegJacDet eq12 < 0 ∧
    G29.supportNegJacDet eq13 < 0 ∧
    G29.supportNegJacDet eq14 > 0 ∧
    G29.supportNegJacDet eq15 < 0 ∧
    G29.supportNegJacDet eq16 < 0 ∧
    G29.supportNegJacDet eq17 > 0 ∧
    G29.supportNegJacDet eq18 < 0 ∧
    G29.supportNegJacDet eq19 < 0 ∧
    G29.supportNegJacDet eq20 > 0 ∧
    G29.supportNegJacDet eq21 < 0 ∧
    G29.supportNegJacDet eq22 < 0 ∧
    G29.supportNegJacDet eq23 > 0 ∧
    G29.supportNegJacDet eq24 > 0 ∧
    G29.supportNegJacDet eq25 < 0 ∧
    G29.supportNegJacDet eq26 > 0 ∧
    G29.supportNegJacDet eq27 > 0 ∧
    G29.supportNegJacDet eq28 < 0 ∧
    G29.supportNegJacDet eq29 > 0 := by
  exact ⟨eq1_cert.2, eq2_cert.2, eq3_cert.2, eq4_cert.2, eq5_cert.2, eq6_cert.2, eq7_cert.2, eq8_cert.2, eq9_cert.2, eq10_cert.2, eq11_cert.2, eq12_cert.2, eq13_cert.2, eq14_cert.2, eq15_cert.2, eq16_cert.2, eq17_cert.2, eq18_cert.2, eq19_cert.2, eq20_cert.2, eq21_cert.2, eq22_cert.2, eq23_cert.2, eq24_cert.2, eq25_cert.2, eq26_cert.2, eq27_cert.2, eq28_cert.2, eq29_cert.2⟩

/-- **Main Lower-Bound Theorem (`μ(2, 2, 4) ≥ 29`)**:
The explicit small-integer `2 × 2 × 4` game `G29` (`max |entry| = 39`) has a set of `29`
pairwise distinct, strictly regular Nash equilibria. -/
theorem G29_has_29_regular_nash_equilibria :
    ∃ S : Finset Profile224, S.card = 29 ∧ ∀ p ∈ S, G29.IsStrictRegularNashEq p := by
  classical
  refine ⟨G29_eqList.toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup G29_eqList_nodup]; rfl
  · intro p hp
    rw [List.mem_toFinset] at hp
    simp only [G29_eqList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact eq1_cert.1
    · exact eq21_cert.1
    · exact eq9_cert.1
    · exact eq11_cert.1
    · exact eq4_cert.1
    · exact eq27_cert.1
    · exact eq28_cert.1
    · exact eq23_cert.1
    · exact eq22_cert.1
    · exact eq17_cert.1
    · exact eq15_cert.1
    · exact eq13_cert.1
    · exact eq14_cert.1
    · exact eq12_cert.1
    · exact eq29_cert.1
    · exact eq16_cert.1
    · exact eq19_cert.1
    · exact eq26_cert.1
    · exact eq5_cert.1
    · exact eq8_cert.1
    · exact eq24_cert.1
    · exact eq25_cert.1
    · exact eq6_cert.1
    · exact eq20_cert.1
    · exact eq2_cert.1
    · exact eq10_cert.1
    · exact eq7_cert.1
    · exact eq18_cert.1
    · exact eq3_cert.1

end

end Nash22n
