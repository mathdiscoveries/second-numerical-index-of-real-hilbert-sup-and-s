/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

public section

namespace SecondNumericalIndexOfRealHilbertSupAndS

/-- The perpendicular eigenvalue of the normalized axial quadratic. -/
noncomputable def axialEigenvalue (r : ℝ) : ℝ := (1 + 2*r - r^2) / 2

/-- The row objective at axial coordinate `t`. -/
noncomputable def axialObjective (r t : ℝ) : ℝ :=
  let a := axialEigenvalue r
  Real.sqrt (a^2 - (a^2 - r^4) * t^2) + (1-r^2) * |t|

private theorem ellipse_bound (a b d t : ℝ) (hd : 0 < d)
    (hrad : 0 ≤ a^2 - d*t^2) :
    (Real.sqrt (a^2 - d*t^2) + b*|t|)^2 ≤ a^2 * (d+b^2) / d := by
  let x := Real.sqrt (a^2 - d*t^2)
  have hx : x^2 = a^2 - d*|t|^2 := by
    rw [sq_abs]
    exact Real.sq_sqrt hrad
  change (x + b*|t|)^2 ≤ _
  apply (le_div_iff₀ hd).2
  have h : a^2 * (d+b^2) - (x + b*|t|)^2 * d = (b*x-d*|t|)^2 := by
    linear_combination -(d+b^2) * hx
  linarith only [h, sq_nonneg (b*x-d*|t|)]

/-- The cubic factor in the gap is positive throughout the parameter interval. -/
theorem axial_cubic_pos {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    0 < 27*r^3 - 225*r^2 + 441*r + 157 := by
  nlinarith only [pow_nonneg h0 3, mul_nonneg h0 (sub_nonneg.mpr h1), h0]

/-- Exact upper envelope used for the axial family. -/
theorem axial_envelope_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (5-r)*(r^2-2*r-1)^2 / (4*(3*r+1)) ≤ 343/243 := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 4*(3*r+1))).2
  have hgap : 343*(4*(3*r+1)) - 243*((5-r)*(r^2-2*r-1)^2)
      = (3*r-1)^2 * (27*r^3 - 225*r^2 + 441*r + 157) := by ring
  linarith only [hgap, mul_nonneg (sq_nonneg (3*r-1)) (axial_cubic_pos h0 h1).le]

/-- The sharp scalar inequality for every normalized axial quadratic and every
coordinate of a unit vector, including the singular endpoint `r = 1`. -/
theorem axial_objective_le {r t : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (ht : |t| ≤ 1) : axialObjective r t ≤ Real.sqrt (343/243) := by
  by_cases he : r = 1
  · subst r
    calc
      axialObjective 1 t = 1 := by norm_num [axialObjective, axialEigenvalue]
      _ ≤ _ := Real.le_sqrt_of_sq_le (by norm_num)
  have hr : r < 1 := lt_of_le_of_ne h1 he
  let a := axialEigenvalue r
  let d := a^2 - r^4
  have ham : 0 < a-r^2 := by
    have hi : a-r^2 = (1-r)*(1+3*r)/2 := by dsimp [a, axialEigenvalue]; ring
    rw [hi]
    have : 0 < 1-r := sub_pos.mpr hr
    positivity
  have hap : 0 < a+r^2 := by linarith only [ham, sq_nonneg r]
  have hd : 0 < d := by
    have : d = (a-r^2)*(a+r^2) := by dsimp [d]; ring
    rw [this]
    exact mul_pos ham hap
  have ht' : t^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hrad : 0 ≤ a^2 - d*t^2 := by
    have hd' : d = a^2-r^4 := rfl
    linarith only [mul_le_mul_of_nonneg_left ht' hd.le, hd', pow_nonneg h0 4]
  have hb := ellipse_bound a (1-r^2) d t hd hrad
  have hratio : a^2 * (d+(1-r^2)^2)/d = (5-r)*(r^2-2*r-1)^2/(4*(3*r+1)) := by
    apply (div_eq_div_iff hd.ne' (by positivity : (0:ℝ) < 4*(3*r+1)).ne').2
    dsimp [a, d, axialEigenvalue]
    ring
  rw [hratio] at hb
  have hsq := hb.trans (axial_envelope_le h0 h1)
  change Real.sqrt (a^2 - d*t^2) + (1-r^2)*|t| ≤ _
  exact Real.le_sqrt_of_sq_le hsq

/-- Change parameters in the axial quadratic (1-2(t-c)^2/(1+c)^2).
The last three identities are respectively its transverse eigenvalue, axial
eigenvalue, and axial linear coefficient. -/
theorem axial_parameters {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let r := (1-c)/(1+c)
    let k := 2/(1+c)^2
    0 ≤ r ∧ r ≤ 1 ∧ 1-k*c^2 = axialEigenvalue r ∧
      1-k*c^2-k = -r^2 ∧ 2*k*c = 1-r^2 := by
  dsimp only
  have hpos : 0 < 1+c := by linarith
  refine ⟨div_nonneg (sub_nonneg.mpr hc1) hpos.le,
    (div_le_iff₀ hpos).2 (by linarith), ?_, ?_, ?_⟩
  all_goals try unfold axialEigenvalue
  all_goals field_simp [hpos.ne']
  all_goals ring

/-- Row inequality in diagonal coordinates of an axial polynomial. -/
theorem axial_row_le {r x y : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hxy : x^2+y^2=1) :
    Real.sqrt ((-r^2*x)^2 + (axialEigenvalue r*y)^2) +
      |(1-r^2)*x| ≤ Real.sqrt (343/243) := by
  have hx : |x| ≤ 1 := (abs_le).2 ⟨by nlinarith [sq_nonneg (x+1), sq_nonneg y],
    by nlinarith [sq_nonneg (x-1), sq_nonneg y]⟩
  have hb : 0 ≤ 1-r^2 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have he : (-r^2*x)^2 + (axialEigenvalue r*y)^2 =
      (axialEigenvalue r)^2-((axialEigenvalue r)^2-r^4)*x^2 := by
    linear_combination (axialEigenvalue r)^2 * hxy
  rw [he, abs_mul, abs_of_nonneg hb]
  exact axial_objective_le h0 h1 hx

/-- The envelope is attained at `r=1/3` and axial coordinate squared `7/12`. -/
theorem axial_objective_eq :
    axialObjective (1/3) (Real.sqrt (7/12)) = Real.sqrt (343/243) := by
  let t := Real.sqrt (7/12)
  have ht : t^2 = 7/12 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have he : axialObjective (1/3) t = Real.sqrt (7/27) + (8/9)*t := by
    unfold axialObjective
    dsimp only
    rw [ht, abs_of_nonneg ht0]
    congr 1 <;> norm_num [axialEigenvalue]
  change axialObjective (1/3) t = _
  rw [he]
  have hx : Real.sqrt (7/27) = (2/3)*t := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)).2
    nlinarith only [ht]
  rw [hx]
  symm
  apply (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)).2
  nlinarith only [ht]

end SecondNumericalIndexOfRealHilbertSupAndS
