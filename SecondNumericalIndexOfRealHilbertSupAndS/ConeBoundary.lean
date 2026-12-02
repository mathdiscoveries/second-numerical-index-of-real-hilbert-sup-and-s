/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SecondNumericalIndexOfRealHilbertSupAndS

/-- Subtracting a normalized point support from a positive affine form on
the unit circle reaches the boundary of the cone. -/
theorem cone_boundary (a b d x y s : ℝ)
    (hu : x ^ 2 + y ^ 2 = 1) (ha : Real.sqrt (b ^ 2 + d ^ 2) ≤ a)
    (hv : 0 < a + b*x + d*y)
    (hs : s = (a ^ 2 - b ^ 2 - d ^ 2) / (2 * (a + b*x + d*y))) :
    0 ≤ s ∧ 0 < a - s ∧ (a - s)^2 = (b + s*x)^2 + (d + s*y)^2 := by
  have hrad : 0 ≤ b ^ 2 + d ^ 2 := by positivity
  have ha0 := (Real.sqrt_nonneg (b ^ 2 + d ^ 2)).trans ha
  have hnum : 0 ≤ a ^ 2 - b ^ 2 - d ^ 2 := by
    nlinarith only [Real.sq_sqrt hrad,
      mul_nonneg (sub_nonneg.mpr ha)
        (add_nonneg ha0 (Real.sqrt_nonneg (b ^ 2 + d ^ 2)))]
  have hden : 0 < 2 * (a + b*x + d*y) := by positivity
  have hmul := (eq_div_iff hden.ne').mp hs
  refine ⟨hs.symm ▸ div_nonneg hnum hden.le, ?_, ?_⟩
  · have hcircle : (b*x + d*y)^2 + (b*y - d*x)^2 = b^2 + d^2 := by
      calc
        _ = (b^2 + d^2) * (x^2 + y^2) := by ring
        _ = _ := by rw [hu, mul_one]
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg h hden.le
    nlinarith only [hh, hmul, hcircle, sq_pos_of_pos hv, sq_nonneg (b*y-d*x)]
  · linear_combination -hmul - s^2 * hu


end SecondNumericalIndexOfRealHilbertSupAndS
