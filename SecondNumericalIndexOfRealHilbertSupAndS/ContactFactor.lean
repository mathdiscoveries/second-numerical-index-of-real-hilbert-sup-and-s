/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

@[expose] public section

namespace SecondNumericalIndexOfRealHilbertSupAndS

/-- For a quadratic nonnegative on the unit circle, a zero at (1,0)
forces its tangent coefficient to vanish, and exposes its affine quotient. -/
theorem contact_factor (a b c d e : ℝ)
    (hcircle : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      0 ≤ a + b*x + c*y + d*x^2 + e*x*y)
    (hcontact : a + b + d = 0) :
    c + e = 0 ∧
    (∀ x y : ℝ, a + b*x + c*y + d*x^2 + e*x*y =
      (1-x)*(a-d*x+c*y)) ∧
    (∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → 0 ≤ a-d*x+c*y) := by
  let f := fun t : ℝ ↦ a + b*Real.cos t + c*Real.sin t +
    d*(Real.cos t)^2 + e*Real.cos t*Real.sin t
  have hmin : IsLocalMin f 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have h := hcircle (Real.cos t) (Real.sin t) (Real.cos_sq_add_sin_sq t)
    simpa [f, hcontact] using h
  have hcos : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  have hsin : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have hderiv : HasDerivAt f (c+e) 0 := by
    have hd := ((((hasDerivAt_const 0 a).add (hcos.const_mul b)).add
      (hsin.const_mul c)).add ((hcos.mul hcos).const_mul d)).add
      ((hcos.const_mul e).mul hsin)
    simpa [f, Pi.add_def, Pi.mul_def, pow_two] using hd
  have ht := hmin.hasDerivAt_eq_zero hderiv
  have hf : ∀ x y : ℝ, a + b*x + c*y + d*x^2 + e*x*y =
      (1-x)*(a-d*x+c*y) := by
    intro x y
    linear_combination x * hcontact + x * y * ht
  refine ⟨ht, hf, ?_⟩
  intro x y hxy
  have haway : ∀ x y : ℝ, x^2 + y^2 = 1 → x < 1 → 0 ≤ a-d*x+c*y := by
    intro X Y hc hX
    exact nonneg_of_mul_nonneg_right ((hf X Y) ▸ hcircle X Y hc) (by linarith)
  by_cases hx : x < 1
  · exact haway x y hxy hx
  have hx1 : x = 1 := by nlinarith [sq_nonneg (x-1), sq_nonneg y]
  have hy0 : y = 0 := by
    apply sq_eq_zero_iff.mp
    rw [hx1] at hxy
    linarith
  subst x
  subst y
  have lim : Filter.Tendsto (fun t : ℝ ↦ a-d*Real.cos t+c*Real.sin t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (a-d*1+c*0)) := by
    have hc : Continuous (fun t : ℝ ↦ a-d*Real.cos t+c*Real.sin t) := by fun_prop
    simpa using (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos)] with t ht0 htp
  exact haway _ _ (Real.cos_sq_add_sin_sq t) (by simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ) ≤ 0 by norm_num) (show t ≤ Real.pi from le_of_lt htp) ht0)

end SecondNumericalIndexOfRealHilbertSupAndS
