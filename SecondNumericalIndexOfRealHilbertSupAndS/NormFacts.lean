/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.Defs
public import Mathlib.Tactic.NormNum

public section

namespace SecondNumericalIndexOfRealHilbertSupAndS

variable {X : Type*} [NormedAddCommGroup X]

theorem sup_pair_norm (z : X × X) : ‖z‖ = max ‖z.1‖ ‖z.2‖ := rfl

theorem sum_pair_norm (z : WithLp 1 (X × X)) : ‖z‖ = ‖z.fst‖ + ‖z.snd‖ :=
  WithLp.prod_norm_eq_of_L1 z

variable [NormedSpace ℝ X]

theorem normingPair_apply_le (T : X →L[ℝ] X) {x : X} {f : X →L[ℝ] ℝ}
    (h : IsNormingPair x f) : |f (T x)| ≤ ‖T‖ := by
  have hf := f.le_opNorm (T x)
  have hx := T.le_opNorm x
  rw [Real.norm_eq_abs, h.2.1, one_mul] at hf
  rw [h.1, mul_one] at hx
  exact hf.trans hx

theorem zero_numericalRadius : numericalRadius (0 : X →L[ℝ] X) = 0 := by
  by_cases h : ∃ (x : X) (f : X →L[ℝ] ℝ), IsNormingPair x f
  · obtain ⟨x, f, hx⟩ := h
    have hs : {a : ℝ | ∃ (y : X) (g : X →L[ℝ] ℝ), IsNormingPair y g ∧
        a = |g ((0 : X →L[ℝ] X) y)|} = {0} := by
      ext a
      simp only [Set.mem_ofPred_eq, zero_apply, map_zero, abs_zero,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, _, ha⟩ => ha, fun ha => ⟨x, f, hx, ha⟩⟩
    rw [numericalRadius, hs, csSup_singleton]
  · have hs : {a : ℝ | ∃ (y : X) (g : X →L[ℝ] ℝ), IsNormingPair y g ∧
        a = |g ((0 : X →L[ℝ] X) y)|} = ∅ := by
      ext a
      exact ⟨fun ⟨y, g, hy, _⟩ => (h ⟨y, g, hy⟩).elim, False.elim⟩
    rw [numericalRadius, hs, Real.sSup_empty]

theorem sharp_constant_sq : (Real.sqrt (243 / 343)) ^ 2 = (243 / 343 : ℝ) :=
  Real.sq_sqrt (by norm_num)

end SecondNumericalIndexOfRealHilbertSupAndS
