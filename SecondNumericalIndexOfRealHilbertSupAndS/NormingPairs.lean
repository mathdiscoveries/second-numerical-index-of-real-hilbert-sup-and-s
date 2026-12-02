/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.NormFacts
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.RCLike.Real

public section

namespace SecondNumericalIndexOfRealHilbertSupAndS

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem normingPair_le_numericalRadius (T : X →L[ℝ] X) {x : X} {f : X →L[ℝ] ℝ}
    (h : IsNormingPair x f) : |f (T x)| ≤ numericalRadius T := by
  apply le_csSup (s := {a : ℝ | ∃ (y : X) (g : X →L[ℝ] ℝ), IsNormingPair y g ∧ a = |g (T y)|})
  · exact ⟨‖T‖, fun _ ⟨_, _, hy, ha⟩ => ha ▸ normingPair_apply_le T hy⟩
  · exact ⟨x, f, h, rfl⟩

variable [Nontrivial X]

theorem exists_normingPair : ∃ (x : X) (f : X →L[ℝ] ℝ), IsNormingPair x f := by
  obtain ⟨x, hx⟩ := exists_norm_eq X (show (0:ℝ) ≤ 1 by norm_num)
  obtain ⟨f, hf, hfx⟩ := exists_dual_vector' ℝ x
  exact ⟨x, f, hx, hf, hfx.trans hx⟩

/-- The unit quotient sphere used by the index is inhabited in every
nontrivial real space. In particular its infimum is over a nonempty set. -/
theorem quotientNorm_id : quotientNorm (ContinuousLinearMap.id ℝ X) = 1 := by
  let I : X →L[ℝ] X := ContinuousLinearMap.id ℝ X
  let costs : Set ℝ := {a | ∃ K : X →L[ℝ] X, numericalRadius K = 0 ∧ a = ‖I-K‖}
  have hi : (1 : ℝ) ∈ costs := by
    refine ⟨0, zero_numericalRadius, ?_⟩
    simp [I, ContinuousLinearMap.norm_id]
  obtain ⟨x, f, h⟩ := exists_normingPair (X := X)
  change sInf costs = 1
  apply le_antisymm
  · exact csInf_le ⟨0, fun _ ⟨K, _, ha⟩ => ha ▸ norm_nonneg (I-K)⟩ hi
  · apply le_csInf ⟨1, hi⟩
    rintro a ⟨K, hk, rfl⟩
    have hf := (normingPair_le_numericalRadius K h).trans_eq hk
    have hzero : f (K x) = 0 := abs_nonpos_iff.mp hf
    have hv := normingPair_apply_le (I-K) h
    simpa [I, h.2.2, hzero] using hv

end SecondNumericalIndexOfRealHilbertSupAndS
