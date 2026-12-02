/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.GenWitness

/-!
# Folding (Lemma lem:fold)

For real normed spaces `Y` and `W` and an operator `T` on the sum:

* in `Y ⊕∞ W`, `n(W) ‖T₂₁ x + T₂₂ y‖ ≤ v(T)` on the unit balls;
* in `Y ⊕₁ W`, `n(W) (‖T₁₂ w‖ + ‖T₂₂ w‖) ≤ v(T)` at unit `w`.

Each time the row or column is folded into one operator `U` on `W`, a rank-one
perturbation of `T₂₂`, with `v(U) ≤ v(T)` and `‖U‖` at least the row or column
value; then `n(W) ‖U‖ ≤ v(U)`.
-/

@[expose] public section

noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS

namespace GenSup

variable {Y W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Folding the second row at a unit vector of `W`. -/
theorem fold_unit (T : Y × W →L[ℝ] Y × W) {x : Y} {y : W} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) :
    numericalIndex W * ‖b21 T x + b22 T y‖ ≤ numericalRadius T := by
  obtain ⟨φ, hφ, hφy⟩ := exists_dual_vector ℝ y (by rw [hy]; exact one_ne_zero)
  have hφy' : φ y = 1 := by simp [hφy, hy]
  set U : W →L[ℝ] W := b22 T + φ.smulRight (b21 T x) with hU
  have hUy : U y = b21 T x + b22 T y := by
    rw [hU, add_apply, ContinuousLinearMap.smulRight_apply, hφy', one_smul, add_comm]
  have hvU : numericalRadius U ≤ numericalRadius T := by
    refine numericalRadius_le_of (numericalRadius_nonneg T) fun w ψ h => ?_
    have hφw : ‖φ w • x‖ ≤ 1 := by
      rw [norm_smul]
      have h1 := abs_apply_le_one hφ.le h.1.le
      rw [← Real.norm_eq_abs] at h1
      calc ‖φ w‖ * ‖x‖ ≤ 1 * 1 := mul_le_mul h1 hx (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hval : ψ (U w) = liftSnd ψ (T (φ w • x, w)) := by
      rw [liftSnd_apply, apply_snd, map_smul, hU, add_apply,
        ContinuousLinearMap.smulRight_apply, add_comm (b22 T w)]
    rw [hval]
    exact le_numericalRadius T (isNormingPair_liftSnd h hφw)
  calc numericalIndex W * ‖b21 T x + b22 T y‖ = numericalIndex W * ‖U y‖ := by rw [hUy]
    _ ≤ numericalIndex W * ‖U‖ :=
        mul_le_mul_of_nonneg_left ((U.le_opNorm y).trans_eq (by rw [hy, mul_one]))
          Gen.numericalIndex_nonneg
    _ ≤ numericalRadius U := Gen.numericalIndex_mul_norm_le U
    _ ≤ numericalRadius T := hvU

/-- Folding the second row of a sup sum (Lemma lem:fold, part 1). -/
theorem fold_ball [Nontrivial W] (T : Y × W →L[ℝ] Y × W) {x : Y} {y : W} (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) : numericalIndex W * ‖b21 T x + b22 T y‖ ≤ numericalRadius T := by
  obtain ⟨t, u, ht0, ht1, hu, rfl⟩ :
      ∃ (t : ℝ) (u : W), 0 ≤ t ∧ t ≤ 1 ∧ ‖u‖ = 1 ∧ y = t • u := by
    by_cases hy0 : y = 0
    · obtain ⟨u, hu⟩ := exists_norm_eq W (show (0 : ℝ) ≤ 1 by norm_num)
      exact ⟨0, u, le_rfl, zero_le_one, hu, by rw [hy0, zero_smul]⟩
    · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
      refine ⟨‖y‖, ‖y‖⁻¹ • y, norm_nonneg y, hy, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have h₁ := fold_unit T hx hu
  have h₂ := fold_unit T hx (show ‖-u‖ = 1 by rw [norm_neg, hu])
  have a : 0 ≤ (1 + t) / 2 := by linarith
  have b : 0 ≤ (1 - t) / 2 := by linarith
  have hsplit : b21 T x + b22 T (t • u) = ((1 + t) / 2) • (b21 T x + b22 T u) +
      ((1 - t) / 2) • (b21 T x + b22 T (-u)) := by
    rw [map_smul, map_neg]
    module
  have hn := norm_add_le (((1 + t) / 2) • (b21 T x + b22 T u))
    (((1 - t) / 2) • (b21 T x + b22 T (-u)))
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg a,
    abs_of_nonneg b] at hn
  have hN := Gen.numericalIndex_nonneg (W := W)
  rw [hsplit]
  calc numericalIndex W * ‖((1 + t) / 2) • (b21 T x + b22 T u) +
        ((1 - t) / 2) • (b21 T x + b22 T (-u))‖
      ≤ numericalIndex W * ((1 + t) / 2 * ‖b21 T x + b22 T u‖ +
        (1 - t) / 2 * ‖b21 T x + b22 T (-u)‖) := mul_le_mul_of_nonneg_left hn hN
    _ = (1 + t) / 2 * (numericalIndex W * ‖b21 T x + b22 T u‖) +
        (1 - t) / 2 * (numericalIndex W * ‖b21 T x + b22 T (-u)‖) := by ring
    _ ≤ (1 + t) / 2 * numericalRadius T + (1 - t) / 2 * numericalRadius T :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ a) (mul_le_mul_of_nonneg_left h₂ b)
    _ = numericalRadius T := by ring

end GenSup

namespace GenSum

variable {Y W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Folding the second column of a sum (Lemma lem:fold, part 2). -/
theorem fold_col (T : WithLp 1 (Y × W) →L[ℝ] WithLp 1 (Y × W)) {w : W} (hw : ‖w‖ = 1) :
    numericalIndex W * (‖a12 T w‖ + ‖a22 T w‖) ≤ numericalRadius T := by
  obtain ⟨φ, hφ, hφw⟩ := exists_dual_vector'' ℝ (a12 T w)
  have hφw' : φ (a12 T w) = ‖a12 T w‖ := by simpa using hφw
  obtain ⟨z, hz, hzw⟩ : ∃ z : W, ‖z‖ = 1 ∧ a22 T w = ‖a22 T w‖ • z := by
    by_cases h0 : a22 T w = 0
    · exact ⟨w, hw, by rw [h0, norm_zero, zero_smul]⟩
    · have hn : ‖a22 T w‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      refine ⟨‖a22 T w‖⁻¹ • a22 T w, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  set U : W →L[ℝ] W := a22 T + (φ.comp (a12 T)).smulRight z with hU
  have hUw : U w = (‖a22 T w‖ + ‖a12 T w‖) • z := by
    rw [hU, add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      hφw', add_smul, ← hzw]
  have hnorm : ‖U w‖ = ‖a12 T w‖ + ‖a22 T w‖ := by
    rw [hUw, norm_smul, hz, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity), add_comm]
  have hvU : numericalRadius U ≤ numericalRadius T := by
    refine numericalRadius_le_of (numericalRadius_nonneg T) fun u ψ h => ?_
    have hc : ‖ψ z • φ‖ ≤ 1 := by
      rw [norm_smul]
      have h1 := GenSup.abs_apply_le_one h.2.1.le hz.le
      rw [← Real.norm_eq_abs] at h1
      calc ‖ψ z‖ * ‖φ‖ ≤ 1 * 1 := mul_le_mul h1 hφ (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hval : ψ (U u) = testCol (ψ z • φ) ψ (T (inr1 u)) := by
      rw [testCol_apply, inr1_fst, inr1_snd, hU, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, map_add, map_smul, smul_apply, smul_eq_mul,
        smul_eq_mul]
      ring
    rw [hval]
    exact le_numericalRadius T (isNormingPair_col2 h hc)
  calc numericalIndex W * (‖a12 T w‖ + ‖a22 T w‖) = numericalIndex W * ‖U w‖ := by rw [hnorm]
    _ ≤ numericalIndex W * ‖U‖ :=
        mul_le_mul_of_nonneg_left ((U.le_opNorm w).trans_eq (by rw [hw, mul_one]))
          Gen.numericalIndex_nonneg
    _ ≤ numericalRadius U := Gen.numericalIndex_mul_norm_le U
    _ ≤ numericalRadius T := hvU

end GenSum

end SecondNumericalIndexOfRealHilbertSupAndS
