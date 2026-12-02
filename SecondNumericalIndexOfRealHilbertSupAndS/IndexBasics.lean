/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.NormingPairs
public import SecondNumericalIndexOfRealHilbertSupAndS.ReductionCore

/-!
# Basic facts on the numerical index

* the numerical radius `v` is a seminorm on `L(X)` bounded by the operator norm,
  and it is `1`-Lipschitz;
* `0 ≤ n(X) ≤ n'(X)`;
* if `n(X) > 0` then `Z(X) = {0}`, the quotient norm is the operator norm and
  `n'(X) = n(X)`;
* `n(ℝ) = 1`.
-/

@[expose] public section

noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS.Index

section Radius

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `0 ≤ v(T)`. -/
theorem zero_le_numericalRadius (T : X →L[ℝ] X) : 0 ≤ numericalRadius T :=
  numericalRadius_nonneg T

/-- `v(T) ≤ ‖T‖`. -/
theorem numericalRadius_le_norm (T : X →L[ℝ] X) : numericalRadius T ≤ ‖T‖ :=
  numericalRadius_le_of (norm_nonneg T) fun _ _ h => normingPair_apply_le T h

theorem numericalRadius_add_le (S T : X →L[ℝ] X) :
    numericalRadius (S + T) ≤ numericalRadius S + numericalRadius T := by
  refine numericalRadius_le_of
    (add_nonneg (numericalRadius_nonneg S) (numericalRadius_nonneg T)) fun x f h => ?_
  rw [add_apply, map_add]
  exact (abs_add_le _ _).trans (add_le_add (le_numericalRadius S h) (le_numericalRadius T h))

theorem numericalRadius_smul_le (c : ℝ) (T : X →L[ℝ] X) :
    numericalRadius (c • T) ≤ |c| * numericalRadius T := by
  refine numericalRadius_le_of
    (mul_nonneg (abs_nonneg c) (numericalRadius_nonneg T)) fun x f h => ?_
  rw [smul_apply, map_smul, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (le_numericalRadius T h) (abs_nonneg c)

theorem numericalRadius_smul (c : ℝ) (T : X →L[ℝ] X) :
    numericalRadius (c • T) = |c| * numericalRadius T := by
  refine le_antisymm (numericalRadius_smul_le c T) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · rw [abs_zero, zero_mul]
    exact numericalRadius_nonneg _
  · have h := numericalRadius_smul_le c⁻¹ (c • T)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at h
    have hc' : 0 < |c| := abs_pos.mpr hc
    calc |c| * numericalRadius T ≤ |c| * (|c|⁻¹ * numericalRadius (c • T)) :=
          mul_le_mul_of_nonneg_left h hc'.le
      _ = numericalRadius (c • T) := mul_inv_cancel_left₀ hc'.ne' _

theorem numericalRadius_neg (T : X →L[ℝ] X) : numericalRadius (-T) = numericalRadius T := by
  rw [← neg_one_smul ℝ T, numericalRadius_smul, abs_neg, abs_one, one_mul]

theorem numericalRadius_le_add_dist (S T : X →L[ℝ] X) :
    numericalRadius S ≤ numericalRadius T + dist S T :=
  calc numericalRadius S = numericalRadius ((S - T) + T) := by rw [sub_add_cancel]
    _ ≤ numericalRadius (S - T) + numericalRadius T := numericalRadius_add_le _ _
    _ ≤ ‖S - T‖ + numericalRadius T := by
        have := numericalRadius_le_norm (S - T)
        linarith
    _ = numericalRadius T + dist S T := by rw [dist_eq_norm, add_comm]

theorem lipschitzWith_numericalRadius :
    LipschitzWith 1 (numericalRadius : (X →L[ℝ] X) → ℝ) :=
  LipschitzWith.of_le_add numericalRadius_le_add_dist

theorem continuous_numericalRadius : Continuous (numericalRadius : (X →L[ℝ] X) → ℝ) :=
  lipschitzWith_numericalRadius.continuous

end Radius

section Index

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (X) in
theorem numericalIndex_nonneg : 0 ≤ numericalIndex X :=
  Real.sInf_nonneg (by rintro a ⟨T, _, rfl⟩; exact numericalRadius_nonneg T)

variable (X) in
theorem secondNumericalIndex_nonneg : 0 ≤ secondNumericalIndex X :=
  Real.sInf_nonneg (by rintro a ⟨T, _, rfl⟩; exact numericalRadius_nonneg T)

theorem numericalIndex_le {T : X →L[ℝ] X} (hT : ‖T‖ = 1) :
    numericalIndex X ≤ numericalRadius T :=
  csInf_le ⟨0, by rintro a ⟨S, _, rfl⟩; exact numericalRadius_nonneg S⟩ ⟨T, hT, rfl⟩

/-- `n(X) ‖T‖ ≤ v(T)`. -/
theorem numericalIndex_mul_norm_le (T : X →L[ℝ] X) :
    numericalIndex X * ‖T‖ ≤ numericalRadius T := by
  rcases eq_or_ne T 0 with rfl | hT
  · rw [norm_zero, mul_zero]
    exact numericalRadius_nonneg _
  · have hn : 0 < ‖T‖ := norm_pos_iff.mpr hT
    have h1 : ‖‖T‖⁻¹ • T‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h := numericalIndex_le h1
    rw [numericalRadius_smul, abs_inv, abs_norm] at h
    calc numericalIndex X * ‖T‖ ≤ (‖T‖⁻¹ * numericalRadius T) * ‖T‖ :=
          mul_le_mul_of_nonneg_right h hn.le
      _ = numericalRadius T := by field_simp

theorem eq_zero_of_numericalRadius_eq_zero (hX : 0 < numericalIndex X) {K : X →L[ℝ] X}
    (hK : numericalRadius K = 0) : K = 0 := by
  by_contra hne
  have h := numericalIndex_mul_norm_le K
  rw [hK] at h
  have : 0 < numericalIndex X * ‖K‖ := mul_pos hX (norm_pos_iff.mpr hne)
  linarith

/-- If `n(X) > 0` then `Z(X) = {0}`. -/
theorem zeroRadius_eq_singleton (hX : 0 < numericalIndex X) :
    {K : X →L[ℝ] X | numericalRadius K = 0} = {0} := by
  ext K
  constructor
  · intro hK
    exact eq_zero_of_numericalRadius_eq_zero hX hK
  · rintro rfl
    exact numericalRadius_zero'

/-- If `n(X) > 0` then the quotient norm is the operator norm. -/
theorem quotientNorm_eq_norm (hX : 0 < numericalIndex X) (T : X →L[ℝ] X) :
    quotientNorm T = ‖T‖ := by
  refine le_antisymm ((quotientNorm_le numericalRadius_zero').trans_eq (by rw [sub_zero]))
    (le_quotientNorm fun K hK => ?_)
  rw [eq_zero_of_numericalRadius_eq_zero hX hK, sub_zero]

/-- If `n(X) > 0` then `n'(X) = n(X)`. -/
theorem secondNumericalIndex_eq_numericalIndex (hX : 0 < numericalIndex X) :
    secondNumericalIndex X = numericalIndex X := by
  unfold secondNumericalIndex numericalIndex
  congr 1
  ext a
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T, (quotientNorm_eq_norm hX T).symm.trans hT, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T, (quotientNorm_eq_norm hX T).trans hT, rfl⟩

/-- `n(X) ≤ n'(X)`. It holds in every real normed space; the brief's
nontriviality premise is not needed. -/
theorem numericalIndex_le_secondNumericalIndex :
    numericalIndex X ≤ secondNumericalIndex X := by
  rcases (numericalIndex_nonneg X).eq_or_lt with h | h
  · rw [← h]
    exact secondNumericalIndex_nonneg X
  · exact (secondNumericalIndex_eq_numericalIndex h).ge

/-- A space with positive numerical index is nontrivial. -/
theorem nontrivial_of_numericalIndex_pos (hX : 0 < numericalIndex X) : Nontrivial X := by
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  have hs : {a : ℝ | ∃ T : X →L[ℝ] X, ‖T‖ = 1 ∧ a = numericalRadius T} = ∅ := by
    ext a
    constructor
    · rintro ⟨T, hT, -⟩
      have hT0 : T = 0 := Subsingleton.elim T 0
      rw [hT0, norm_zero] at hT
      exact zero_ne_one hT
    · intro h
      exact h.elim
  have h0 : numericalIndex X = 0 := by
    unfold numericalIndex
    rw [hs, Real.sInf_empty]
  linarith

end Index

section Real

/-- On the real line every operator has `v(T) = ‖T‖`. -/
theorem numericalRadius_real (T : ℝ →L[ℝ] ℝ) : numericalRadius T = ‖T‖ := by
  refine le_antisymm (numericalRadius_le_norm T) ?_
  have hpair : IsNormingPair (1 : ℝ) (ContinuousLinearMap.id ℝ ℝ) :=
    ⟨norm_one, ContinuousLinearMap.norm_id, rfl⟩
  have h1 : |T 1| ≤ numericalRadius T := le_numericalRadius T hpair
  refine le_trans ?_ h1
  refine T.opNorm_le_bound (abs_nonneg _) fun x => ?_
  have hx : T x = x • T 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hx, norm_smul, Real.norm_eq_abs (T 1), mul_comm]

/-- `n(ℝ) = 1`. -/
theorem numericalIndex_real : numericalIndex ℝ = 1 := by
  have hs : {a : ℝ | ∃ T : ℝ →L[ℝ] ℝ, ‖T‖ = 1 ∧ a = numericalRadius T} = {1} := by
    ext a
    constructor
    · rintro ⟨T, hT, rfl⟩
      show numericalRadius T = 1
      rw [numericalRadius_real, hT]
    · intro ha
      refine ⟨ContinuousLinearMap.id ℝ ℝ, ContinuousLinearMap.norm_id, ?_⟩
      rw [numericalRadius_real, ContinuousLinearMap.norm_id]
      exact ha
  unfold numericalIndex
  rw [hs, csInf_singleton]

end Real

end SecondNumericalIndexOfRealHilbertSupAndS.Index
