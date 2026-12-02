/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.DualitySum
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# General facts for the sums `H ⊕ W`

* the numerical index bounds every operator: `n(W) ‖U‖ ≤ v(U)`;
* a one-dimensional real normed space has `n(W) ≥ 1`;
* a functional attaining its norm on the unit ball controls `f (S y)` by
  `v(S)`;
* in a real Hilbert space, a norming functional is the inner product with its
  vector, so the skew part of an operator has numerical radius zero;
* a lower bound `m · q(T) ≤ v(T)` for all `T` gives `m ≤ n′`.
-/

@[expose] public section

noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS

open scoped InnerProductSpace

namespace Gen

section Normed

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A real functional bounded above by `M` on the unit sphere has norm at most `M`. -/
theorem opNorm_le_of_apply_le {g : W →L[ℝ] ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ a : W, ‖a‖ = 1 → g a ≤ M) : ‖g‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hM fun a ha => ?_
  have h₁ := h a ha
  have h₂ := h (-a) (by rw [norm_neg, ha])
  rw [map_neg] at h₂
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem numericalRadius_smul_le (c : ℝ) (U : W →L[ℝ] W) :
    numericalRadius (c • U) ≤ |c| * numericalRadius U := by
  refine numericalRadius_le_of (mul_nonneg (abs_nonneg c) (numericalRadius_nonneg U))
    fun x f h => ?_
  rw [smul_apply, map_smul, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (le_numericalRadius U h) (abs_nonneg c)

theorem numericalIndex_nonneg : 0 ≤ numericalIndex W := by
  apply Real.sInf_nonneg
  rintro a ⟨T, -, rfl⟩
  exact numericalRadius_nonneg T

/-- The numerical index bounds every operator: `n(W) ‖U‖ ≤ v(U)`. -/
theorem numericalIndex_mul_norm_le (U : W →L[ℝ] W) :
    numericalIndex W * ‖U‖ ≤ numericalRadius U := by
  by_cases hU : ‖U‖ = 0
  · rw [hU, mul_zero]
    exact numericalRadius_nonneg U
  · have hpos : 0 < ‖U‖ := lt_of_le_of_ne (norm_nonneg U) (Ne.symm hU)
    have hR : ‖‖U‖⁻¹ • U‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hU]
    have h₁ : numericalIndex W ≤ numericalRadius (‖U‖⁻¹ • U) := by
      unfold numericalIndex
      exact csInf_le ⟨0, fun _ ⟨T, _, ha⟩ => ha ▸ numericalRadius_nonneg T⟩ ⟨_, hR, rfl⟩
    have h₂ := numericalRadius_smul_le ‖U‖⁻¹ U
    rw [abs_of_pos (inv_pos.mpr hpos)] at h₂
    calc numericalIndex W * ‖U‖ ≤ ‖U‖⁻¹ * numericalRadius U * ‖U‖ :=
          mul_le_mul_of_nonneg_right (h₁.trans h₂) hpos.le
      _ = numericalRadius U := by field_simp

/-- An operator with zero numerical radius on a space with `n(W) > 0` is zero. -/
theorem eq_zero_of_numericalRadius_eq_zero (hW : 0 < numericalIndex W) {U : W →L[ℝ] W}
    (hU : numericalRadius U = 0) : U = 0 := by
  have h := numericalIndex_mul_norm_le U
  rw [hU] at h
  have h0 : ‖U‖ ≤ 0 := by nlinarith [norm_nonneg U]
  exact norm_le_zero_iff.mp h0

/-- A functional of norm at most one attaining `‖y‖` at `y` controls `g (S y)`
by `‖y‖ v(S)`. -/
theorem abs_apply_le_of_norm_le_one {y : W} {g : W →L[ℝ] ℝ} (hg : ‖g‖ ≤ 1) (hgy : g y = ‖y‖)
    (S : W →L[ℝ] W) : |g (S y)| ≤ ‖y‖ * numericalRadius S := by
  by_cases hy : y = 0
  · rw [hy, map_zero, map_zero, abs_zero, norm_zero, zero_mul]
  · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hu : ‖‖y‖⁻¹ • y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have hgu : g (‖y‖⁻¹ • y) = 1 := by rw [map_smul, hgy, smul_eq_mul, inv_mul_cancel₀ hn]
    have hpair : IsNormingPair (‖y‖⁻¹ • y) g := by
      refine ⟨hu, le_antisymm hg ?_, hgu⟩
      have h := g.le_opNorm (‖y‖⁻¹ • y)
      rwa [hgu, hu, mul_one, norm_one] at h
    have h := le_numericalRadius S hpair
    rw [map_smul, map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)] at h
    calc |g (S y)| = ‖y‖ * (‖y‖⁻¹ * |g (S y)|) := by field_simp
      _ ≤ ‖y‖ * numericalRadius S := mul_le_mul_of_nonneg_left h hpos.le

/-- A functional attaining its norm at a vector `y` of the unit ball controls
`g (S y)` by `‖g‖ v(S)`. -/
theorem abs_apply_le_of_apply_eq_norm {y : W} {g : W →L[ℝ] ℝ} (hy : ‖y‖ ≤ 1)
    (hgy : g y = ‖g‖) (S : W →L[ℝ] W) : |g (S y)| ≤ ‖g‖ * numericalRadius S := by
  by_cases hg : ‖g‖ = 0
  · rw [norm_eq_zero.mp hg, zero_apply, abs_zero, norm_zero, zero_mul]
  · have hpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg)
    have hy1 : ‖y‖ = 1 := by
      refine le_antisymm hy ?_
      have h := g.le_opNorm y
      rw [hgy, Real.norm_eq_abs, abs_of_pos hpos] at h
      nlinarith
    have hpair : IsNormingPair y (‖g‖⁻¹ • g) := by
      refine ⟨hy1, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg]
      · rw [smul_apply, hgy, smul_eq_mul, inv_mul_cancel₀ hg]
    have h := le_numericalRadius S hpair
    rw [smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hpos)] at h
    calc |g (S y)| = ‖g‖ * (‖g‖⁻¹ * |g (S y)|) := by field_simp
      _ ≤ ‖g‖ * numericalRadius S := mul_le_mul_of_nonneg_left h hpos.le

/-- A lower bound `m · q(T) ≤ v(T)` for every operator gives `m ≤ n′(W)`. -/
theorem le_secondNumericalIndex_of {m : ℝ} (hne : ∃ T : W →L[ℝ] W, quotientNorm T = 1)
    (h : ∀ T : W →L[ℝ] W, m * quotientNorm T ≤ numericalRadius T) :
    m ≤ secondNumericalIndex W := by
  obtain ⟨T₀, hT₀⟩ := hne
  unfold secondNumericalIndex
  refine le_csInf ⟨_, T₀, hT₀, rfl⟩ ?_
  rintro a ⟨T, hT, rfl⟩
  simpa [hT] using h T

/-- A one-dimensional real normed space has numerical index at least one. -/
theorem one_le_numericalIndex_of_finrank (h : Module.finrank ℝ W = 1) :
    1 ≤ numericalIndex W := by
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (by rw [h]; exact one_pos)
  obtain ⟨w, hw⟩ := exists_norm_eq W (show (0 : ℝ) ≤ 1 by norm_num)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hw
    exact zero_ne_one hw
  obtain ⟨φ, hφ, hφw⟩ := exists_dual_vector ℝ w (norm_ne_zero_iff.mpr hw0)
  have hpair : IsNormingPair w φ := ⟨hw, hφ, by simp [hφw, hw]⟩
  have hspan := (finrank_eq_one_iff_of_nonzero' w hw0).mp h
  unfold numericalIndex
  refine le_csInf ⟨_, ContinuousLinearMap.id ℝ W, ContinuousLinearMap.norm_id, rfl⟩ ?_
  rintro a ⟨R, hR, rfl⟩
  obtain ⟨l, hl⟩ := hspan (R w)
  have happ : ∀ u : W, R u = l • u := by
    intro u
    obtain ⟨c, rfl⟩ := hspan u
    rw [map_smul, ← hl, smul_comm]
  have hnorm : ‖R‖ ≤ |l| := by
    refine R.opNorm_le_bound (abs_nonneg l) fun u => ?_
    rw [happ, norm_smul, Real.norm_eq_abs]
  have hval : |φ (R w)| = |l| := by
    rw [happ, map_smul, smul_eq_mul, hpair.2.2, mul_one]
  have h₁ := le_numericalRadius R hpair
  rw [hval] at h₁
  linarith

/-- A nonzero real normed space of rank below two is one-dimensional. -/
theorem finrank_eq_one_of_not_two_le [Nontrivial W] (h : ¬ 2 ≤ Module.rank ℝ W) :
    Module.finrank ℝ W = 1 := by
  have hlt : Module.rank ℝ W < 2 := lt_of_not_ge h
  have hfin : Module.Finite ℝ W :=
    Module.rank_lt_aleph0_iff.mp (hlt.trans Cardinal.ofNat_lt_aleph0)
  have hpos : 0 < Module.finrank ℝ W := Module.finrank_pos
  have hlt' : Module.finrank ℝ W < 2 := by
    rw [← Module.finrank_eq_rank] at hlt
    exact_mod_cast hlt
  omega

end Normed

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A functional on a real Hilbert space attaining its norm at `y` in the unit
ball is `‖g‖ ⟪y, ·⟫`. -/
theorem apply_eq_of_apply_eq_norm {y : H} {g : H →L[ℝ] ℝ} (hy : ‖y‖ ≤ 1) (hgy : g y = ‖g‖)
    (z : H) : g z = ‖g‖ * ⟪y, z⟫_ℝ := by
  set g' := (InnerProductSpace.toDual ℝ H).symm g with hg'
  have hrep : ∀ v : H, ⟪g', v⟫_ℝ = g v := fun v => InnerProductSpace.toDual_symm_apply
  have hn : ‖g'‖ = ‖g‖ := by rw [hg', LinearIsometryEquiv.norm_map]
  have hin : ⟪g', y⟫_ℝ = ‖g'‖ := by rw [hrep, hgy, hn]
  have heq := eq_smul_of_inner_eq_norm hy hin
  rw [← hrep z, heq, real_inner_smul_left, hn]

/-- A functional of norm at most one on a real Hilbert space attaining `‖y‖` at
`y`: then `y = ‖y‖ • g'` for the vector `g'` representing it. -/
theorem exists_rep_of_norm_le_one {y : H} {g : H →L[ℝ] ℝ} (hg : ‖g‖ ≤ 1) (hgy : g y = ‖y‖) :
    ∃ g' : H, ‖g'‖ ≤ 1 ∧ (∀ v : H, g v = ⟪g', v⟫_ℝ) ∧ y = ‖y‖ • g' := by
  set g' := (InnerProductSpace.toDual ℝ H).symm g with hg'
  have hrep : ∀ v : H, ⟪g', v⟫_ℝ = g v := fun v => InnerProductSpace.toDual_symm_apply
  have hn : ‖g'‖ = ‖g‖ := by rw [hg', LinearIsometryEquiv.norm_map]
  have hin : ⟪y, g'⟫_ℝ = ‖y‖ := by rw [real_inner_comm, hrep, hgy]
  exact ⟨g', hn ▸ hg, fun v => (hrep v).symm, eq_smul_of_inner_eq_norm (hn ▸ hg) hin⟩

/-- A norming pair of a real Hilbert space is `(x, ⟪x, ·⟫)`. -/
theorem normingPair_apply {x : H} {f : H →L[ℝ] ℝ} (h : IsNormingPair x f) (z : H) :
    f z = ⟪x, z⟫_ℝ := by
  rw [apply_eq_of_apply_eq_norm h.1.le (by rw [h.2.2, h.2.1]) z, h.2.1, one_mul]

omit [CompleteSpace H] in
theorem isNormingPair_inner {v : H} (hv : ‖v‖ = 1) : IsNormingPair v (innerSL ℝ v) := by
  refine ⟨hv, by rw [innerSL_apply_norm, hv], ?_⟩
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hv, one_pow]

/-- The skew part of an operator on a real Hilbert space has numerical radius zero. -/
theorem numericalRadius_skewPart (A : H →L[ℝ] H) : numericalRadius (skewPart A) = 0 := by
  refine le_antisymm (numericalRadius_le_of le_rfl fun x f h => ?_) (numericalRadius_nonneg _)
  rw [normingPair_apply h, inner_skewPart_self, abs_zero]

end Hilbert

end Gen

end SecondNumericalIndexOfRealHilbertSupAndS
