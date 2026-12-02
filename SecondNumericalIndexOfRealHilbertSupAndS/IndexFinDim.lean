/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.IndexBasics
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Positivity in finite dimension (KLMM16, Proposition 3.1)

Every nonzero finite-dimensional real normed space `X` has `n'(X) > 0`.

The numerical radius `v` is a seminorm on `L(X)` whose kernel is the subspace
`Z(X)`. Choose a complement `C` of `Z(X)`. On the compact unit sphere of the
finite-dimensional space `C` the continuous function `v` has a minimum `m`, and
`m > 0` because `C ∩ Z(X) = 0`. Writing `T = K + c` with `K ∈ Z(X)` and
`c ∈ C`, one has `v(T) = v(c) ≥ m ‖c‖ = m ‖T − K‖ ≥ m q(T)`, where `q` is the
quotient norm. Hence `v ≥ m` on the unit sphere of the quotient, which is
inhabited by the identity.
-/

@[expose] public section

noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS.Index

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (X) in
/-- The zero-radius operators `Z(X)`, a subspace because `v` is a seminorm. -/
def zeroRadiusSubmodule : Submodule ℝ (X →L[ℝ] X) where
  carrier := {K | numericalRadius K = 0}
  add_mem' {S T} hS hT := by
    change numericalRadius S = 0 at hS
    change numericalRadius T = 0 at hT
    change numericalRadius (S + T) = 0
    refine le_antisymm ?_ (numericalRadius_nonneg _)
    have h := numericalRadius_add_le S T
    rw [hS, hT, add_zero] at h
    exact h
  zero_mem' := numericalRadius_zero'
  smul_mem' c K hK := by
    change numericalRadius K = 0 at hK
    change numericalRadius (c • K) = 0
    rw [numericalRadius_smul, hK, mul_zero]

theorem mem_zeroRadiusSubmodule {K : X →L[ℝ] X} :
    K ∈ zeroRadiusSubmodule X ↔ numericalRadius K = 0 := Iff.rfl

/-- A positive lower bound for `v` against the norm on a complement of `Z(X)`. -/
theorem exists_lower_bound_on_complement [FiniteDimensional ℝ X]
    {C : Submodule ℝ (X →L[ℝ] X)} (hC : IsCompl (zeroRadiusSubmodule X) C) :
    ∃ m : ℝ, 0 < m ∧ ∀ c ∈ C, m * ‖c‖ ≤ numericalRadius c := by
  -- every nonzero vector of `C` normalizes into `C ∩ sphere 0 1`
  have hnorm : ∀ c ∈ C, c ≠ 0 →
      ‖c‖⁻¹ • c ∈ (C : Set (X →L[ℝ] X)) ∩ Metric.sphere 0 1 := by
    intro c hc hc0
    refine ⟨C.smul_mem _ hc, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc0)]
  by_cases hne : ((C : Set (X →L[ℝ] X)) ∩ Metric.sphere 0 1).Nonempty
  · have hS : IsCompact ((C : Set (X →L[ℝ] X)) ∩ Metric.sphere 0 1) :=
      (isCompact_sphere 0 1).inter_left C.closed_of_finiteDimensional
    obtain ⟨c₀, hc₀, hmin⟩ :=
      hS.exists_isMinOn hne continuous_numericalRadius.continuousOn
    refine ⟨numericalRadius c₀, ?_, fun c hc => ?_⟩
    · rcases (numericalRadius_nonneg c₀).eq_or_lt with h | h
      · exfalso
        have hZ : c₀ ∈ zeroRadiusSubmodule X := h.symm
        have h0 : c₀ = 0 := Submodule.disjoint_def.mp hC.disjoint c₀ hZ hc₀.1
        have h1 : ‖c₀‖ = 1 := mem_sphere_zero_iff_norm.mp hc₀.2
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      · exact h
    · rcases eq_or_ne c 0 with rfl | hc0
      · rw [norm_zero, mul_zero]
        exact numericalRadius_nonneg _
      · have hle := isMinOn_iff.mp hmin _ (hnorm c hc hc0)
        rw [numericalRadius_smul, abs_inv, abs_norm] at hle
        have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc0
        calc numericalRadius c₀ * ‖c‖ ≤ (‖c‖⁻¹ * numericalRadius c) * ‖c‖ :=
              mul_le_mul_of_nonneg_right hle hn.le
          _ = numericalRadius c := by field_simp
  · refine ⟨1, one_pos, fun c hc => ?_⟩
    rcases eq_or_ne c 0 with rfl | hc0
    · rw [norm_zero, mul_zero]
      exact numericalRadius_nonneg _
    · exact absurd ⟨_, hnorm c hc hc0⟩ hne

/-- On a finite-dimensional space, `v` dominates a multiple of the quotient norm. -/
theorem exists_mul_quotientNorm_le [FiniteDimensional ℝ X] :
    ∃ m : ℝ, 0 < m ∧ ∀ T : X →L[ℝ] X, m * quotientNorm T ≤ numericalRadius T := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (zeroRadiusSubmodule X)
  obtain ⟨m, hm, hmC⟩ := exists_lower_bound_on_complement hC
  refine ⟨m, hm, fun T => ?_⟩
  have hT : T ∈ zeroRadiusSubmodule X ⊔ C := by
    rw [hC.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨K, hK, c, hc, rfl⟩ := Submodule.mem_sup.mp hT
  have hvK : numericalRadius K = 0 := hK
  have hq : quotientNorm (K + c) ≤ ‖c‖ :=
    (quotientNorm_le hvK).trans_eq (by congr 1; abel)
  have hv : numericalRadius c ≤ numericalRadius (K + c) :=
    calc numericalRadius c = numericalRadius ((K + c) + -K) := by congr 1; abel
      _ ≤ numericalRadius (K + c) + numericalRadius (-K) := numericalRadius_add_le _ _
      _ = numericalRadius (K + c) := by rw [numericalRadius_neg, hvK, add_zero]
  calc m * quotientNorm (K + c) ≤ m * ‖c‖ := mul_le_mul_of_nonneg_left hq hm.le
    _ ≤ numericalRadius c := hmC c hc
    _ ≤ numericalRadius (K + c) := hv

/-- KLMM16, Proposition 3.1: every nonzero finite-dimensional real normed space
has positive second numerical index. -/
theorem secondNumericalIndex_pos_of_finiteDimensional [Nontrivial X]
    (hX : FiniteDimensional ℝ X) : 0 < secondNumericalIndex X := by
  obtain ⟨m, hm, h⟩ := exists_mul_quotientNorm_le (X := X)
  refine hm.trans_le ?_
  unfold secondNumericalIndex
  refine le_csInf ⟨_, ContinuousLinearMap.id ℝ X, quotientNorm_id, rfl⟩ ?_
  rintro a ⟨T, hT, rfl⟩
  have hmT := h T
  rwa [hT, mul_one] at hmT

end SecondNumericalIndexOfRealHilbertSupAndS.Index
