/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexOfRealHilbertSupAndS.Defs
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Invariance under linear isometric equivalences

Conjugation `T ↦ e T e⁻¹` by a linear isometric equivalence `e : X ≃ₗᵢ Y`
preserves the operator norm, carries norming pairs `(x, f)` to `(e x, f e⁻¹)`
and back, and so preserves the numerical radius, the quotient norm, the
numerical index and the second numerical index.
-/

@[expose] public section

noncomputable section

namespace SecondNumericalIndexOfRealHilbertSupAndS.Index

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Conjugation by a linear isometric equivalence, as a linear isometric
equivalence of operator spaces. -/
def conjOperator (e : X ≃ₗᵢ[ℝ] Y) : (X →L[ℝ] X) ≃ₗᵢ[ℝ] (Y →L[ℝ] Y) where
  toFun T := ((e : X →L[ℝ] Y).comp T).comp (e.symm : Y →L[ℝ] X)
  invFun S := ((e.symm : Y →L[ℝ] X).comp S).comp (e : X →L[ℝ] Y)
  map_add' T S := by ext y; simp
  map_smul' c T := by ext y; simp
  left_inv T := by ext x; simp
  right_inv S := by ext y; simp
  norm_map' T := by
    change ‖((e : X →L[ℝ] Y).comp T).comp (e.symm : Y →L[ℝ] X)‖ = ‖T‖
    rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,
      ContinuousLinearMap.opNorm_linearIsometryEquiv_comp]

theorem conjOperator_apply (e : X ≃ₗᵢ[ℝ] Y) (T : X →L[ℝ] X) (y : Y) :
    conjOperator e T y = e (T (e.symm y)) := rfl

theorem numericalRadius_conjOperator (e : X ≃ₗᵢ[ℝ] Y) (T : X →L[ℝ] X) :
    numericalRadius (conjOperator e T) = numericalRadius T := by
  unfold numericalRadius
  congr 1
  ext a
  constructor
  · rintro ⟨y, g, ⟨hy, hg, hgy⟩, rfl⟩
    refine ⟨e.symm y, g.comp (e : X →L[ℝ] Y), ⟨?_, ?_, ?_⟩, rfl⟩
    · rw [e.symm.norm_map, hy]
    · rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, hg]
    · change g (e (e.symm y)) = 1
      rw [e.apply_symm_apply, hgy]
  · rintro ⟨x, f, ⟨hx, hf, hfx⟩, rfl⟩
    refine ⟨e x, f.comp (e.symm : Y →L[ℝ] X), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [e.norm_map, hx]
    · rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, hf]
    · change f (e.symm (e x)) = 1
      rw [e.symm_apply_apply, hfx]
    · change |f (T x)| = |f (e.symm (e (T (e.symm (e x)))))|
      rw [e.symm_apply_apply, e.symm_apply_apply]

theorem quotientNorm_conjOperator (e : X ≃ₗᵢ[ℝ] Y) (T : X →L[ℝ] X) :
    quotientNorm (conjOperator e T) = quotientNorm T := by
  unfold quotientNorm
  congr 1
  ext a
  constructor
  · rintro ⟨K, hK, rfl⟩
    refine ⟨(conjOperator e).symm K, ?_, ?_⟩
    · rw [← numericalRadius_conjOperator e, LinearIsometryEquiv.apply_symm_apply]
      exact hK
    · rw [← LinearIsometryEquiv.norm_map (conjOperator e) (T - (conjOperator e).symm K),
        map_sub, LinearIsometryEquiv.apply_symm_apply]
  · rintro ⟨K, hK, rfl⟩
    refine ⟨conjOperator e K, ?_, ?_⟩
    · rw [numericalRadius_conjOperator]
      exact hK
    · rw [← map_sub, LinearIsometryEquiv.norm_map]

theorem numericalIndex_congr (e : X ≃ₗᵢ[ℝ] Y) : numericalIndex X = numericalIndex Y := by
  unfold numericalIndex
  congr 1
  ext a
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨conjOperator e T, by rw [LinearIsometryEquiv.norm_map, hT],
      (numericalRadius_conjOperator e T).symm⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨(conjOperator e).symm S, by rw [LinearIsometryEquiv.norm_map, hS], ?_⟩
    rw [← numericalRadius_conjOperator e, LinearIsometryEquiv.apply_symm_apply]

theorem secondNumericalIndex_congr (e : X ≃ₗᵢ[ℝ] Y) :
    secondNumericalIndex X = secondNumericalIndex Y := by
  unfold secondNumericalIndex
  congr 1
  ext a
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨conjOperator e T, by rw [quotientNorm_conjOperator, hT],
      (numericalRadius_conjOperator e T).symm⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨(conjOperator e).symm S, ?_, ?_⟩
    · rw [← quotientNorm_conjOperator e, LinearIsometryEquiv.apply_symm_apply, hS]
    · rw [← numericalRadius_conjOperator e, LinearIsometryEquiv.apply_symm_apply]

end SecondNumericalIndexOfRealHilbertSupAndS.Index
